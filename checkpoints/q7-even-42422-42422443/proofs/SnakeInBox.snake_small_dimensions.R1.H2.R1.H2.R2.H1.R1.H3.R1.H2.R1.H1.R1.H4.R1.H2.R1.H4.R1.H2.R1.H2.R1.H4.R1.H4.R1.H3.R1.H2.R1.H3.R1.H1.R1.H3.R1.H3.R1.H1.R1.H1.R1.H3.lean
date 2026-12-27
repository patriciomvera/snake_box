import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 6510092321) (lf 138552290541646) (lf 6510092321) (lf 6510092321)) (node (lf 133605361377491) (lf 9002902911963730853926) (lf 133605361377491) (lf 133605361377491)) (lf 16443662547)) (node (node (lf 109960827576452) (lf 109956800512035) (lf 109960827576452) (lf 109960827576452)) (node (lf 1974465) (lf 1008919572671791182) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 8560262128882793775160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846315707)) (node (node (lf 5570453523) (lf 1080962874132037656) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 828737102253850632) (lf 66524279136309) (lf 66524279136309)) (lf 1153045214564941984) (lf 17249050849)) (node (node (lf 12550643867) (lf 8265105201110486532124) (lf 12550643867) (lf 12550643867)) (node (lf 15302459524) (lf 972858889278554132) (lf 15302459524) (lf 15302459524)) (lf 7449976939) (lf 3457327))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 1315106070263537698) (lf 138553498501216) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 48934106587207) (lf 120957688315946) (lf 48934106587207) (lf 48934106587207)) (lf 112434676557187077582389332)) (node (node (lf 1140957195) (lf 102264245534736) (lf 1140957195) (lf 1140957195)) (node (lf 1482805) (lf 9395757068) (lf 1482805) (lf 1482805)) (node (lf 6510321755) (lf 1044953867785797692) (lf 6510321755) (lf 6510321755)) (lf 114852675792889672658288700)) (node (node (lf 46732801155093) (lf 131948912214040) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232307) (lf 8117540244724680163336) (lf 67624059232307) (lf 67624059232307)) (lf 1925283) (lf 3383707)) (node (node (lf 51131384569869) (lf 138550143057966) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442438) (lf 11140382756) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7584194667) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 9298023803242437673012) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1777753) (lf 111062620389426) (lf 1777753) (lf 1777753)) (lf 8121147447)) (node (node (lf 3154239495) (lf 8265006115321614434320) (lf 3154239495) (lf 3154239495)) (node (lf 64325524299813) (lf 14764728412) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820701) (lf 127556905664586) (lf 6241820701) (lf 6241820701)) (lf 1153060609204256988)) (node (node (lf 1677910023) (lf 119857237147676) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860061) (lf 1044912086343516172) (lf 68723570860061) (lf 68723570860061)) (lf 1892455) (lf 3293461)) (node (node (lf 990879889489084556) (lf 12214501430) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6107553867) (lf 108856349261860) (lf 6107553867) (lf 6107553867)) (lf 16175194347) (lf 3457357))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 864793388674187322) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526963769417) (lf 990893079265771576) (lf 66526963769417) (lf 66526963769417)) (lf 113643749955258445950943320)) (node (node (lf 1224988445433233416) (lf 13422362648) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 8559919828922833928200) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 129757136912476) (lf 778319) (lf 778319)) (lf 2023615)) (node (node (lf 48932092846101) (lf 837755300651417628) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564847) (lf 8117540246923703418892) (lf 1564847) (lf 1564847)) (lf 1908841) (lf 3178789)) (node (node (lf 1269903) (lf 117660629778496) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 15838576676) (lf 131405532717255) (lf 131405532717255)) (lf 1657395039200723048) (lf 3473751)))) (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 16107044948) (lf 12953329809) (lf 12953329809)) (node (lf 133055269986450) (lf 127554489745446) (lf 133055269986450) (lf 133055269986450)) (lf 16846315731)) (node (node (lf 5033271307) (lf 864770297587499024) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 1008926169741606996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 13288128572) (lf 138003542139083) (lf 138003542139083)) (lf 2072701)) (node (node (lf 14161191059) (lf 100063611633688) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 990866690986704904) (lf 35737953542169) (lf 35737953542169)) (lf 876647) (lf 17248821441)) (node (node (lf 12550627467) (lf 1134992876326813724) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 115458653700116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16040960235) (lf 3227955))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7084360467899201519662) (lf 1368103) (lf 1368103)) (node (lf 135804250415315) (lf 8117540263416377835562) (lf 135804250415315) (lf 135804250415315)) (lf 112434676543674628493180980)) (node (node (lf 9887580933094851559428) (lf 117657408552976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834789) (lf 516132) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605909) (lf 111063962566726) (lf 68725718605909) (lf 68725718605909)) (lf 139105067245805)) (node (node (lf 83418980840616371656237074) (lf 1080987063388209176) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 102816351084699) (lf 9003074032256896827400) (lf 102816351084699) (lf 102816351084699)) (lf 7315726437) (lf 3326217)) (node (node (lf 85837127663780156267462668) (lf 109963242962996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 909824986230177828) (lf 57729259986953) (lf 57729259986953)) (lf 16175177963) (lf 3473729))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 981883680853753908) (lf 15772016811) (lf 15772016811)) (node (lf 53332287348809) (lf 115460666966066) (lf 53332287348809) (lf 53332287348809)) (lf 16577880247)) (node (node (lf 9731956871) (lf 963849493148254224) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 15838576735) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709890977949) (lf 9002983996548232970314) (lf 123709890977949) (lf 123709890977949)) (lf 1007735)) (node (node (lf 5838921751) (lf 138548935098396) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 828739301277106188) (lf 68723570810909) (lf 68723570810909)) (lf 7047274535) (lf 3424537)) (node (node (lf 270359) (lf 12214796342) (lf 270359) (lf 270359)) (node (lf 119860593516682) (lf 134148203708452) (lf 119860593516682) (lf 119860593516682)) (lf 16040943823) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452199) (lf 105561170018368) (lf 11745452199) (lf 11745452199)) (node (lf 103972048137830297584173128) (lf 7969885253729721565240) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 113643749955258445145505848)) (node (node (lf 9731956877) (lf 14630469656) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 81372987424776) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 134156257230956) (lf 1827023) (lf 1827023)) (lf 2105473)) (node (node (lf 84628054252200188107210760) (lf 864776898415689756) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241696) (lf 9932406804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13282196226605860044900) (lf 3309861)) (node (node (lf 1564815) (lf 12885884992) (lf 1564815) (lf 1564815)) (node (lf 999912930287337614) (lf 990910671452045348) (lf 999912930287337614) (lf 999912930287337614)) (lf 16175194345) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 14362280022) (lf 303139) (lf 303139)) (node (lf 64327672045651) (lf 8560262118987189125158) (lf 64327672045651) (lf 64327672045651)) (lf 2007157)) (node (node (lf 10403029131) (lf 79172890460176) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 1135030259721961556) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855771) (lf 14496235580) (lf 138003407855771) (lf 138003407855771)) (lf 70926889558077)) (node (node (lf 14161240211) (lf 105561169854488) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 111059801817096) (lf 106115288719541) (lf 106115288719541)) (lf 1892581) (lf 3195139)) (node (node (lf 1286173) (lf 109962840309806) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 129752305074196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040943819) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 7084369478396991160372) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116164807) (lf 9002839868166017318962) (lf 135804116164807) (lf 135804116164807)) (lf 138554908754148)) (node (node (lf 10537279629) (lf 9664659472) (lf 10537279629) (lf 10537279629)) (node (lf 64324987412517) (lf 12819300408) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 127556637229126) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719069)) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 7969660049559096819724) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7315693605) (lf 3408145)) (node (node (lf 121506572230797) (lf 119858847760436) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638012103) (lf 1044932977064558628) (lf 15638012103) (lf 15638012103)) (lf 16980484325) (lf 3162439))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 8855401024664405458996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106505241) (lf 129754318340146) (lf 48934106505241) (lf 48934106505241)) (lf 1112522164304265398)) (node (node (lf 13892706443) (lf 85767544340504) (lf 13892706443) (lf 13892706443)) (node (lf 134152768102578) (lf 1099005860212703327) (lf 134152768102578) (lf 134152768102578)) (node (lf 123160135155868) (lf 127557442535506) (lf 123160135155868) (lf 123160135155868)) (lf 2105595)) (node (node (lf 14429642887) (lf 7379508363183486566428) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 108861046964236) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 15638257863) (lf 3473693)) (node (node (lf 516123) (lf 12482936890) (lf 516123) (lf 516123)) (node (lf 7315628107) (lf 1062958370958917668) (lf 7315628107) (lf 7315628107)) (lf 16040714415) (lf 3195219))) (node (node (node (lf 9740205143287027277828) (lf 12886237248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040452239) (lf 963880277192114248) (lf 16040452239) (lf 16040452239)) (node (lf 123159866687688) (lf 115461069619256) (lf 123159866687688) (lf 123159866687688)) (lf 8389615707)) (node (node (lf 10805715081) (lf 16912449560) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 9127100424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 8707854113463434182744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658067521)) (node (node (lf 3959660571) (lf 8265069172313467502620) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 91269397528596) (lf 17248559289) (lf 17248559289)) (lf 13282196226605860028488) (lf 3227943)) (node (node (lf 2214830097) (lf 131954818023496) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 1062977062656868388) (lf 1728595) (lf 1728595)) (lf 1153054011731837160) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 14630715482) (lf 1368227) (lf 1368227)) (node (lf 64327403610133) (lf 108863060230186) (lf 64327403610133) (lf 64327403610133)) (lf 68727597867061)) (node (node (lf 11476885643) (lf 702640712344371216) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 9298167939321234718810) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029609626) (lf 16375513148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329235005)) (node (node (lf 46730922074131) (lf 109959216431128) (lf 46730922074131) (lf 46730922074131)) (node (lf 12886417588) (lf 120955406614536) (lf 12886417588) (lf 12886417588)) (lf 1925351) (lf 3285391)) (node (node (lf 33537319477269) (lf 119858445107246) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023060679) (lf 8707836061681529323540) (lf 127008023060679) (lf 127008023060679)) (lf 15772246187) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 9297996781644673400884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8191327264458147414166) (lf 7453376416366379712562) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 138554908639412)) (node (node (lf 1140973579) (lf 810727103401459728) (lf 1140973579) (lf 1140973579)) (node (lf 31339638464533) (lf 13556768842) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 9003056051943247773766) (lf 8389402717) (lf 8389402717)) (lf 1153060609606975724)) (node (node (lf 98966046916740) (lf 109961632350236) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738222026781) (lf 76969840771084) (lf 35738222026781) (lf 35738222026781)) (lf 1908965) (lf 3522833)) (node (node (lf 121506572181645) (lf 138550545711156) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270217) (lf 972878680487821348) (lf 14564270217) (lf 14564270217)) (lf 7584211047) (lf 3342663))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 15839084684) (lf 8855446060660679245876) (lf 15839084684) (lf 15839084684)) (node (lf 53332287332377) (lf 9003056040948131495986) (lf 53332287332377) (lf 53332287332377)) (lf 66528306077785)) (node (node (lf 7600842263877932630150) (lf 12080021528) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 7305541231908302716936) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553499295900) (lf 127557845188696) (lf 138553499295900) (lf 138553499295900)) (lf 2105535)) (node (node (lf 31337759301653) (lf 8264952078723155656732) (lf 31337759301653) (lf 31337759301653)) (node (lf 516143) (lf 120955675049996) (lf 516143) (lf 516143)) (lf 16577781959) (lf 3440927)) (node (node (lf 1319063) (lf 138550948364346) (lf 1319063) (lf 1319063)) (node (lf 182525104832524) (lf 14093533220) (lf 182525104832524) (lf 182525104832524)) (lf 13577380161132323242088) (lf 3391829))) (node (node (node (lf 900799099506311300) (lf 15033172035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581231) (lf 963880279473832008) (lf 1581231) (lf 1581231)) (node (lf 15034163400) (lf 129754720993336) (lf 15034163400) (lf 15034163400)) (lf 16980599019)) (node (node (lf 1812111379) (lf 837768490630152216) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 7453286321284087955464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709890961569) (lf 8657969249)) (node (node (lf 6107127819) (lf 1080949679992766492) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 828743699323617300) (lf 680003) (lf 680003)) (lf 1080992019110461640) (lf 3244331)) (node (node (lf 4362346521) (lf 117661569302606) (lf 4362346521) (lf 4362346521)) (node (lf 102157552558725185994768402) (lf 101166210285606) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8255332403) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 14362001492) (lf 10805813393) (lf 10805813393)) (node (lf 120410953375891) (lf 9002920926362240368678) (lf 120410953375891) (lf 120410953375891)) (lf 16443662515)) (node (node (lf 1006739467) (lf 702640708586242064) (lf 1006739467) (lf 1006739467)) (node (lf 1974417) (lf 113257751412814) (lf 1974417) (lf 1974417)) (node (lf 121510733439179) (lf 9003002001051137835064) (lf 121510733439179) (lf 121510733439179)) (lf 16846250203)) (node (node (lf 10134659219) (lf 98964099989528) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 101164197019656) (lf 35737953558553) (lf 35737953558553)) (lf 1153045214564909216) (lf 17249050817)) (node (node (lf 14698127515) (lf 8265123215508996046876) (lf 14698127515) (lf 14698127515)) (node (lf 15302459524) (lf 108861583835156) (lf 15302459524) (lf 15302459524)) (lf 7315742795) (lf 3506479))) (node (node (node (lf 729663413244969092) (lf 3342701) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1315106069256880132) (lf 16107110512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 103367511432038939215151126) (lf 127554758180906) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 112434676557187077582389300)) (node (node (lf 1946263563) (lf 105562780467216) (lf 1946263563) (lf 1946263563)) (node (lf 33538930286643) (lf 9396019212) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057755) (lf 1098997064119550012) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672121417788)) (node (node (lf 46732801187861) (lf 8053751832) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232299) (lf 8560262102494514708488) (lf 67624059232299) (lf 67624059232299)) (lf 1990819) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 100067638165556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 11408850980) (lf 1646665) (lf 1646665)) (lf 8389533805) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 927840484922605620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332287348821) (lf 7969903264829696196658) (lf 53332287348821) (lf 53332287348821)) (lf 7986896951)) (node (node (lf 5301723143) (lf 864770301345923088) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299797) (lf 15570821224) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718556701) (lf 129755928952906) (lf 68725718556701) (lf 68725718556701)) (lf 1056891)) (node (node (lf 3691192343) (lf 123155772080156) (lf 3691192343) (lf 3691192343)) (node (lf 35738221977629) (lf 1062926485121433612) (lf 35738221977629) (lf 35738221977629)) (lf 7449944167) (lf 3326229)) (node (node (lf 990878240020267148) (lf 117659958689846) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314800843) (lf 491556) (lf 129207314800843) (lf 129207314800843)) (lf 16175194343) (lf 3359055))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 864793391090106426) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332287234073) (lf 1044936275599523896) (lf 53332287234073) (lf 53332287234073)) (lf 113643749955258445950943288)) (node (node (lf 1224996691971784716) (lf 13825064984) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 8707493781512778776584) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 134155183489116) (lf 1843423) (lf 1843423)) (lf 1958111)) (node (node (lf 48932092846089) (lf 9297996768450533867548) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 9002983962463372509196) (lf 1581121) (lf 1581121)) (lf 66528037642343) (lf 3195173)) (node (node (lf 1564827) (lf 119859653066816) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 16375513124) (lf 113813078204559) (lf 113813078204559)) (lf 1657395039200706664) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 983124) (lf 15100813457) (lf 15100813457)) (node (lf 133055538421906) (lf 129753513033766) (lf 133055538421906) (lf 133055538421906)) (lf 16846315699)) (node (node (lf 5033287691) (lf 79170474541072) (lf 5033287691) (lf 5033287691)) (node (lf 92487031319405306755432466) (lf 1135026961187029076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 1098987168514752572) (lf 121510733373595) (lf 121510733373595)) (lf 68727732084845)) (node (node (lf 12013723795) (lf 105558753935384) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 1098953083654209544) (lf 66524816023605) (lf 66524816023605)) (lf 942183) (lf 1157563658807279808)) (node (node (lf 14698111115) (lf 98967723868206) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 118757188632596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16846266603) (lf 3309875))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 810743596075876398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311441748119) (lf 9003056036550084984874) (lf 119311441748119) (lf 119311441748119)) (lf 112434676557187076642734132)) (node (node (lf 9731940491) (lf 119856431841296) (lf 9731940491) (lf 9731940491)) (node (lf 33538661834773) (lf 778276) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398294557) (lf 115462009143366) (lf 51133398294557) (lf 51133398294557)) (lf 139105067245789)) (node (node (lf 83418980840614172431630340) (lf 123153356161048) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 666609713080860684) (lf 138001260109995) (lf 138001260109995)) (lf 7852597349) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 113261777895476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745161) (lf 11945787428) (lf 57730333745161) (lf 57730333745161)) (lf 16980484331) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 12550758539) (lf 1008905279020630068) (lf 12550758539) (lf 12550758539)) (node (lf 66526963769431) (lf 118759201898546) (lf 66526963769431) (lf 66526963769431)) (lf 16577781975)) (node (node (lf 11745239183) (lf 10469212184) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 16376127604) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103053766813) (lf 9003056054142271029322) (lf 139103053766813) (lf 139103053766813)) (lf 1007727)) (node (node (lf 12282159251) (lf 6641611578635998052380) (lf 12282159251) (lf 12282159251)) (node (lf 11658630518499585720348) (lf 101164465455116) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 6912794663) (lf 3490073)) (node (node (lf 270351) (lf 138550679928886) (lf 270351) (lf 270351)) (node (lf 128656686538890) (lf 909835981346619428) (lf 128656686538890) (lf 128656686538890)) (lf 16040943791) (lf 3490127))) (node (node (node (lf 9740205138888510980100) (lf 10469531676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 963875881427320896) (lf 11745452175) (lf 11745452175)) (node (lf 103971162662587912732344344) (lf 9002902921859335503928) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 113643749955257345633878072)) (node (node (lf 9731956873) (lf 15033171992) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 8117233999950018412552) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 8117540285406610391122) (lf 1843297) (lf 1843297)) (lf 8658067577)) (node (node (lf 84628054252200188107194376) (lf 9298023790048298139676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806492703664705601568) (lf 945837291111481364) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13282160193960349040712) (lf 3326245)) (node (node (lf 8191210140627507527822) (lf 138551351017536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998050958) (lf 1044953867785797668) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16175177961) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 9003056034351061729318) (lf 51132995624981) (lf 51132995624981)) (lf 68727597867123)) (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 131949449314388) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 14764703804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 70926889492541)) (node (node (lf 14161436819) (lf 109956800512024) (lf 14161436819) (lf 14161436819)) (node (lf 105565532897460) (lf 8560199052099731406856) (lf 105565532897460) (lf 105565532897460)) (lf 1925349) (lf 3219847)) (node (node (lf 15944730714125) (lf 113261375242286) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 134150351650836) (lf 118211393167559) (lf 118211393167559)) (lf 16040943787) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 819754096281436212) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211661586583) (lf 11945869362) (lf 118211661586583) (lf 118211661586583)) (lf 1135041812513980596)) (node (node (lf 10537246853) (lf 138548129792016) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 12348809272) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 129755660517446) (lf 6510321749) (lf 6510321749)) (lf 141304224653533)) (node (node (lf 99516339626117) (lf 100066027552796) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 747674506507878412) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7852564517) (lf 3440913)) (node (node (lf 88521223348365) (lf 123157382692916) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512009) (lf 1098976173398310948) (lf 13490512009) (lf 13490512009)) (lf 1135039063399416036) (lf 3211591))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 1400973) (lf 9298122882434240004148) (lf 1400973) (lf 1400973)) (node (lf 66526426882073) (lf 134152364916786) (lf 66526426882073) (lf 66526426882073)) (lf 66528440393833)) (node (node (lf 11745222791) (lf 1008892084880637976) (lf 11745222791) (lf 11745222791)) (node (lf 134152566751380) (lf 5460866824533992112136) (lf 134152566751380) (lf 134152566751380)) (node (lf 1135030266232520860) (lf 129756465823826) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105591)) (node (node (lf 14429905047) (lf 7600869292068403839004) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 111060070252556) (lf 532543) (lf 532543)) (lf 15638257831) (lf 3490077)) (node (node (lf 188431) (lf 123157785346106) (lf 188431) (lf 188431)) (node (lf 6241738765) (lf 13556596772) (lf 6241738765) (lf 6241738765)) (lf 8855513644349823500462) (lf 3277139))) (node (node (node (lf 110510650499207) (lf 688163) (lf 110510650499207) (lf 110510650499207)) (node (lf 96218744414351) (lf 1008916274136907848) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034163414) (lf 118759604551736) (lf 15034163414) (lf 15034163414)) (lf 8389615675)) (node (node (lf 720655664502898824) (lf 810743593928343576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 1044909887320260616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 8707908156658962727000) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034801)) (node (node (lf 6107144219) (lf 963856087936303132) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 7748380189865518874644) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 132506789404873) (lf 3309863)) (node (node (lf 4362346525) (lf 13422755912) (lf 4362346525) (lf 4362346525)) (node (lf 50033618231379) (lf 1099005860212703268) (lf 50033618231379) (lf 50033618231379)) (lf 1990771) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 138553095848026) (lf 1400995) (lf 1400995)) (node (lf 64327672045589) (lf 7748542331546732412970) (lf 64327672045589) (lf 64327672045589)) (lf 66528306045013)) (node (node (lf 13624369291) (lf 95667175669776) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 1080987063925211232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 972892974139195452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 29139004497941) (lf 1008919572671741976) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 127552476479496) (lf 1531963) (lf 1531963)) (lf 1990887) (lf 3293443)) (node (node (lf 33537050976269) (lf 123156980039726) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 9002983966861419020308) (lf 118210990497927) (lf 118210990497927)) (lf 9224444023324234301610) (lf 3391803))) (node (node (node (lf 1155205) (lf 3309941) (lf 1155205) (lf 1155205)) (node (lf 1035927981061849222) (lf 864790090139303988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061571222) (lf 108863597101106) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 3154255887) (lf 7896017190651223769104) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864357) (lf 14093639762) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321693) (lf 115462277578826) (lf 6510321693) (lf 6510321693)) (lf 1153060609606975708)) (node (node (lf 98966516703364) (lf 113260167282716) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723839311931) (lf 9395535884) (lf 68723839311931) (lf 68723839311931)) (lf 16443613413) (lf 3178773)) (node (node (lf 720662262378037388) (lf 102266795671606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638012041) (lf 990893079265738788) (lf 15638012041) (lf 15638012041)) (lf 7584211023) (lf 3424585))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9298167918430513791028) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 891813885987225656) (lf 66526426865737) (lf 66526426865737)) (lf 66528306077753)) (node (node (lf 1187857) (lf 12214255640) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 7453115184498247565320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 129756868477016) (lf 794719) (lf 794719)) (lf 2056439)) (node (node (lf 18143619751945) (lf 8855247889082935050268) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581247) (lf 127552744914956) (lf 1581247) (lf 1581247)) (lf 16577781927) (lf 3473695)) (node (node (lf 1319055) (lf 109964048269376) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 14496235556) (lf 1695823) (lf 1695823)) (lf 13577380161132323242088) (lf 3359063))) (node (node (node (lf 900799099506311300) (lf 16107044899) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433745) (lf 1008916275747618888) (lf 1433745) (lf 1433745)) (node (lf 1794139) (lf 134152767569976) (lf 1794139) (lf 1794139)) (lf 16980599003)) (node (node (lf 3422724115) (lf 864790088797028376) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 97865662087176) (lf 1515577) (lf 1515577)) (lf 1153045214564942040) (lf 8657969217)) (node (node (lf 6107389979) (lf 85769960718364) (lf 6107389979) (lf 6107389979)) (node (lf 15369576581) (lf 101165002326036) (lf 15369576581) (lf 15369576581)) (lf 128108541542600) (lf 3309867)) (node (node (lf 6509830169) (lf 123159127523406) (lf 6509830169) (lf 6509830169)) (node (lf 102158438002440724053245970) (lf 11140562982) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7718199347) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 14630469716) (lf 12953329821) (lf 12953329821)) (node (lf 133055538446547) (lf 118758396592166) (lf 133055538446547) (lf 133055538446547)) (lf 16577880275)) (node (node (lf 1812045835) (lf 9663873040) (lf 1812045835) (lf 1812045835)) (node (lf 131954281660560) (lf 1008923970718318676) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139091) (lf 8707908139066776682552) (lf 138003542139091) (lf 138003542139091)) (lf 16846250171)) (node (node (lf 10403094675) (lf 1135006070465789976) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 7969822176946659196936) (lf 66524816023607) (lf 66524816023607)) (lf 843877) (lf 17248952545)) (node (node (lf 12550627475) (lf 9298140883638609985564) (lf 12550627475) (lf 12550627475)) (node (lf 1867908) (lf 111060607123476) (lf 1867908) (lf 1867908)) (lf 7315742763) (lf 3522863))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 138554572243056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 103367511432038939215052822) (lf 129753781469226) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 112434676557187077582258228)) (node (node (lf 1140957189) (lf 109960827043856) (lf 1140957189) (lf 1140957189)) (node (lf 31339638579237) (lf 12819005460) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555816989) (lf 1099005860212703292) (lf 53332555816989) (lf 53332555816989)) (lf 114852565098911132447113276)) (node (node (lf 83417800140907063963435012) (lf 1008923970718318616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 8707908112678497615880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1089999768121016482) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 102266661453876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745223) (lf 828760191729549348) (lf 57730333745223) (lf 57730333745223)) (lf 13429788193594314408036) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 12550791339) (lf 8855364995867386429492) (lf 12550791339) (lf 12550791339)) (node (lf 66526426882133) (lf 8560199075189475590194) (lf 66526426882133) (lf 66526426882133)) (lf 7986667575)) (node (node (lf 5301985295) (lf 963849490866536464) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 15570108511) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369885) (lf 134153975529546) (lf 8389369885) (lf 8389369885)) (lf 1056887)) (node (node (lf 5838675991) (lf 131951865233436) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 91268860657676) (lf 68723839311925) (lf 68723839311925)) (lf 7986815079) (lf 3375385)) (node (node (lf 990879889489035404) (lf 123157516910646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129206509461643) (lf 118753161871396) (lf 129206509461643) (lf 129206509461643)) (lf 16175194319) (lf 3408207))) (node (node (node (lf 40133852209159) (lf 3506559) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328850567594852366) (lf 1135009369001230394) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769369) (lf 1098979471933276216) (lf 66526963769369) (lf 66526963769369)) (lf 113643749955258445950812216)) (node (node (lf 1224996691971784712) (lf 688152) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 666607514057605128) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 129757942218856) (lf 1827035) (lf 1827035)) (lf 1958079)) (node (node (lf 84628054252200188107210772) (lf 864776895999770652) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806208975238779568160) (lf 8707908114877520871436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 66528037642313) (lf 3227941)) (node (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 131405532717199) (lf 972892974139195428) (lf 131405532717199) (lf 131405532717199)) (lf 132507192107241) (lf 3539287)))) (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 15101075617) (lf 16912449620) (lf 15101075617) (lf 15101075617)) (node (lf 64327403610195) (lf 134151559610406) (lf 64327403610195) (lf 64327403610195)) (lf 16309182643)) (node (node (lf 5033517067) (lf 963849490866044944) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 1080987063388209236) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139035) (lf 13556596796) (lf 138003542139035) (lf 138003542139035)) (lf 68727732084797)) (node (node (lf 14161207443) (lf 963875879145439256) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 108860778528776) (lf 66524279119897) (lf 66524279119897)) (lf 942115) (lf 3162371)) (node (node (lf 14698373275) (lf 100067235512366) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 120956211920916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726091) (lf 3326259))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 864786794020339758) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804250415303) (lf 828760191998033970) (lf 135804250415303) (lf 135804250415303)) (lf 139104664576181)) (node (node (lf 10537246859) (lf 123154966773776) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 12819152934) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 118760544075846) (lf 8389369947) (lf 8389369947)) (lf 139105067180253)) (node (node (lf 83418980840616371454885892) (lf 131949449314328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260044443) (lf 6789068428839538032652) (lf 138001260044443) (lf 138001260044443)) (lf 7047258149) (lf 3293453)) (node (node (lf 86322065875085) (lf 12080283700) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101532535098123534344) (lf 972875381952888868) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16175177957) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 15772115115) (lf 1080962874132299828) (lf 15772115115) (lf 15772115115)) (node (lf 53332287348761) (lf 120958225186866) (lf 53332287348761) (lf 53332287348761)) (lf 16577781943)) (node (node (lf 13892722831) (lf 810733698323546136) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025301) (lf 16375513183) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218653) (lf 118761349382226) (lf 139103322218653) (lf 139103322218653)) (lf 974959)) (node (node (lf 14429642899) (lf 6862999529118679597084) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696767540) (lf 8117396131735627300876) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16040927463) (lf 3375389)) (node (node (lf 221207) (lf 105565599039546) (lf 221207) (lf 221207)) (node (lf 128657491845258) (lf 13288128548) (lf 128657491845258) (lf 128657491845258)) (lf 16040911055) (lf 3539279))) (node (node (node (lf 9740205143286557491204) (lf 12080144436) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 8855446067257749012544) (lf 16040452267) (lf 16040452267)) (node (lf 103972048137830297584173080) (lf 111063023042616) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 2056315)) (node (node (lf 9731940489) (lf 16107044888) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 8707529810309797806088) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695256) (lf 9003056058540317540434) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 8658067569)) (node (node (lf 1269787) (lf 7896134290838605381660) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 972858889278357524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13282196222757368004680) (lf 3162407)) (node (node (lf 1318945) (lf 13422461000) (lf 1318945) (lf 1318945)) (node (lf 1071978770998018190) (lf 1062968266563715108) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17248952557) (lf 3293529)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 123159932829786) (lf 352291) (lf 352291)) (node (lf 64327135158293) (lf 97867943788586) (lf 64327135158293) (lf 64327135158293)) (lf 66528306159701)) (node (node (lf 11476787339) (lf 6641530507245635469328) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 138546787582036) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191345281055680184474) (lf 15570108476) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 963880277192015896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630964) (lf 115457848393736) (lf 12416630964) (lf 12416630964)) (lf 1990885) (lf 3227907)) (node (node (lf 33537051025429) (lf 11677630510) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486189767) (lf 8560235087493820203028) (lf 127007486189767) (lf 127007486189767)) (lf 16846250187) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 837768492375031860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135804116066455) (lf 972875381952970802) (lf 135804116066455) (lf 135804116066455)) (lf 138554908754100)) (node (node (lf 702640716170477700) (lf 7084360451406527102992) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 778300) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057749) (lf 134153707094086) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069)) (node (node (lf 85771907383428) (lf 102265050841116) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 801717702841630732) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15906709733) (lf 3457297)) (node (node (lf 121506840682645) (lf 131953475846196) (lf 121506840682645) (lf 121506840682645)) (node (lf 128107668906183) (lf 101159096746020) (lf 128107668906183) (lf 128107668906183)) (lf 1957999) (lf 3260743))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1941675) (lf 8265123228703135580212) (lf 1941675) (lf 1941675)) (node (lf 53332287332425) (lf 8117540267814424346674) (lf 53332287332425) (lf 53332287332425)) (lf 66528440295481)) (node (node (lf 13892706439) (lf 1080949679992307736) (lf 13892706439) (lf 13892706439)) (node (lf 134152768102548) (lf 630578717038575624) (lf 134152768102548) (lf 134152768102548)) (node (lf 1135030266232520860) (lf 134154512400466) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105583)) (node (node (lf 963870385950048390) (lf 810733700471226396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 115458116829196) (lf 516155) (lf 516155)) (lf 16040911047) (lf 3522845)) (node (node (lf 86441664369572614215221262) (lf 131953878499386) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480589) (lf 972888576092618788) (lf 7315480589) (lf 7315480589)) (lf 1974385) (lf 3293523))) (node (node (node (lf 110510650499205) (lf 1335380) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971431) (lf 109959216529480) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564376776) (lf 120958627840056) (lf 14564376776) (lf 14564376776)) (lf 8255135803)) (node (node (lf 1204243) (lf 864786790262095896) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 91268592222216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 9003074076237361938520) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658034785)) (node (node (lf 3959644179) (lf 981870486714220572) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 93468420816916) (lf 581699) (lf 581699)) (lf 132506789388489) (lf 3326247)) (node (node (lf 6509830173) (lf 138551887888456) (lf 6509830173) (lf 6509830173)) (node (lf 63227757748243) (lf 1099008059235991588) (lf 63227757748243) (lf 63227757748243)) (lf 7852679251) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (node (lf 12544308438262711230484) (lf 115460130095146) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 66528305913909)) (node (node (lf 13624500363) (lf 98965710602256) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 1135039055815180400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810525) (lf 1098993765584617532) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419804)) (node (node (lf 46731190542357) (lf 117653516222488) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 129751499767816) (lf 33539064487979) (lf 33539064487979)) (lf 1892515) (lf 3350935)) (node (node (lf 51129237020685) (lf 131953073193006) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177416278150) (lf 9003056024455457079316) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1941613) (lf 3244349))) (node (node (node (lf 1220741) (lf 3342709) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 8855301945472603127860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061472918) (lf 8117459203021131530290) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121147507)) (node (node (lf 5301739535) (lf 8855247882485865283600) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 14496292952) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057693) (lf 118760812511306) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609606910172)) (node (node (lf 1237015) (lf 10469670940) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 972854491231846412) (lf 33539064504349) (lf 33539064504349)) (lf 1941733) (lf 3195157)) (node (node (lf 8117288054694580748428) (lf 105565330604086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1044953874296258696) (lf 1044936275599491108) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584210991) (lf 3375437))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9298239976024551850036) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972287513) (lf 12348522552) (lf 48933972287513) (lf 48933972287513)) (lf 66528305946681)) (node (node (lf 9346855575561) (lf 12482723864) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 76974940848136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 134154915053656) (lf 778331) (lf 778331)) (lf 2056431)) (node (node (lf 31337759285257) (lf 9297969746852769595420) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 129751768203276) (lf 1564859) (lf 1564859)) (lf 15503777959) (lf 3490079)) (node (node (lf 1564833) (lf 113262583201856) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 14764703780) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1657386792662171752) (lf 3408215))) (node (node (node (lf 109960357789828) (lf 16107044931) (lf 109960357789828) (lf 109960357789828)) (node (lf 1974447) (lf 1135017065582624840) (lf 1974447) (lf 1974447)) (node (lf 51133398278219) (lf 9002956965054864048184) (lf 51133398278219) (lf 51133398278219)) (lf 16980598971)) (node (node (lf 5570207763) (lf 98961684070424) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 7748434226463977652232) (lf 35737953558581) (lf 35737953558581)) (lf 1013431976714764448) (lf 8657838145)) (node (node (lf 10537361555) (lf 1134992876326518812) (lf 10537361555) (lf 10537361555)) (node (lf 1867976) (lf 8117396136133673811988) (lf 1867976) (lf 1867976)) (lf 131957033582792) (lf 3359023)) (node (node (lf 4362346513) (lf 131955220676686) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020455122562727954) (lf 108862791794726) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577896691) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 15100813469) (lf 15033172052) (lf 15100813469) (lf 15100813469)) (node (lf 119861130453138) (lf 120957419880486) (lf 119861130453138) (lf 119861130453138)) (lf 16577880243)) (node (node (lf 2885787659) (lf 810727101253746704) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 117655797940308) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 9003074058645175894072) (lf 121510733439131) (lf 121510733439131)) (lf 16846119099)) (node (node (lf 12013707411) (lf 864791188308672536) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9127297032) (lf 66524279136281) (lf 66524279136281)) (lf 942181) (lf 17248952513)) (node (node (lf 14698111123) (lf 9298167905236374257692) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 8560199058696801173524) (lf 1630279) (lf 1630279)) (lf 7181262891) (lf 3162419))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 16912449656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119311441748167) (lf 134151828045866) (lf 119311441748167) (lf 119311441748167)) (lf 112434528969722038816768052)) (node (node (lf 1946296333) (lf 9664364560) (lf 1946296333) (lf 1946296333)) (node (lf 64325255864371) (lf 9932890132) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241869909) (lf 1099008059235991612) (lf 6241869909) (lf 6241869909)) (lf 114852675792886373586534460)) (node (node (lf 83418980732527781374738436) (lf 117655797940248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 9003056017858387312648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1876069) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 105565196386356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964745) (lf 97860561813540) (lf 48933166964745) (lf 48933166964745)) (lf 139104396091627) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 963869282075836468) (lf 11745452171) (lf 11745452171)) (node (lf 48934106603545) (lf 9002920932959310135346) (lf 48934106603545) (lf 48934106603545)) (lf 16577880279)) (node (node (lf 9731956875) (lf 79172890951696) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740181) (lf 15838576703) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 8117540281008563880010) (lf 139103322218715) (lf 139103322218715)) (lf 1056879)) (node (node (lf 3691175955) (lf 10469965852) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 97865930522636) (lf 68723839311901) (lf 68723839311901)) (lf 7047274567) (lf 3408153)) (node (node (lf 270363) (lf 131953610063926) (lf 270363) (lf 270363)) (node (lf 128657491869899) (lf 127550328635428) (lf 128657491869899) (lf 128657491869899)) (lf 16175194287) (lf 3440975))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 963875879145603136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426767385) (lf 108863999754296) (lf 66526426767385) (lf 66526426767385)) (lf 113643491687329514818043960)) (node (node (lf 1224996691971768328) (lf 14362001432) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 666607515668217864) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 134155988795496) (lf 1827031) (lf 1827031)) (lf 9445859000902036996286)) (node (node (lf 84628054252196339615170568) (lf 8265006121918684200988) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705601592) (lf 9003056020057410568204) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 108807751488355205487820872) (lf 3260709)) (node (node (lf 1237135) (lf 131954281152576) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 1098993765584617508) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16175194349) (lf 3178841)))) (node (node (node (node (lf 286739) (lf 3342691) (lf 286739) (lf 286739)) (node (lf 1008911880453062800) (lf 131955757547606) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933972369429) (lf 8117540261217354580006) (lf 48933972369429) (lf 48933972369429)) (lf 9224480056519836713138)) (node (node (lf 9597722763) (lf 1008885487810838544) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 123153356161108) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 14093533244) (lf 120410684874907) (lf 120410684874907)) (lf 68727732019261)) (node (node (lf 12013756563) (lf 1008911876090232856) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 8560181037701221892104) (lf 66524816023577) (lf 66524816023577)) (lf 106994141370981130044981282) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 105564793733166) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 127553281785876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726059) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 927837188803641390) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311441649815) (lf 101167015591986) (lf 119311441649815) (lf 119311441649815)) (lf 139104664461493)) (node (node (lf 9731940485) (lf 131951059927056) (lf 9731940485) (lf 9731940485)) (node (lf 29140480991253) (lf 11409285162) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 120959567364166) (lf 6241869853) (lf 6241869853)) (lf 141304224719085)) (node (node (lf 83418980840616371656237060) (lf 95667980976156) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855786745484361882) (lf 81373255860236) (lf 855786745484361882) (lf 855786745484361882)) (lf 7852630117) (lf 3375377)) (node (node (lf 121506572230805) (lf 117659824472116) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564270279) (lf 990889780730806308) (lf 14564270279) (lf 14564270279)) (lf 16980517101) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 1135006070466052148) (lf 15771984011) (lf 15771984011)) (node (lf 66526426882121) (lf 127555295051826) (lf 66526426882121) (lf 66526426882121)) (lf 16577650871)) (node (node (lf 11745222795) (lf 864776894657298456) (lf 11745222795) (lf 11745222795)) (node (lf 101167217918100) (lf 1099005860212703295) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553499295962) (lf 120960372670546) (lf 138553499295962) (lf 138553499295962)) (lf 115457138689183988937637950)) (node (node (lf 12282159239) (lf 7084360458003596869660) (lf 12282159239) (lf 12282159239)) (node (lf 11658900734477227950108) (lf 9395732492) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16577798375) (lf 3391773)) (node (node (lf 221199) (lf 109963645616186) (lf 221199) (lf 221199)) (node (lf 1053962173398212746) (lf 1044943972181000228) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16040911023) (lf 3162451))) (node (node (node (lf 9740205143287027277830) (lf 12483584058) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419407) (lf 1135012667536113728) (lf 11745419407) (lf 11745419407)) (node (lf 123709622509769) (lf 9002920936257845018680) (lf 123709622509769) (lf 123709622509769)) (lf 8389615731)) (node (node (lf 10805715085) (lf 983064) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 9002677715489687502856) (lf 135801968418967) (lf 135801968418967)) (node (lf 12986944728738600517664) (lf 8560280160873489334360) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 8658067553)) (node (node (lf 1946378251) (lf 8043708243428550230044) (lf 1946378251) (lf 1946378251)) (node (lf 12953526433) (lf 1098959680723779604) (lf 12953526433) (lf 12953526433)) (lf 13282196226605860044872) (lf 3211559)) (node (node (lf 2214830105) (lf 123158724870216) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 1098997064119549988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17248952553) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 131956025983066) (lf 417827) (lf 417827)) (node (lf 64327672078421) (lf 11408998442) (lf 64327672078421) (lf 64327672078421)) (lf 68727597867093)) (node (node (lf 13624270987) (lf 7084252365015470014480) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 1008923972329013334) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 15838576700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366077)) (node (node (lf 1220629) (lf 1008916274136809496) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 118756383326216) (lf 12886417590) (lf 12886417590)) (lf 1876131) (lf 3260675)) (node (node (lf 33537051025421) (lf 117659421818926) (lf 33537051025421) (lf 33537051025421)) (node (lf 113812943986823) (lf 8117540251321749930004) (lf 113812943986823) (lf 113812943986823)) (lf 16846250155) (lf 3506487))) (node (node (node (lf 1122437) (lf 3195253) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652258) (lf 8855274923874838855732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9076798002144061571270) (lf 1098976173398392882) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 134706416615604)) (node (node (lf 1171471) (lf 7379508356586416799760) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 13288333382) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555767837) (lf 8560262136579375169606) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131228)) (node (node (lf 98966516703378) (lf 105563585773596) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738222026805) (lf 828739301008506892) (lf 35738222026805) (lf 35738222026805)) (lf 16443580645) (lf 3490065)) (node (node (lf 121506840682637) (lf 12080578612) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638143177) (lf 12348489764) (lf 15638143177) (lf 15638143177)) (lf 7584211051) (lf 3293511))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 1941645) (lf 8855419039062914973748) (lf 1941645) (lf 1941645)) (node (lf 66526963769429) (lf 9002983983354093436978) (lf 66526963769429) (lf 66526963769429)) (lf 70926621122665)) (node (node (lf 13892968591) (lf 11677319192) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 630578718649188360) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 120960775323736) (lf 138553297944732) (lf 138553297944732)) (lf 2105567)) (node (node (lf 13745439023113) (lf 7896017197248293535772) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 118756651761676) (lf 516151) (lf 516151)) (lf 16040911015) (lf 3359007)) (node (node (lf 1319067) (lf 12483231802) (lf 1319067) (lf 1319067)) (node (lf 7315628045) (lf 1062960569982205988) (lf 7315628045) (lf 7315628045)) (lf 62129856946281) (lf 3342675))) (node (node (node (lf 79174032212100) (lf 15033720928) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 8265105225299742343240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159866687688) (lf 127555697705016) (lf 123159866687688) (lf 123159866687688)) (lf 16980599027)) (node (node (lf 1543675923) (lf 819754091852234776) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 93467615510536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345474265) (lf 9003074085033454960744) (lf 141302345474265) (lf 141302345474265)) (lf 8658034753)) (node (node (lf 3959644171) (lf 1008892084881096732) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 97866467393556) (lf 614467) (lf 614467)) (lf 131957033582820) (lf 3162411)) (node (node (lf 2214797329) (lf 13825114190) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222141603906) (lf 97867675353126) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7852679219) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 1315079680977813508) (lf 15033368672) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1761367) (lf 118758665027626) (lf 1761367) (lf 1761367)) (lf 68727329169461)) (node (node (lf 1155085) (lf 100065222246416) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 9127583752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 990910671452045372) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792889672658419772)) (node (node (lf 46730922074117) (lf 123151745450008) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064487963) (lf 134149546344456) (lf 33539064487963) (lf 33539064487963)) (lf 1990891) (lf 3482023)) (node (node (lf 51131384569877) (lf 11677925422) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575462789254) (lf 91263491948580) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 68727060930667) (lf 3277117))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 864790092555223092) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 9002902918560800620594) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121147479)) (node (node (lf 5301723147) (lf 864770298930003984) (lf 5301723147) (lf 5301723147)) (node (lf 33538661720085) (lf 14967046232) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389369941) (lf 120959835799626) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703836)) (node (node (lf 1677910035) (lf 117658213859356) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860085) (lf 990868890009763852) (lf 68723570860085) (lf 68723570860085)) (lf 2007269) (lf 3277077)) (node (node (lf 990879889489084564) (lf 109963377180726) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 1098979471933243428) (lf 1663051) (lf 1663051)) (lf 7449731119) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 864791192066850870) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426865689) (lf 972878680487854136) (lf 66526426865689) (lf 66526426865689)) (lf 66527500640313)) (node (node (lf 18143082815497) (lf 12885426200) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 8117197971152999383048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 127558113624156) (lf 778327) (lf 778327)) (lf 2023663)) (node (node (lf 48929945329673) (lf 7084387479601361141788) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564855) (lf 134149814779916) (lf 1564855) (lf 1564855)) (lf 9076870068535266164902) (lf 3522847)) (node (node (lf 1269911) (lf 12885590080) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 15570108452) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1657395039200723052) (lf 3424599))) (node (node (node (lf 109960827576454) (lf 1335416) (lf 109960827576454) (lf 109960827576454)) (node (lf 1581201) (lf 963883575726997582) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961242) (lf 8117540271112959230008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846315739)) (node (node (lf 5570256915) (lf 981883680853491736) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813337) (lf 8117369107938839773192) (lf 31339772813337) (lf 31339772813337)) (lf 9445746397716005191840) (lf 17249050865)) (node (node (lf 10537361547) (lf 8043744272225569259548) (lf 10537361547) (lf 10537361547)) (node (lf 1638532) (lf 9932603412) (lf 1638532) (lf 1638532)) (lf 131957033566408) (lf 3440943)) (node (node (lf 6509830161) (lf 13825409102) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222074355730) (lf 7969885243834116915238) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846332147) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p26530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139c21e443b89ce10ea178c35f05e10bd61af82f4853f087414f4299843a0a6214ec21d0539094610d8250886f139c21b443989ce10e227fc4e309fd126e272849a892f139424b449589ca125224cc4e5093113f627184fc89f7138c27d450189c6140268dc4e71a3534fe10e8d3e9a4f0d7c6934de5807a33f26f1c1650ff61d2642387489bc3157411c47e390021f8a3c9c8470f25377e122832e9bbb06040dd4ddb8376060c2674dd98e8220ea6ebc53d070937560c581369ba701742ae83a09ba3087433e8677053d033e06980cf0045373e26d86fd09e1358e37e8459096e04746dd8d631b95373619c84b71b55372e0f9833902e206926e4c18b018e07aa3aac7af0ea936ae1008daa9b8f05ec33a83f308fd371633e833089eb136c27a4dc3806e0e0a6e0c5530af536fe22f8457088a24922e0c5c30b8214926dec7fb108b211c4224dbb89b607d425b84f0937b26f446f830511b526f61878307137936e64ef89e107e6278a56bcad71b72067c0d08ad29b732bac0cd8ade9613154c2bb4ad795ce2b5c0ce8b089b6f014401a80769b6b1b4c36d86b69b5b18346d64da79b4e23ba6d9c17f015a06ea6d8c6ff0b5e1ae26d7c4e70c960e6421e4dad822610226d5c4db0dfa13c46a3836a9b531664292433386ba0cca6d3c9e9060627226d2c1090815368e01a81351b43007403b4d9f89ce138c2394d9d80a208ea6cdc55b0aae1b9a6ccc24506610a2610b82889b2f04242044d958cfa0cca6a0c6ff1a810dce38183729b2701b46c8c8190e4f1fd439347b18432154c11b477d8f621df26c7c0bb04cd0cd61ae833494ef0d7433e8334947f1bac30c86a09467173c2e585249463085404382428a071c14281490388ce29da47bc453089a114453d42fd85fa23dc4818a31061e28ca481c303060e28fa47bc2fd120623dc18288fa9b1b085404682429b1703f401882c5082a34746c4cd1502551d063fa87409b0f17bc2f486e68e871e843a147218aba1c82404c45709e11de61ad8709041a0dca3b8c7090a011cd638186bc828f07fc37c84db0b7a0d6405d831b0fee1ff442f882f0eae1df442e8735105a361413380e301ca177c2f0823f0a92011404380270b0a14a4121877b0ef21fd441f871b10121dc4008850f045a051c32181d50d9e05b433683349b0b16f41ac80bb04c9360e37883689b03136c37c84f28d8302c405686c100aa008a6bfc52f005634ba6bec5310b0a08540438227048235ee3bb87609ae71c246b94d7982be10640954d7784ee025c06b83ca9aeb02341204787909a1e1a6b9c4e3041a140a6b8c0cd01e50b761ab82dc9a8b0d4c6a24c15842a085c60a4d6f85c21c826b6c18302fe0f226b5c7a31ad3217c3be4d6783ba07a40794d6589b613cc0d18d638ff21d3e42a874e9ac31ec43e14d5f8cf219dc2924d5d8b22174a11cc2190471356e04983ca8e4308643904d5986b60dca6abc5370aed35560e780e29aa719ec26586bc9aa305cc2404d4f8b7a17821f5c4e901ae0faa6a6c0930799352e26586be9a93136c1008d4509e6351e3d587ff90021ffa6a2c20106d9350e33a817b064935062e086e6870300f41c04d3f8c1a044c14d41c58bfa18da0e1c1c303ae0712112c52d044934f62a5804b071d34ee0c280229a73088c69bc06b0e4b1d8c42787249a6b064423d868909ad34ce3ed885f0e8934c634a841b0c5108861088220844f084401782269a5f0844696c2c1044d208641f88209a570b04694c6970c51349e327815305e9349610882269a47006c00a807a9a4314541c24d1f882a03f40964d1d8a660b141134d1b8c9e054c21d4d1983ea0754278875710be1fda68bc12d1a2b1d9c39fc8250e7d344e01d83809a2319a4687c74b1002212209dc3570286190416f86690f1e217c42041378cf6125a040c13b002e04da03fc081002601fa686c4e30a05342e2cc809d079534261db83829a0f1a141984d058a1215aa67dc105020607aa3e9c56d0edb1f4c3b643eb8ba20faa360c1ad036602b40f5810319f51afe35f86d10d8133ee10c80b5004606b40d98cfa8eeb13a41f5471d8e3a1dd23dbc7f50f6d340e36785e110ba1ec642f88268e1f1c3c3d84d01820e04e23e9c84d10211f0641787c08eef21343bb47198e321f4a409c54707191c4e389881299ff15b428586208f671c4c3d9476f909e1dba67ec53f0709320e3798664986f21343b64c318f1230be41f8778985b1ff45ddc82f0e692ece0a681510045297e0a7814b0045242633d8183092d241e05d80e48e43017411d436b86a60daa38fc5bd0df2137405d81ff09e61fdc3fe87210e3e1fbc39a882d0902038c1ea85de8c73025413582508c6b18e428a863485fb0bf4484830d0602241a484c2fd14be0bfc48842fd86160bf418489088887116422b8443124d2e9e0ec81df03811b660bf818307991b5e36c86d7035e06d40f54ba583b607840e042a799060b045dd42238422088a152cba5054e30b2151cc2f054a0a8c15a8baa854b30cc1528bc2854f0a9c5e482a5186d2e965d282b705460ad45d942a7854e0aec5d34c2d985a2e9661882ad05822e92618cbbf055230c2616cbb5185a0ac46324c2f985e2edc1548c5c99f701640f54b2b80760e1256acad519f6009c0158b2a99f72b54572802f15a52b56014802d00622b5267cc20106d1) (q (ReplayFast.packedGroup 6 0x79c17c4ec780d205a2762c6710d453b0e36d86490c9e365c24b4ec182960bc275fc7c90ff90a5e08382969d7b054c21e4ebb817a02ec5174eb98c8a0b723e6c7590f993ade0a486451ae93ad60c381ea834f1d540d3485b82e219cc42d81a69d67081c7284eb18076375a757c685049a0cd2026c035009a008a756c0351d57013403b4ea9806e0dfa753c7490f4e0db2752c559073d3a8e1cb83e88e8f1d1c0d14ea199f604e274fc1830992070274ec5130a3e18da74dcb9119d21054669803b1a420dfc74cc46f08093a5e29b86369d2b04740d14e9386d6069c748c7530f553a3e05e80e29d1b168c72c4deb8e0237aa745c24514ed3a260be817f00453a1e0a181689d0b060c0e04e838c02365a3adcbbb0eb53a0611482f68f8b1fc43e24e7f904e177a73ec18114ed39ee29f86368e3f05ec33a871e9cf31b4c36d86bc9cef094412c4e758e0219f435e4e298de20cec7144e738c8e1b9a738c3c11cdf16fc1ee4e6d8c0e1b9a735c5bf04c939a62b68e678e261d8a732c7ab0ffe13d2731cd691b0901e602980789cc3165c1284e5f8d0a0cd272ec67b098e1af272dc7611a49396605d85bd1ac9385e1a38e169caf02ec0714e558dbe09da25ec4bd0dde13ca729c23f1b09394638285009c9f14fc1c14e4d8de2392e1b586a31c9320e43d24e4780d20392722c2011bf537b66f685de9c8700ec1bf4e278df6389a720c1cf1c5138fe61684f49c7b35a43974e3b8cea0f042404e3994be0bda71bc687093538d65dd80e29c6716b42924e31815e02ac0114e2f89b21262716c645029210926fbc5bb1bed38ae01c80b49c530dac70080e29c4f381c712cdf10bbd216e35187558eaa216a711c17b0901388602882389aab35540d34e1f8b8e17c270ec5530471386e29e837c9c3305140b44e178de20daa70ac1830931384e2dd83dc9c2315741cf4e0f83c203ca706c6710901382e1c983e89c1304740d245e38dbe10f22eec5e30d8e1772703c1f31c0b1bec1b54e0389921402700c7370f5537ae2668dea9bff1bf41b54dfd8ffe1e0a6fdc6fd06d637e66a384f29bef02f41ee4df5905a17826f9c67b093137c63d688329bdf082c28047478e9e1d1a6f6c83109e937ae10385009bbf1d2c3d5447f87e611fa6e4c4f310631ffc41847398e7203926e3c5bf04cd369e5dd87509b3319c423f4d8f9bce362e61680e49b07081c686404d809a013c0f54d798a6a15da6bac1d5101d359607185df0e731ce44194d518b8a0fb26a4c535161135062e285f09a630e4c21e416f82de1c32697c1130c1a0a72695c8390d4d051e1ae81468d8300e43604d1989b6346267fc52b19fd1c7e250871e9a3b07d46b24cf9805634e24dec0291af1202637a880882770c1c09d49078a5e34c2433c5331a5521961a98d4890c70d746ef486189ca372242fc4dd1b8d215633c8d4090a70d646c7484f86c23662426c9bd1b4d1dc62718770908f0d4c6c1483f8422362a2c3c5871ae920be26e8d5090270dd44094801806234723fac5331a5d08961088224843f084410f436d86a60db2132c35904c9090e10a82428483085412047f383fa241a279c4db09e50e261ba8388871f0dd41c742df86ae0b7a116c213045908ae109822a845f084c117426786b2099a130c35904c10b6e1ab82da84c70d64131428b842e0a2a3d7c35319f10da61a9836886cf0d4c1b3436586a60d921fdc37907f50e2e1ba838a871b0dd41c6439186ea0e421fbc37907ed0ffe1bc83fe87f30de41fc448189ba12021eec4e107b91d663d787588f5b1ebc3d647858f5e1e1239cc7af0e71075640081d48ea720043a947cb90021f2a3d0c8010fe51cde40087368e9720043a5476b8f421daa394c7a10e511e363d0878c80231fd400847ed8fea1fb2396c7f50e591f563fa87d4905b20bc41647c9905e1f223c0c82f0f011f7e42387de8f77211c3dd483990aa214a3f8c8550fe11f6642a87d88f7f21543df479b90aa1e6a405c85f10151c6e42f871a8fdf217c3f747db90be1f6a3e1c85f0f851e6642f87988f1f217c3c74825904a20e23f5c8250fd51e7e412879e8f3b20fc3ce472b907e1caa3f4c84f0fd1201642688048e1b213438647cf909a1f3a367c8670d9d217643086ce901f2194367480d90c61b3a405c85d0d9d143e405850e900f201c2874805900a143a3afc80f0a1d1d76406850e83ab1d740ea475b8eb607523acc75f03a91d5e3ac81d48e371d5c0ea40118e36004238bc71700211c5638a80108e231c44008470d8e1a0042696c2110a5e34b26f4c03d07090c961aa8324864f0d54193447f89ba11fa211c4df0845109626f842487bf13841ef43fd86f20ff2278c4db09e113b626d84ec89df136c2774dd589ca37526e7c2011b9d37161ae8dc4826f139409b450389c6140a1b9c35b06e5367610c8d9c9b53086c6d44d9586ba36526b7c55d1add379e0ff8d809a8b1bf46a24d8d8b0e3632113c531044d350e1aa8d429a7b0dd469e4d2180763482684c5391a11341e1ae8d069213132c484427786c209da1f7c4e907dd124e272849287d313a41f443e789d20f9a1f6c4e907d90bce1af82f285ef0d7c17b42f986be0be2198c35d06610cbe1ae832e8477086411d4237843208da11ec219047918e610d8638852f087414b429b843a0a6a11ac219046910fe273843e887b) (ReplayFast.packedGroup 6 0x2cfc3e783fb07fa107c23d847109ae13dc5c3c67d0d712cce16b82e116662cd62a48eca96530b141618b38964b2c9415982c516692c962fa80fd13da0ea459283fb083e0e7c5a84b258fae1dac1128b3a845b08b45af4ae18a8e0ea42b6422d81fa149c0128379045a2fd457082bf194d1c463b7871095c32fd41088b2900cb0194692422d963e145428985270a222f8c07e8025002e005400983790422088c78f87610ed21f3c393806505420abc15f822d008a011c570839f083e0fe423d83cd07aa2c92570cc6b187e2b846004b2598de311c6018ae185c20a6a116c7cf186e1c3c0128017002a004c1bc870d01122b8414d82d7164a0ea4645839f083e0fec1fc850b08f608b41e68c0305c231ba592c0a100d52b8600a8013188e0f341e5847b07b60fe420f839f187e204e1d4881280cb1da43a0812b1ea601944f643898a2a144c2888025002e00540098b8f07122b846734b0f857e3292570c0fd0a4e00942fa8ae119e62fac10882c507de20041fe87690ece11ec3a088251a3e18a448381910d12135c67743ef84220fba570cbdf14e317d407e821110021d843e7891387f6107c23a438988820fc41c4839f083e346c5708913164a29c467b4ae196ce2b84538c15f14e1244e07e8b0f02be244a587c0fd14e22fcc5878b139b12089a587c2a1055e0a6c62c4a7181fa17d41fd87d70e8604ac15082b3058a0a6c5d8438987122f3c65c8b0f107f057c41f438981fa10841c483a712272c9c57985f504220fec1f7cf5110010e26210844107e22204538891302be2c945938af315c20f541c4876910010e26210843708721b7c0f383890796244c5c3815f16250e263ea87b707b60fbc1c58389079a0024285847b07fd3eee36d86d31f7318bc35c49158c9e24527dbcd25069e1e743b2424b849606241974fad82020aa41458fad1a493ed62418da49f671bf42794fb19f4a19927d7c5330bee34941448fad8f0e1d827d5c1f31d253ea608085fb07f9203e7aa880e9f4f057c036400b80160a2a7d2c7ad10951e36145878d0ebd3e8e37b866510963e863d6836c9f3f1bdc1b64f9d8a26147c3184e2983fa38a27cdc70d0e753e6661b822a9f2f146c28a857a9f2b005c01080b49e5f0e8c03f4ab19ec23cbc5584d29882a17d46944f93884a0e1c1f64d658b4635927c8c36106b60a127c7c3a91ed93e360358d910ad5000e18e80029f17151c2b54f8986c23e1e1ad8d6705093e1630084089f070aec692475d8f6e1d727c0c7271ed93dfe28c85b28f931f243f04f7d90363dee3b582209ef304043864f778a7618c428f85b29eeb041c14f4f73828a3b9c7b8cd0f02c91df677f877d10a53dbe29d86b50c613db6023806c9ed700c40ae8ef28c67147c3194f698026007409c4f679cce15a27b2c5a110093d3e2cc809d04a12ab6556835f06c23d3c28882369ec716144024f6186be0d6c4264f5f802e0e127aec01307093d3e7a78aac9eb737644de4f598a5a39a41124f578e4a088a7aac4e1018a07527a9c7610ed21c343a080a302593d463ea87689e9f0d7c1b08385002608d27a6c0110ed13d2e2ae805d04791ec61af83610f613c7e01882b902ba3c7a7a4c01b01693d1e29c8de89e8b151c1c4405380a60e7a7a1c3b70af93d0629f8f3f806e0e1279ec6590832189a79dc53f16553ce63b388250c453cde30086309e6b0edc1be4f33876e3cc629c837c9e5f0d7c1ad83169e5b044c306829e9e5716342d94f298a720edc6894f278a722caa684c03d1a113c9641085a48007000c002824318620a2a791c7850d9d28e619c8a389e430c74518c58514611cae3958764929b253c4a6833b12b93c7e0958d1504493c761d48547008e0e3a78dc53f1b853c260188f089e33109c6cb4f17884e0ed42a8839e9e2b17ec08083fa9e27042409c4f118a7e3c3e1dc8dc29e1b189c785c8250ecd3c061dd8f009e1304ac39f87671a493c1e2fb86269e0b189c781c83d0ed63492780c5391b853bfe2de85de990b114c6424efd868a211a77dc3550ce6202a736c78f0f45182e3058e6c9df319cc3514ef796f631ec1628bb69deb082c2814e6f818a39ba779c06d0e4a3492778c0c70192008a700ce0106d93bbe0b8867306491dc610687709ddb1284775c3c1197d3ba61058d0c9dc307fc7474c8783fe13d2642c1450c7e108a42dc4c510b529e63b5875e924b0a1c30882d290b70d0442d491994be008c14782f492070c1c0a1864105bd23de47b8c850cba33da47bc6590cbe321a22ac45308be2a12227c4551256245c227892488ab23dc4818a96889b3b84491845512311126224844c924f1594513444988c6112248ac153087d11362268a7908ca2452226c44b089a2462224c4610892249a773c63f0cc93b960be81ba9dc7044408681ea94eb118c22c8a749dc3118422b89129dbf12e425d84b312f93b760fc83450de20c241b44edb86ba06040f54ed983020cd2743c0691d0d3ae62e880d707d90a960a48eb8852f0a8414b82a49daf00f409c4ed58f361e926ffc2011bfd388e33a8e229da706046ca4ed183fa361437d8d690f460db273fc1f10dda029c746457f901639fa2bec57d0a2215fa6aac1f10e6e1d4c6aa44bd814e07c425e8ecf985a038a745c1811d153b3612283348f2f052432281d50f2e0b723adc75b01c53b2e022822c9d93))) (q (q (ReplayFast.packedGroup 6 0x15342a786e6998f180c1648636997314e4689477b88ae1dea653c64105b9322e122879498df13247594c6b8306125a62cc20709f9015e02b81ea845b08b415782c518a508b61168b92988f182c14e44e989d203340f54c3f83f2059254bc2190aba357a4a7c1f303fa07e4441490b929e2a5c51d811b12152a5e091811d11f5253e467894f02422592221c4431256110c2238a96986f166404e84cb079930ae2e48524982702ec7678de690cb1bf443243df817a16ec1ef44ff841a1c2427f4c038c0618c2600c09b09160f325f6c6d50dba1ada5ebc4e51d692f5633e828d0666077c1784bd1840a3562203c4070a2a3d7a5e7c031058a2b3a5e5c5f705111a2e018868a8f371e6c4bb4bc18fb6210259cc2b91a4920060198b388b0f08444008d7b0b0d2ec616f87b78f6e1da25b0c2c316c12e7e0158aec96cf10543134b3980a22ce25b0c19f0d322b3a095c03102552cfe1638d00967b3d5c0364b3981da01da394c7290f712cce0228ef2950f1964210840d150d2ca610a85291ec52c960b28ddf06d1159e2cf8566961f011467c4aef806a368409c4aed8a5a088a573c2010dfa0db46a38dce8f9b1f341ee4ae5806a014403e4adf820e0a7256dc8310bbd2b66422880c8097012c2a5838c959f17d45678d1e88ab119422a404980921c3256bc53d1bd12b4e04e8599079d2b4679d86b881871b1c27940bf817e030c3864acf9bb218a2565c0c51cd526f64de836c954b20c42f04a718df60d9a4decdf50f5122067ab80709077042420348138b1a0f1a3eac4c5014e07c437683471c823a4a3cdc97d094625d23cac687031a0cd23c8c6f10ce2392a3c5c05d1c211dee26d84b50c2e20246de86648e87075c707473f8a563cf239dc7410faa04ac22983fa8e330a2c6188a3087ff345c11340ff806e00f407f8ae887fb1b7c2f840ff806e03fc578802504220b141ff83fd007600dc01e8ad687fb084401288010a660b1420a85f501fa0ff238bc2bf03361a2e68b8d248b4316341e5450f8c4211f62d1856687fb1d843b487670f9e1d0441283fd1a3e34d43144471842220021ffcd1f0e7e1d9c40043898b320f3207fc037163d020e733822280cb00ec01b803d004a0054009853f0a7a0dec29c806501fe105458f8013002a009407f8083064f10545af40838026005401280ff082a2f8c0098015004a03fc20a808319d1028e03180a88107004c00a802501fe105404180a307aa3312051c0250a4e088c3b0870f0a2600541e583db05be144c00a83cb079a10542078413002614442728ce31596337465a848b073e0f8c05140838a26144467b8bf316ce2c9c5878013044e1d9c3cf87690e821d843e78c37042203f4012801506f20c9c6098045010a1c340438089010630ac66583cd08f60e2412d822b0a16152c1ff8cb9083e0e7a1c4cad1159e009400a8251063632940cd834b024a0d3c0fc815702ba1a4c0ea87ab06d90c9e009823904b609a46be8c2a81ff0c9c5c7408586f203fc042870c864f2ba459783271726144c293851116d20e245c2442f899e060c26c43ef8306126a1c4c3cd0796088c3b0870f07b60b7c208840d170613941cf83e3154a2e345c5848b014710bc051432787aa2e42051c1eb09f211e2032c025002a004c1c4806501462cbc5c885130a4e14445b48b93064e0f545c243278bea088c3b087cf0e1e0f341e5847b07b60ff41fb8009083e0e7c4098b82845b0ac45bb41938b4215aa051caed15ca2bbc56985f50146089c3b3882510ce2b9a051c2c115cd019628985270a22009400b8015002608b40328af10bea03f41bc8211058a028c57183ef07f60ff420f847b073e0f3456c8adb0a8e160c23e850f15be209439f86291a3e1a240c884d681472c7416285f501fa29c411387610ed21d9c3e78741104a0ff468f86291e7a241c23d81910d12135c59040658bea03f428a85130a4e1444238806501460b1469287610ed21d9c3e78741104a0fec1fe89bd1a3e18a420f847b032206743448475079a135c67883d5198d028e2fa80fd0a26149c28883791756085c15981930e821f5468f8b33008e028c00842df8a8e0ea4023838c832720ec2fa8f3d03261cec3e78b28832720ec2fa86270ca6196c5f086290d163cf438e80fd06f2347c095819302ae2c9438c8bab0f16085c144828b06361dcc16f8549008a08ac287825b0b0a09445d142df8ef60b7c3c887950f361e041938585010e143c12087170a860304133471d858634a40cd883b0e82347a032c5110a4e01942fa80fd0a2a144c1bc874305420b0c15e829b0e3a1ee43eb881b07f60ff420f847b073e0f3459c85470752011c1c6856b11020f043af85a117ad2ce65e883d517951c7616b871d166a2e7c1708bb496670fec20f839f17991d0e288852700ca17d407e8743106a20ec3e7874107f6347c20f819b13da0e7c1d48bc08e87149c03285f50a263cf459487d70e86347c0cd8bc2965317d407e8b2587f60ff420f847b079a11d45f683d517a9019607e837904220b1403244718bea03f45928b2908e234943b087690ece1f3c3a0882507f60ff44de8d1f0c52107c23d81910d1212c426b847516c111c65948b4308e22cca59bc2e104752cce41e8d29167111c65a185f5165203f43a1871d137a347c0958b3d0322057459b8b33053e2ce4694819f106a) (ReplayFast.packedGroup 6 0x132470a5081806602d20d5c11b035541fe26284af09822a2a773cfa51dcd41f615f8b92912f07e40f78896a0f731dc32c8c7aa0f331cc83bccdd0cb6336283ac5890b6541ce10084f4a0e31624837c5b10a4941b641c869c8f5f1bf43d750438dba410c2d781c90b8140362e48393201941ae089840aa0d3131c35b48c3a0d241ac461830d111141ae184830b112141a64db88b5061e221a53dc28d14f60cca7b9cf731a19419e0eb850094eb1b7436a86b894e7113453a846708be29ca7a4c0131e9141960ec82f6a08b2c5c8228c72a0c704c40dd4ffb8dba1b7c7fd5061851a092a82fc62d05220b4282ec099208d416e28e85210ba5416637b8368a0af314c1548be2a0ab2f0c61982b11931414e084813485b7050c16d5051819a0fa2536c6f50dee29b2827c0c900bd41360158d37043d2ffe023804517fd412e58b8cad07523362824c20103ea07ec46750478b260942822c15d171540f66778448829f03240a7805e889f144481e44498892113a821c62d1b61410631f885c92c70cdc1a1834512c540fe2a48bfe92cf243c0f78966964b051459250258a6222020d5c343204a3a440d5503d8a26174a81dc59107950246048808f03d540e6009801501b140de225891c951f0a346ca8a7b83be0bd253aca75151e117453d42a582a60a9417c5035804204d2817c307205d408e18790229ed73dac3a2502388be408a743ce870ccd40ce3f187aa8c3b051431f845f061a1872818c3c1198540be37581ef08be047430b8f70a05b24c4815c11d135940a620089149d270a547495019896e4062813c21d05f140960f9834306d13ec63ca84d09ed705cc38d4efd8a36147c2e94a3f83f21bdc22f8efd097e0d147d887a50d9220e451f4d8982360d0c7b5485d89c2362433a885c9ed707bc7b58368a04704740fc83470986211c7b5c7a70f561d243a98f6a9ee3050c3208f70a0430c244db4f6385ea0bcc0a782388eaf3d8c3ab4fb1861e3b7430c8fb0a03f1edc78e501d83020a34199501b84320874179501983de13c43fd87f90e921d3c7b5cf6b02c921763f8885ca02f15342bb50158dca1b8c0d781331de207aa809c02b1a6e2e7a615c5cd1855404637586170cc9403e1848b2583f22c9230ec1210c3a3dc2806c2a512292c9608d83431649402e01c8134a013158c40242a5843a183429241498c8a052436e86df0fbe1e4c152500785862fba362c3a100b60be20b5c1210c3a05aa307cbb308790a9621182a507e20a1c307466b8c0218da333c66b0d8a199a802c1830815400e19d86730c2e1a82800c0d903d51ebe10083430f5d3ffe30e861914193f3621e8fcd086d3ff6204849a9ff7126c0ef843e9ff3048449e4ff783f6050c6f14ff58c2e186447e47558eaa06927f9c61f136d3fc64228ee70cca19044e14fef8c32185c4d64ecb861e3b2a7f6c15310c134ae3758edd068a18646954feb81fa1a2a0d4c11d03513fa62658e149fcf210c3324f719ee219927f2c46f0a05378e6f184ee9fc7054c17c4fe18292108a4bccfe112f2256a7f0c11b023a29324bcc12112f13f7e0fd81f711593f7637a8a22845b08b45f18b6905662eaa394c0471e3a1ca40354fdb96b6196c5af4fd98dde12d42784fd7851a0b4a7eac3f308453f4e1f98c709fa30f0465d4fcf88de33ba2ecc6f30bb13f360a6840a9f970a346ca4df9851a36540ef82f8994f050c65347af897637e43d74fc98c7e1092421c83910853f1e37c84f49f8b050c0b24fc38df213b27e0c4c709313efe2a38f589f7b33ec0aa4881805622027dcc3930ba534ae69587a49f5f06340c2840a9a1f00ac5cf83a9008e34da0b4c1691a1e19927d6c15305ed3e667cc876095c700ac0178ae29f372c7467283a919653c9679287649ee7076421e4ec583b234320e3c3a71961069e0b981a71d8906a60d481c703551d2e018822283931b7436a8fb882d719ac424874b02cf05ac0e481669ed707340d24f638f26329a7abc05904752a4e47689e70606271a496c8ed1446114c5074921924224b454984591535344602e8238951b19046888e028edb1db42b54921951a24a422b8920951b119422f8a8c8ef719043bd4f5585f20c52226ca7508993af650e8ebd13cd3d4e00a801b00f93d46028804f05f13cf637a81fb08ca13d2779c3d507b938662298e189ddf1c3c1c74ecb83f2119475e4dcf9b9e351c3d74ebd8dfa39943d74eb582e2346274fc65b19e93a4e0c0833295b32b6433445d98bb219a4743c845105509d613a85d29ce33e6c0964e6b840606ea72bc5f701f60a2a725c0fb179539064208664966f145428882e1166e007414f46c184321b02567c415159d38ee2fd8fac87ff00bc1ff4b13805e2c4a70bc4531ee51e5e26f879699ef191c67b4b6188262d82694c2c31a5138461588fae8e2f00bc38b477b8dd61dea38ec52f0e391df62de877c9c1f0ae47b54e0383ee3a1a6bbc3611aed110e6df8442982707fc6094dfb805e088a59cc031167137d61ac8f5494eb119453a4dd9818a39c26c4c17b1c7535f60fe8e569af707fc6fd480989b6202269ac3411ddd345e1038e029a2707cc70b4909840e3a7a3d7c6fd0f5d139627289089a03151c2a48bfc979f10545e74241810e161412040a389060f32044c3770112028c3864cf78a462ecc011839b087933be3278ebc9997)) (q (ReplayFast.packedGroup 6 0x26dc505861f144d42ee2b289b49d0f159474389169cab395417c50b98b7a245a855c1fd06d5245e37989169e4713841ac85bf1e46099a853ce0101c534560188d25024b345409250a58c02101284dc5bb025142565058565141142360ed81e1016239ac83181331de141c601e837ea0b716541e34f4d8dba1b442f84e6f8ae615d46af491f8de6247a712c6f7040235142308e64825f2b2c73787cb0f0504a637d8e2506cd001609780050251087e7a6821ea083073c1ee4ff1867624d27f4c53d0b653f4e4e789390672276a7e3c93713d60d044e64bcf8a662f3a694c52f1a511c76016871c9f8306e4853489783ee225a536c6f314d93eb633d8fc0994f0c1c6534e93805608926eac5311bf534463408e92990319ec7f447cd8c9e3eb22aec55d1a21022601380888f1b13843e6473b842e1e320e4c0fd0e7503260648c81039237527d5d08d1f8d3d7637a84f09e1716c41c24df1802e007403e4deda08e0962064c0c900ea32040e483849bab370c06442a5854a346a640c0c9190216c46e1432981320ca4087818e9b9b006400f807c8e5307e43944dc9872633ba6dcc0751bad32062d880c900ea0e12419c0371bad123e1108f0b0c5509d625784bb1511026e04d848f031d032e6688cab07522c52064c28304ea32040648275215609ec634844f06f903262208833215609d4105827b18d23bf4227827f0daa1b7c2378e2f0a02032c07984c7016e032420290ad05ee21346f482d5059e18441438db91b92237c4f389e913c2277c08e81ef0de6385a6e4c35303e637244e48a11143205cc3cb4dc98dee0db47f887a69b7324f44a08fd3127d320636a8ee890ef0d54820483384ea1b5477490ab04ea09ec634905b1dfa113c13f86dd0daa20cc35c82590b2621da634c20b1ae120ce41985b106f920ce2ce82fb215609d4105827b04fe1b542da86df08de0c5c71787430a02032c7ae8fcb05f2131c56b8dad1066237c49b8db91f56277a419c83303e621a44768a091b9a04745bf4833928a20cc4654adb8df22b6c7e148778dbe38bc84a8876960b155c11b47299be24262371c6f91b92177a13ac7290dc637b423c844d04e91b964ed89f3061e238213ac1c90dba1b5435c9017215609642c9821b0c5a09fc15080db0dbe38bc84d852504ea155417b86e48e5342ac371825904361b7436a86b90c5a164c0e485250aaa426c13a90171bda09fc36f83a301b638bc1de82f708e6213420f8de915aa1ca463b46e5909a1b92434cdd521311b966408bb9160a40dc63446e39bda09fc85586dd1c5e1d0c0658255066a16c437286dd0dc61b5436f8fa10c5a21a4838838515ae366c00b82cf05ee0a7a7d0cad705a937b685586dd0daa42ec6f681c90d720964164827b0b2642ac3a18d9504a200541c1483390621bec0fc8fa110653af61468dc49bdb1b7412a90ab0e860cd406590bb0b3a0bec13f85b50eaa37b48528ebd217221bc25d9093128942ee36e86d5217615346ab8d790d7105264e38149141d42ee85586dd0daa42ec0e486b904b218b4164821b0b26426c29282750aaa0ef413f86df2179110e22188e51416119450350c1862e42fe48a8472a17b0c5c7f18472a17709ec12a85b10b1209fc85586dd1c5e1d0c06583351eba42f42e990bb0aaa0ef285ece2f0dbe173418b82f90522087429250bb8dbe42ec43bc2c910ed42ee220859d05f61b7436a85b50d7612743aa90b99d7a21bc8498ae713cd3d762d88f5d215909d62ab8274a147276c43289eea06f14b41d480471a6d405616482f88197080c717874301e635c473581c10196416c80a4de383f6378a6f6c9ef13e223848518dec9be337c481b4e059baa381285bca2313ce0c3c4764ebda16e3af26eacdf1106116866ea85a0a16f42dc8498942a16f424c71389e4a16b08241b950afa15e0c5a855d0ab015e0e12859c2d5212e0b42858c2d5215f0b8416950ad8aae08e2855c5b1039142a621f8472a14f00e482946298bea18a27d5c11d171137364ea8339128921de17c831690eb04d4169487186723eaa437c9e512860ce44e9486990ea21dc43f845710ea21dc43888691b9a21ba852d0a508c2118c47750a591d6119c50f50a393e627b422b89eea14301142988d37805634dc6924d5d87c2357284fc5f50c4541ae21f860d8c1a41aa5fec5311a49259e023804517f921761aa885c8eab1d544b3509b8dba1b5435c81c92135427636e86d50d79426e3168c2aa11b1be45524fab82e23eaa80ac131202941261838f709bdb1be40fd8dec94e707e4187909892cf41244b3472998ce1ca4581492b8dee42341b6491f9f8e159455249178aca1782226c44d14e6245c48f845b1255426637d836c9ff73fec23948318df6177a2eecfc3106217727fdcffb09a1425e0838134a12b155c29250938df237b274ac1ef1d2913d610086fd09ea351c6ff50378df6176a6dfc4551b7e40dc48f4e2f83b2079c0794755a09207e40f988d28d4719cc0b887550d45299614f82d29313061c717496193120cec1a389609313262419c8a649f7315547dc5091897213ca82ec3ef099d332637286e30b26094482e809503d52d8e5b183d51991423e30b8cdc9dbb186476e908d9f4a199a845cd2f122938262618e08964b114c59250898b463be2843c393087d421631682d292d70cf419f896aa107) (ReplayFast.packedGroup 6 0xf5c23e801700420e14289812707e23cd2113c2c51625049e23e8017070a14e41bf83a3044e0ffc5d58c4b1892313c0af840f024d0ffe23e8017070a14e429f837f01ea089c08b8441075e2eac627822d1876247468780a707fd11f65d4847d1756312429880fd0e2e30ca23ecbaf08fa0f547c04baf87ae31325d4c47d044e0f541eb90df1752312c48ec227005a2ebc1be891d075e2eac6248c3b04222e7c1bc80fd008e343c3b080a10e192ebe29f8c53082a31225d4c409175e109c5d48c4d15fa3ccc6224baf98862bf462a4ba98812107c5d48afd187a2eba5d4cc391751437e23e83d507ae103c6248c4d1f032bf46204c399f0230e261ecc3d1f03437c78e4af99f021da223ec22707aa0f5c28f8515070a0df400a8af908fa103c79acc4d1882028c6244af987aa24745d58c4118962e7c1e583af0ec20f6c61d870f05bd24766278f35189511f628a8385002a147c11383d507ae11040af847d189a313c620910d01460f2c61d8c492216108448e447d844e057c28a837d07462eac093c529005a2e7c3b488810e821c9c053806d0012049a113c11707aa0f5c57c916115f60e8c780914d006e0ecc5d58c4f189630ec67e85310a8e08b462982270cb21d9c3b188250e2611f4315516195f6453401b8c4b19fa10646294aff8c022bf6241840a95f30df4754837f0a262bfc57c801500ca028c57e4fff85423ffa72cc1f1014e3962703c3490c321a9a258c3391c0d069e25881a6a117422c69346338a2618ca4b5c53f12bf0e8c1be494d929a258c4b5895ea2bf12cc52d4f219e420aa43bb8761044d39ce2738e72a2bb182c14f4d658dda3592334c5150b65072e137823881cf0ecc78d40e181c2072c07345e18de61e9c3d48845105a1784334515b86ae050c3ac47d983be0cca20ec4f1083a1f643fc51598c920bdc17c82910631455e24e87708e6b19f439a50898dda42226b0cd611bb1455618887cc954b16f437c8aa5190d454e2428404a2a33fbc4dc514f8c1a24528a6c3b91d51452e1638318a293059c753c1f91d4d0a2608082888b1b16341e6514783f243227decfbd03d50f1e89482071a1a1b4c01b83c70e573aa41c283b30a2a3f321e3c0371bae0f1a054c02f1a4a1cac0544ef58a6a450c2d94a87871209621e3cea907663aa401b82071a1a1b5477a9129220e02c48a383c722920e1429f83bb0a2a10145438ce919a6339432c840d14152a1e8a58b5f16a22d545438b5aa2970f546628cbb19522a1c6605149840e343436a910722523bd47549147078e02c48a251478a26450c88b514599b632f41ea8b56a287146428985768a3b147428b8576a283346c390513f8b1a096289ec33b139d44ee677855d0f9944e614782f08e2314e4886422b8e2208aa89bc5490ad5223e0fc81fd111d44d610a80870e1943c600d90f09e0714cc78186289e5714f47955133807602d2733c52d173e399c5704f999f32088a898c97911d9351e6438d47213144be0c18207099206fa896c7f10fb93dae7b581648b9f0d842e786e6a257080c05881c0a24b449c29f84fd03ae3cdc892512989923162893c701098e13ea892c4970da213ea891c4c7026d062e68684fd0d6218c20c3c18b030d442623c847307264422890c20b09f941663508e4920b1447e1d7910ea21344241f6511d8a7616ca88cc3110ef138de0c68e371b5a446288dc18d22331a1c19941ab861206aa88bcf3f077944560ec81baa22714dc3185111835e04d2887c53f06f944361d8837c9a631b543698d30830f061c011510b887210dc0f386df07d92a361838a8c86d33a441b4510983ce10fa71bc18d1c6d419e0f083e89f5b1dac5fe46838e02131c8338fac8cff19fc3418524a20f03341f65035802a40d2882c6ff0d71440e134855ca20309ec2ae50ff8076024c05a4a838cb22a0a3fac02f0fe943f63808ee8a1f71c0427d50f98746390a87bc01d026943d61dc807e80f300dc1d98078a1e70ecc1bf50f1802a01da3dbc7b71e8943be1628e92a1db00e47ca81349be311bc6b943f789ba137c2fa83f68fcf37c409a446b803a10221fcc4df09b6057c207846b07f21f3c3f350eb8fd61ed2874c08f01261dd27a2c4e109be3d121fcc4dd09be03f41fc50e78e1e3c72872c70509f535063828d408717011c1c542898bf60a22871c65f075615c269cc02b016a036c69c50e18ec22e7a86fc7b90ed62e7a86ec6970a5e16923abc0f901ee03ec3ab50db898e1dc2719c5a91c652a362338a8c871302741c450d98e0a171428081db07d9435e325843ca1ab1464289857a9e0b14cc7824ff38c2e3fca302c6090c0a1b9a869c6470dce182421f45ff858a1a2a2a9c553047517f62ff85fd0dcd3b9e0fe86f71dce0db2868c67109521a72867c1310266033a6e3c0c51b8d399637e82011cca0db2699c11d088e05946998422a19b0db40e987a70e923b1a865c1fd06063a9c701506f8b5641ba072c1fd01c9380631f84530cd134c61c98d3103ce0fb2072ce0101c943260a2863f0dee0db43d387490fbe211461f8c85082a19927e4c14508a63f22763c1f71d8d377e6ef9098990f1be464350c78de6321c3fd87fd108a20b433085e18d9a1782038c30f1a8901be038800100dd43161d18cb920950e0e29c8382a12b42544f650bd8ab21b9a7ffcfff2179430e29e8382a17b)))) (q (q (ReplayFast.packedGroup 6 0x7aa6cfc11d08be41221b4c1f306720da46e540a9833602a255fc54b1009138e6cf84e3157d47363b187131f150a2e2fd828aa39709a412c51c98a2a15da8e3c02b1eb12cce0158b32a38b066c49851c38bea2ca28e0cb0905f146fe70e827d161146f6140857ca377146c31b4003863a000a782c02f1e09139e2b2894689c7138c2738442a37300c47ac4d8b8ffa2eec88647bd9b1617c21cec37f06fa004c288839c890305cc1e083d90f7a1f0c3f783dd0d9612028dbc4b910c93b761868edca36b131c6f7442390b21e8442b87df0845442e19d8dce9c7b0c448858a7b05ea1b4471e51b380663aaa4bcd1b312f2282c22c88eea36723ac50f845f140d46c62ae8ceea35f041c16581388c8f1e5414f414d8c8e053421c51ad897212b452a45718b7a15c28d5c6ed0b463bfa8d4c0bb1b1d469e2d18868a2cb12ec8b251a58b7a07fc2b84e498972391202bc05b00ad35560538d5494e31bb430c830b0d3e3924538519ba03a0a3452f919a80e3200c3d68070a347035401151a1a0de09347dd8524a33f02cc0568bb29b1f07fc6c74647886e33bc323829aa33b09f47a7517f8eba0e3285ec05f004528e633d86b8843f084410f4571897228e22b7c03d1e2514162b885050add3e9e0148fa69783155485e47c188be0fcc5e046458f821912407c4ad0b76168c3768671101e216434e5153806217dc8bf473b81f617dc39d41e583c607920b5c45f02d53a363768e8c9ddb1bc4776494d86c625326a3c2011a8d44e62968f82964b1bdc59250738dfa41ca831c60922a52ce62968b38911f0804447500d829644e21e2c5c90789033e42f80ce8d470d04351416b861a05aa592c30f164938260f78e08835707e40d545cd8b9a403251fc30d147d36261848d88a0071bc4801479786ae1e5a13ac4c104e905f60be9062a3371b6c17c5199819a1dd2895c4cb22551b1e0fe872f177635a43d488530d8e0db28cbc3c1025d46562328f3d060e24943fd4e5d8e0239721b2c7ab06c9464e2cf8804a323116457340038bf6000c71d4e85840a3a128c7c59d04b1463624484729fb3115c7ec518b817a03928c4c1fd2131461e2448474a25b079c13b485f8a2e00641c247c1a25a217a395c3c10f811b0e10e821b1b89172e2e582768d4f00dc39546a58d4e1b0c352518586222f42885c6db0da6442c19949258c82050c3a48793108a05946538665022e24928c1c5d120751e2e213878aa3031524296856c824b0b142388031024901ee01b807aa2ff0ac4782517d8956130c25b8a98a2f72d3c649819d16fd45e624d84950cf613624dec6fb137945de3a181baa2eb07e46ef8c3e9c1b12cc43246458c8a38326b0c5bd1ac220c28b9c2091ab138f60ec8d588fe71fcc71e8852a2e31b7435d44f18dde13c27b5c4dd023a3daa211c3f3084607346cc516f8cfa36c28b6c6db0d7545ae0fb90489b570cec6d551698926075c820c6d10a0116fe27085be951b1bcc2b28a8c9fc307e484c4e0d87e63f826c5c59d1c99353e0ff8d8a923f16f448f47398e72353a383c70717a1203e3e587a10782410470645bf8b7e203a836d06d0ff130c62fd8c30a2cf1bc40724e6d9cda0b728b2c0a7182506960f98173034934d676a8d3483cb07943734c3182022e6e18e828b18623632045c181065d0126045804894f30844298858314f234924b1c2c1057e2e6a4a6c94d12c5458e6b984d28fb30a3417982f10db61f628b0c6db0d71450605d910d83fe038a767c1ff1d9e13ca11dc2e90475442e0eb8d58a1c307fc8494e13840a0dca3e2c5bb21251f0670987c5105d030e3de87c10f861ff406183dca1bf185c868491f88c2247a800c1df03b206fa7f1c5c507cd2eb61608bac9f6b05f409881be9ee3185c22f8f709f03390c83881bc978318fc1878c851782199251cc5a30dc525361a3894c92c725344b18a38856b31ec5f182b519313cd635986ad0dcd3be614683189ddb0cec77c4e9f894212ec25989749ba712e42598a0c8b1316242c586e699e727dc7768a04988b02448004c43861a269a152c3990c9e0a92620c9e913ae0cec5134c3d9366115c4d6497988ae30f246ac97911aa048c480458799ba2e2c65e8bdb0b0e307a61ec8e508ca282a1fdc3eb07f530e60dc8c5897d704c41694bbf8912044c68d4bbd8c02102a1e2c0d107892ebe5f5865b17dd2ea674f8cf2970f288c18689b4923b193c18a48078e062e1a3e4c713226d1ed660182ce818f033406383ca8e2f2ef432c8bbe8c4302b481a41c9881e0722005c31d0016090a1e2c3c50ee9159e35a911c80cb0dfc032837c8a1f18fc22981450b7602f41ee87c9084512263278fe288fb120c30643ff8726441a1fac04706f21c3c38683f51e390fee8a08dd28327165424483cc824f1814205400f824e11f41ff8375024e0f541eb83a3189a2ddc6208de91bca3d1c293851518a6313c7da8bab0a8e3124108800f0bea312c1dc8afb173e43843b188050e26064a007c4210a8e0dd432c840d0bea0fec0078009071e1ed438787b3104a204440385670c410ffe1eb83d5024e11f41ff8529074631345bb8c41187637a46f283af0a2a314c6258bab0cb237543b38763104a1c4c2b885a319fe10347da8c4888fb41c45bb43ff989e0ec461d43fb8bea151c29784210cb20fec3e887cf0e2620d4287412787aa) (q (ReplayFast.packedGroup 6 0x2654505893d114e2824953c6f31cb1064e0c986e6a54b132c0e14fc79f8e27aa23ecd2708fa2452951d1c922252b4e5698f4ea5430e2488d8f4ea53f2e2c5ab819b19212b4e88d8ad2a393146c8e4529d94424a6e19d89d2a533237419d88f0a52f277c506834712794a560ee81baa52730ac1f652918aca27a2351c1ef023a130c3514333851a0ccc947c6db1df1406e9068e388cd3147c3344da1802e3682305cdb720351706170860b0b8108ae07d822aa2970a34198501ba1e200d403b8e3922963d426cfc1ef1b3d02a615f80a88f831bdc3e044238952108a024c37500911436375850c9a6707e480d4a9183de34ca340c4bb15210a563408294a3a71c0c8e951b58e0246d2864c4830a260f34010851508153dc642f85249b3708a46cd4eb789be3ada7b5c1ef1ed508ae109822a8b7f0d642df450d860e3dc21fac50d07e9406e22290c88eaf0d5c3ab4d33828a34ca152c2a519dd1a9e8a686a69c0f1bac7034919a03624628dcc549237138ce0db81b122b917062d6885f1c6617042af528d9a0215aa945ca91097e261a8fecedf152225da77bd1fd1ded030e06183d8a5130c3c49b5287803608e2942ca0b13be0c3c472528393ca287c18788ea99eb053c7184b6396c633d282cc6eb20b14a0617882f7043a483271cd01b1c7149fe1868a6892470c2c1848922821f043c0f54295852a0cc281ec85f1de13fc649c89f5068e276a4ecc9d91fe10c164e689bb060a275a7e3d03d11e127667e38347067227627f8c9491fe224da548c4c1098a2a4293ec6bf1472134293dc09904a1284e49f8347142525364a68fc6a4f32ecc213805ea4ef3ab4093506d8dde41b427952758b821b9a739ce730dcd49ce36c8238a4e315d4292526f8d2e2c7a936c485099d49ae0f9836ca20b19f488252698cf61b9a933c1310266008a1b3c6f706cd49965838c91074e3222931c51107091f9e01a87e69b372ab46cd526199b6497e66b83d119794976244855d1229496e2fb8a7986ee29e28d8d1b1091149661d48af09f7b082c0794c6390be07040e180351d11316e0c38494976b3a247de4b019f92278214dcc5b16022ed481b8c62830b0cd40c2829b0661495e29d8630a4ab0d7c52f802303d6043c17c4f23994a07aa6b8c0c51e45359e1698ddd053d0c0e47589e5060627121f1c7431ace35c41f1525399f604d2928c4bb096624f2927c9e5143e274c4a1924d8dee21c28a3ca2711e227ac5068a13061e451a925c01b0741485e2fe86309dc73b8c86b8524a1e700dc879464b8c96485a568c6ff0be21b7456852498c2e277a923c49f13091db62a4876d1669491601d8bb287fb1b4c1fe4ef985ee3be417c524399f6402a920c2a10c6948fe52f8316a47b144428d8630a4771f3423a523990be008a91bc5f717c548d65f08b3b07aa2f4a919c099004548c62688a3909b10cb61af81530c9e07ac19686e6a45f236446f830b11dd3b2e4db89a713663b2c46c522d8bfa182c16951fda3fa0af615e82bb172548ae4498069127148a6458806913e5489e90682f89aaf332c6ab52258aa2435a2cdc6db0b364832911c55f0a49329600d8ca487c7015c1d0405b80b60f8c0f552218db208d290fc52d1a29487690686e6a07b0c0c4e54d3f888240f20a6cd3f0299486e2c586810a4939ce739864b0a49486628a8404a42f0e642af521583f62222909cce90cb633925d4c8f7175148467568408a41f196c65a83a9163d483632686490a4912660c384988b2b16543734fdb88be4042652c02102a910d61588b4680b7016c21a4c5f98be3f6c652865d19413f6e32d865f194531967ed8b4a98bf3194631865918bd482e2af8d5ea413217c37f8e6f0d7108ee2ad823aa40f10ac8bc84d0a40b0784901c1db037d48060db81b103d547fe1ed8d0aa3fb0af45b451fba15e0c628fcc2b91e1117fe07e85fea3d347a464c51f78d5e17f27a5c2e11e953e3602285491f192d960838022968703bc07481ea912b2d0c44a88870246220a44ac11d024222525a1c88b1172046c44c4b4196ca2d0c2948b4096cb14b42988b64a3eb09342cd51f38cfe124a8f8c10b02a90af615c82bd17c547be34d869919d140562bd8319062e153c80a51ed8a5e2b3a8f5cbb3087143ae8758468a3d30b145bf51e7858a328a69dccdd171633345ab8cdb1a762f6a14dc60b05354796108821317410f3e2ca83ce892312440f251e397c22f7434d8bc2a3c319fc24c51df865a0942752c67b031d34ee07e82268313062469d4435886a3a928eecef101e501c60388f3ca3b71e5430651d9882a2c7a80cc45902420c2437e8343203138f61468e3c8f170ebc3c551d78dd61b2434686629adb033c13b46d980b201540f545c983c235b436c85c907d9392e1598e4aa3ab008409c51d38cfa1aea8e8c09903d5473e1028ddca3670f2c1e48595092d138e298822080af138c02b4eab89c63aaa8aec4e323652f062718bc0988b138c622458989c61622093c4e3024d3cd62718f349f7b138c7de4ea189c63a82869c4e322b9173e27185ce9dc7138c8694c4789c6311a048c4e30121181627186048bfb138c2fe4ccb89c6332a6c3c4e31b0d182e271860a9db7138c76d4ead89c63b8a026c4e30099372e2718eac90ab138c42a4d9b89c6366a360c4e30d8133ee2718cfa8dcf138c37341eb89c6) (ReplayFast.packedGroup 6 0x6c46224ea5846e366c33e8229155a08dc11a92211b36006c00e8ea4a5af26944988339134d45467ff9151136d2b3e0148ace9b2701142a48d92a5ab24dc05388a2897b02ec25e52d39abe1ae2925c4b715cd474604a91d0988f041c62343c5878a492a6e1c2911b854b464f2834514414b3e88d84cea59b01a446f510b915a228c459910b114138ae0dc8e2aa0cb4834832505b9db21e5482d505d88524172965c9df15ce281a441c1ff03ea220a964c8410cc14b0e0f0805ea57709f42ae4d939b2615aa770c4ef185a443477080bb13254a7649e89df140e12ec4325299816602b471c5277812202d292fd29911bd4936053924ca48f26dc22289aea3d3280c47284531415471e1c28017024d3dd61688f7505a90bfe17f92baa33704c4360519980260e7a3cbc0bb0f2d462e66d8b5707ae335a8bec697159d3c966368c7907a231d24b4cf25044525864b089689bb700746ed513d87aa31b288ecb0302be2dea889c547238d43de4f688e108be27ca86bd0d708ba116c47750d7a1ae23924b9c45312e5435e2338a0aa1870b546214e1f8e0a387a50ac99b13f6465c50a50a18736017a225c9af136e112c4d9478d8b761e327cbcb171f2e2f6a83ecb1717b6336c7cbd0a118093c6e66585249df3483417b40d78ba2035c13b4ec9910a22c418788a281870f0405e80c29cab10ec2214e3386e6075c53b4ddb8036063c36c4dcd802643da6e1d20d05e50fee1fd83bc8c57042c14f462581de03a492145078c56141c31243018582317217fc2ff11de0c0446d42ff861a0bfa61ecc3d136d36de615919899db1b6470e4b9d9f2e3a5a0a8d13b046a157411b815121ad2e5e2de9092972b042c14e4b7387ce0fa436f8ec895cb30ac1f34a9b9bb6070a537d09906da29b454d4a63a2fa12d4923496992d2298c1a08a6e845f08bc496c35f062d1f9e62a8b97055e2fa2117c7e7045e3c6a400c2831eed1f9e18c8317045e24b45728f531b9a00d403f827b01da1f9c8cd8800925b0c6418b822f1fae01fc13d80ed1ea600dc400cdc32186144c73b46d793ea44f44ed422f8dae0a0c117831706320b2440082551e0200dc1fe8f5100ed200611786d706320b2418b828321e2217c53382590066200403b923f1ea2456436986db07fa24b435e911294cf14ec2d785e70bda485a36bc22f0dae01d467e476f98660abc5bf46d7845e43cc42f90f1050a0c5c36b826b04d23c0401b853f14d648fc8ac46d790be43c46d0828506320b2418b803700ee48fc06780511ca91a6e34d851f0c5a447234dc53b146618c42d592c0845f08bc18c460b858241f21ddd1e9178508be879822f062e0ee4677422f877608ba1e3c8c51116114c463422f845e0c5c1e390f110be0bec36b83fd1e9a1dbc6d8860b0066200452f8ef9016a38cc75983b914ce110c6488cdb19ae1a6c4f54a678772110c6488e65253924b601990f11c6602d2305c31707fa182c878885f006e0ee403b8a5f00a23be412c892d208e17c438292c6925b0964169828d23391dbe13e822e8daf08bc1e390f30bda179c18b885f0b5216b4906860b0b831704169422f877643cc1e382851d720c5c6d090f110be299c01b83b900ee297c067803f00a245646db8a6b0a4e144c1e5822f016a38cc62c422f862e45646d084090dae0b5c15082fb050a096c8a2890d045e018449689f72316229a117cb73172a08bc3b78763044248d25b5c40d08322daa5cacb9519da103c5ce4b95881a10645ca4b73981a103420c8b729b6f095429e8db6a447342c12c4db989ee49dc26b4db7946609da533c3c721e6299c01b83b9050a3ae48788443222e336c28983cb228a02d4719925e94d728cc13b8249241a488a533d0f3078e0a1418b885f04aa299c16990b105ca0a44535870b0b123fa2535c5b114d341bc519855e94cf3684878885f006a36dc1638a5f019e3952488c035036a06bc755427584ea25da486c90d1222111422988e4922324442238a68921b29ac486845f14cd32fe22f88e697cb46e45c8487597ca2db420a8bee878f0c6465f885f1b7201d403980f101d64b0c011809903d621d418b815301da02741e38473258f110c8a243c787720f1a962c617228d48de5e983d517c148ce91b8baa90eb03c40758cbf00ea01cc43a4cbf81da36e412c487590be0c5c18c9233258621d2618cccf184232fc6188c4ca58733ec08582d292d325844b4508585224212960c6af0d52487295fc38907d548ce171810b246607aa88ac1df22294af60c3849a8cff19fc24b43fb87f61572760c35f02163b022cdc6df0b354aee4db89a3060e236295cd14f08e5043e14e8efd188d042e085810e8c97192c6af52778cfe1b9a85dc7010c6939a62968e6904452bf64d38e651365028e051851f15f9124624892768c6726dc85d89a88b2316441e642ff85fe27222b3c5670d6a18ca117c549045d462e37d918aa4d31c0c93445959dfa17f22c8c5910b294ade08d8166a56b30ac88352b384063772917c2ad05822eaa041d1810a5a020a810c6332239310e9178c431eff0c3c8104c43988627a2664c3e907ce3ae40ed81e719913b8e2888f7e8bc7178c77146d79b46360c36b8c58a563333466e8bdb253e2f3e5e78b8aa5234a444f34e4d8d96393290ec35f24394abe6498b5903362e32956cfcd08854aae0648f34a553))) (q (q (ReplayFast.packedGroup 6 0x4a20eec1dd0631104e1f383e90daa25ca0eec18509fa077412a853d20ea16cc771866915ae104c5148316882711bc1698dad075e0e141db83b90882217c2c3835f05ca0d9c6dc8961258a104a2c3c017007a29922accb7f19222c1c0af858689fb14f40ee85b3030a095412b84fd1dea276484244fd8f2a397c26b81d709f907760c2870104aa14f46f4838505a6005c0ee91710d763744858828512e609da0eec53d1bd2077479983af12b907760c287011a1a0774356853d1bd2217c96e855893132dac5f3840f16dd257642f853d14d20a1245dc3a9195d13567958fe909aa19a42c589890c8d06160c28e1a8b0f0eec8f341859176161c385825504ae14f483a85b30cd22b5c0e18dd7030a25347af822d22f6324c4ac84b912b93d7e99a82989baf161c385853d0b662b5c1699335062d20fe1ae879505260e142058275006e2e346718cd7199e2c6441f8bdc86bb3d7c14f41858b160d746839335030922ee2c3870b1e56095c56b8fe90b1622ec26c842f037611cc0ee905d0b1122ee2c38fe90cd21c2c79593290b162b5c12a82571bae136421784cf002e06ec1f781dd062a10242c482e911754ca62c38fe90b162b5c3858f2b04aa0b4c994933586be0b942c4532989b2133c8a583ee8b0f161c1424fb19db23ec28f3cbc3160e32649948bfa979f2f6c66e8bcf199935de5c091e71789161e18c933510be095456b85ab0a7a161c7a193368b0f45c412d8317216235dc15284430b0d4cd618c86b306c21ab496e8ad710be14f499a9337875e29a65348316a66b16ac12b885f26694216998930d169d156612b822f062e0ef4842855920dd4cd635983610d5a4b7456b853d1066445c2ac8525210a0c5a999c413083610445c4407b80a201ea998cc91192a196464c532f99c6196466f52ff87d6157497f4c9d881e106464e4a698b564834858908514d100b6016803116754c5698a917aa65b2da45ec841517c54cae2098ccf23c310545c64413972633542098ce2907720ec0c191e084e709cc11a53298a662cca993ce6719cd4c9658a8bd91956399c6685323896a10724b0c96125f94c8666b8cdd082233320b4c641028605a298fc5f705623ce679c8220a63b076c686531b8e0237ba947c28d251e0cc26edcddb04714c1e98381c2a63326dc7f988b4910f221c45c497383b61402468c97311a12236222888c953312bc54c53179e9e332298ac19f03422cba989c6a91aad4c4635486af1aad480e1f685c924052dde8678bc88edf1dbc15f82a916ed1b8e36586e2a32b07ec8ca4d8b814e24ba5dacd8b09d913be0998bb4829313bc3fd85b505f60c443718148a61f1bcc2ef46658dea1992986c947014e22c2985c2c722354c2618b923f05f1064e27b8192a60f04e408281c0a60b4aac35992d8a60719643115301944227ac513807111e14be66d692e705a5466e05680b300453a7e35486af0c5a4be2530c229155a466a4c1c5950c6d09d674f898304e90cde19b893492cb28ec530833d12c94bfe1f483e701aa42b28f0cd971076146c8f04bc983c2076c0dd424b8f2a092c1e643df870e0f7a5e3cbc7178a19645e442ab85562da297ecc95160e2f0c7338c88a5e721944d346998d323c0a225c44b21c1359e0be8d66a3474bcc37340d181a2468a97dd22d15b6288c47689c70dea3f7c8ca4adf87762b7c82a51718daa45c2953c10b21a548b64a188ad143a266c9538a1ea2db1b4c8b64f87a45a224a409c6411f45173e13f83188ab315645e085cf1f0d16862d08812a5f3366c83752c18d360a122abc53b091224543008f3720de16ac2ab92c0a5ef16f409452f5a5b210ea82acbef20a934be13c8318948306d40d781ea917712246978d1a916b29045298d331209221e44388b51a6622ea8eac01523a94bce6cd85d2a5e3423407952ef9e7234928c3d187062d4bb62a48f98a5bb332c6bc4a2b917228ec5158a4d03fa4b72975c85f0b62357c35d520b90be16c4905509b949e28ec51a833b21354ba652f82f892ab25542578a48a4171aec36e920a9fc317847f0464b8dba192a4d1c9a3134a26bc4d884a70c894a5e4db89b9136a26ac4d88fef101d426e51d8a4d2136290a6b6cd6d05090d9e14382fb062e0a344ef8a0d252e24f450589d11a6a0d9a973c6051b2d40ce8198fc8924f249c51252e5898212fc4a44985897e13042538984a38348348e044a3949e128c52452e389422922970c4b9149d09d674f8274a5bf346c221529b94424a6c4f252dd8b7a21a24c1c4a70982260a96dc9c511d628744f2814322e94b2e0c18494a31b463418b4987930e12a44c1522f940e374c96551ad940e39944ef4a558966129c52a4d2f9a5e18328afd1ad22bd1a0676f868112b134be3ca8d2ea1c326d44d9889d131616f4870409b8222026a916c8b3068222827b7cf6f0d6a19a272cc933127e2504322893481c3029c070497b8de625ea6b2c5bb1ac925ee44e8e59131525ce4b9897aa0af227405389309dfb3bf49164c57936a26cc44e898b22ca24c25f7d22f20ad2eb696d8bef055a2eb25f7cc5705522fba96dcca3186a0ac45e252d98db61b7c3708e728e433ae439080d6a3b70c44117514ba3b63cb21ddd14b077528de4ad8a5d068228da8a5c60b17c60b0c5b44a2d813a0cac1284a298d0a452a47aca29145a0c3447a4c45836e) (ReplayFast.packedGroup 6 0x1ef21b0c319021d05463da82d4821f054429d810f04aa217c56b8385059e005c3018c030b5e16ac3548a2d06c20a1434d8a3304ee0a7c0f08ecc86c338cc1b99065053d0c9e5e0911682a33e84087c3d3021e14ec42f83610ace408419385ab0d521abc1b98e1306b609e43bc92dd03ae07640a88637038a110c28d86010c063d8c09b82ff04ea31fa1e9c10f07a614ec31b860305450f4e220810f04ae16746f283610ace070c1e982790ef213321e9c10f06c20c9e621832686c316bc31a4327821e14ec12b8567204218dc14283610d5e18042fe85d10b420f4a087c10f0bd6173456b8326872b0e5494945cd821e0a046218ad71dee26dc22085af153211bc2e688869533043c1408c4315ae3bdc54c44cd8c96133254cc44115f92a461bc821e95171c9c004806c94e314b47be856c8947457c2514a69807a42ca25cccaf16322f747338cde8943128425c8a8a94c70284031821e8bc7178c83b4297852e3bda52ac85f16ed13f625d84fc945b086474f4a2b9a16416a514c1052221268e0c1912a930f0c3c699497b81aa3a8a139c05504e525ce2cc8a2c92c70d6c934494b81624aca492c21d16c923ee183892491e7004c93c48c38a6e4052441c1df240d20fe1ba917e8e770d1453846c38d864682370c2b30e750aa61ab8eb680070aa4001405b8dc2016a41dc2fb17511e6e3cd8a63130d1e5e2db85b91009128e2518a4a8efb28642528a1e853b20ec28a8d9683430a747ae419f8c0e06840cf8b2c8d833a240e0464ba62a4aba266c95912b613344a5460796f231840ce8b488b9b26e44d789a71fde3b9a2c7cd2708e50f4e5a58c6d07a631d22c6ca1f138a0c1c47540d7a57e035a0b1c16102c62ba2266c5bd21260a760fd8882841b29549718a4a8293095c14e8ad70292445408781c303ba473c102835b0622217c1698d671e5a19a43038689099a1c0c13c8efd041a421c22192b08903146c3248f62853b2b5c16a810f8292043c14e853d0b66163c2c58ed920ea07747958ad70cd2120438490831ebe095c1168bc90eea4a5a26ac0fd01f63122240c149021e0a740ee820515ae095c54d430184522ab4360429d95ae3bdc08781490b3a095c14e827918863bd41808207225e36cc6ee858d136e257426a83eb21350c0614e82791dee191214ec14904ae445477b810f0cd2167418082070ef23774772829d090228ac4db84d518e6117c47d88f31202241447c833b25ed1356237931918f512064db82fd1186192c17886f304521df43cb43018292043c12b8285040a2a6a087c1490b620c0456b838500260774381835b04ae070c35684cd040a3b9488a82551cfa09e42d885ab0b3a217c18a920d243a42b417c810f041a17342404301829237ac0a481851c26191215ac6d325b108362d885ab03864a9488a86b308e6183496c9086830b0c0415a82b705762f0a0a4c149030a09e41068ad70776315a193cef712ba26da153c963054d05460a88326829308347d081490cd206141888ee306e20d6c29e85b30b12194456b82d304aa135413c8f2b0b3a217c41f83af08522b948f9922d04ea4cac679483f841a3e840a48669030a0c4429e8ad705a6095426a883e92c7338c15b8c9292c329dc14f495da0f2178c83d48f591ae267c187898e830b08340c28ad70c8f3bdc16a8645988630f457e4301856a0c045db45e38cba197c67342a7854e318219ad21b066908362ce820d0bc61c243bc8ad704f214f42d98647062a4cd411686448c8f1c241ad87790a7a16cc2c486691dc60c446f886508bc70774323808118863ac42f14233a48e268a106c59d041a08cc88c8ad704f20eec322c9b7136a25ec4984233841a19140ee85b10b56217c906825520be41bc1428a33046644b417b479791ea0c3c479464b947a0c3c48046459886095c0ee80810bc50836322820d0c8f07747d04645841a0774758808105fa178e5bd8c5d1dee47145a5420d841a1de2193c5e30c963ee47394149829207743818ad706b6217c2ce820d064e11041d783b70776438429e85ab241a191479a8a3308e640a42684645a5d608cc9054327841a05242d58ad70a7a167419384810c370a946778f4b2361120622190e1088b35dc4b1900716d90c9e13c81dc841b0c540a4c1dd15ae0bec18881490a7a08341c280150b561c0c16980171ba21aec26383cd093a0d6c96e8255229600dc13c8ea504ae0e8c2ce8d7308820ebc23792a905a60a1c150885f064e29dc14a816d15ca1114322861b014e28644ff8ebb09011916465892f127e24cc0fb8796888b224c455889f1162221445483f30c822a42193c4451cb2186c0539325064e2cba30dc0a7165e2d145af8b3b15ba047430d8b32888b22ac450889f0c8a22a21aec35d1422111c477435d888a32fa0a4cad70292077438192eb0a36474c188853d06ba0b4a0a4c1dd06222b5c0a482d304aa452a0a4c1dd06b61c0c356849d062216ac42f853d0b3a052422083af08e60e1473980150b6a3fec8c192fa829314f40a483848b0f3f7c441414995ae0b4c356849d03ba0c4438185ab06b6167400b84d104aa09e47d8864721a6181c0a484379f7210da0a4c5b5088648b456d814911da07bc4a244fd898a2a620eec18503ba095c12a853d15ae070c26685b306322f2485785cb050907760ee8e1a81ff03fc58a41298d96)) (q (ReplayFast.packedGroup 6 0x4862222c5751bd61a240c8839d075e2574881875d0c1a0b4c7aa413b94ea030c5e486bf04b230dc3ba91151aee352c6f586890322111409d839d075e1d7672a8bce888b183416989b6827715d43ae80c31aee352c3448191088a453409d475d8f361a9e3b7853119c911162ba8deb0d1206445e792ad0a2a20fa09dd2fd264a04ec3538ae915ba2c7c38e8b1c81871afc24e8d771a9629d42ba8deb0372359c7218d210a4e144c6a68ad1088a0ebc8a683e7018611ca353c02b1a4a1d9c412909f264e32d209dcbe315e22b3c5b440c381620eec22083a3013e217c0c8841f233e10fc306840b05a603d44db80c302762f7c5e98be115e248cc5e68bab0ac60ddc2c18f1d042e1d7209dc13b16362c445748afb163e2c742b1803124b504ee015813b1cb5030e45e8a4514ae296448081f7018504ee3c3870f0de61a9c6738b8f1962313c0928e4b1a7a04ea353c02b0ac63c7465a8cb31952496c61d44458d7e06e46bb8d4b10be37ac2228443233e10ec306822d05a630f2222cd770aea352c6b385131a9a1afc69081b910be1a240c884451ba2467c21d86a70c1a2c5c1698c4b19b233745ed8cdb197a00ac4db85f70b0625a42b18a789ba310145e745a181c644342d0488f911e0db26ccd2031ab535de3699160900f09ac31c88070509354e0f192948c8f1ac43558ccb0aed15d679885391ace3c046a98e130aea217c6f58d7704b23e246cc8285049209b47a381c30c8e36e635886ab0bfa3c6a6cccf471691354e2ba857d1e0214e46b38d531aef043c56b8b489aa714e46b38d5304b1359e05983849aa714e42ba85770a9e3d0c3888f01239237ac344819104aa094c7c48d531a963d1c7e68ad5080a0eec9568cdd199a2e2c8f68cda9aa7296c16681c30d621aac6ab457590be37ac37f85af1aa63cc47378db10aea3cec67e8f330e22445412c801707122ef421c92c68cc71bdc33145759e6215d46f44d5d8cf239da69ac045167934ce14083188be31bfc2f84d31988633ce221847318e525a6298896899d70df41bf85112331315654c81ea97e714cc15d92ee90bb129c42e4a2f8b76315238bc5bb0b7a28ba2f2c7170cbe19745f945a78dfe14dc35485a70bca47dc78d4cbf86f2470a41fd11706f92036031883e8dbf1b7c4064cb788c641ca23fc17308fd326e0dc924298ff17848c44c61878237da62bc1f908a618fc1878fa2901b11bc1c98d31263a0fb23f8c5bb234d1f761878fe081cb07dc03484670dee0c3c86680e483a318fc33883f3190a1f743ef87f1101a07446cc4c55817a07dc1878a73189321a43d587370f963bcc07146df87261b5436f846f1ee51ce60fb80690e7130a661486f91fb930a650e86f3143d027604e8258848716141214c1184fe08ba5facd351a252fc62998f388c4f14cc1108767104a189c78385f518912f9e18192da967b00ac59e42b38566395a2a5c54b207e32da5dfc10f1c350ba6174823693df27bc47089f3137e1bd637a9194975307c405381a2964711e45914b818b7a3a1a5bcc203038204c40998a3296ef1a5c7814b6f87362efc7184b6d8806135a4bac4ad20fe25d25b5cb8f19ce0b145ef4b65a65e335a54dc39b15352d2610191768aab15546ae4b33963e339c1d48cb4965b4ccc9954afd87522d4254dcbb3209d2a6621592108a97151c2a58c1094cf29342d18a4e94b7472474b4a4b9da64b3a519d03d148128b633e894f8e021ae23bec275046507963be8946813302640f2859723bd24b61ea8cc0921f38c407948cfa29e349a119ccdf163232bc81b8bdc843308cc4d6405d8432017401148c18a7e300a19ac85f0669221e28891ba8fcf14fc66347bd856a10fa3dad02724a91e6e3b78bf10a5e2fca3b7c52d0a5614a45fa473d9852327c62a8cf117d233ac001c585000517862b285e08d8b27c42d189f485571dbc5d582ab1785168644785a103ee230234dca1d0b46288230dc8af0b4622ca08ac1e7022a03422c3c5871fbe23aa2f6c49b25864af22d0c88f0b42243a2f3c1ff1dc117363d9873c829b33bc0a645c187262b922d4cb3b16be0b1459745a183fe48522b3d1b30929155e4a788ce86bb0d748f444ff875e0fa227ec6eb0d39112e68d86c4886f4b444d943d389fa1e6a1b3c65914e10256128927b012a3c8a1b0d1fd1dbe4a2a193c95d030a26da0eec1dd149612fc52d41dd89664b820a4c6211c55043e087836103ba0a041b881491bca14f413c835b04ae217c1c28f7700261ad42d586a92626070c27f83670c5a0c9c83743679eee1ad4663859d0c6e071428d860123ee08e421b836704ea04dc0ef8f5486cf112c22187e6829305240eec10f03ba0d9c4968a6686cf217c14283190d360c5a1afc40f02be23920eec10f03ba09f42d685eb06c216a442f85ed0bce16bc17d825706320c5c1af861b243a2b5c97c866d1fae0d9c0e18d83093a0f4a1b3c319062e3f5c169836713b20d74266cca3193610545c043d38886451c917908f07a50d860878361075e13341b7837105023ddc35a850115ae095c0e186a90b5614f4663827906b611042ce885f08e6155c73983150b6a4bec928922c899b0d840a4c28102910d86087885f06c20c6418b835f14ce4b021b0c10f10be07742f685ad0b52179c2f58361062e0d7c9068ad7075e17021e9c8ef13d222c44eb81f70676) (ReplayFast.packedGroup 6 0x7a255c3790bb511fe255847e894312cc25044598e0220ba0e5c4b508b1015602a81ca955b217c1148aad0dfe49d256fc35d228d29be6a28a6e94fb11049564a6b90be29aa479c2a115bd12460eb8490803f007c479488388de220a360c85f0d8128ee299931e93a714ac981424b9a0e092a48cc85f25a504f63fb8d6910060d643ac8267027a3a02417c67b20d113c62d78e5c88b307ec22c84f087bb02f40b983c117521d343e187ef07ba1b2c41748e78de61bb453e488983de07c40f98888900f2f7c92c8bcc8c0f201c4f589b9068625220cfc19f0c0e2d340cd8b7c919f40b446c486181ea03f42048cd090a300ac0188ae88fa72e2c51d8bda8f330eac5884783882a274a2d0c1ff1c7e168234fc281045d19d6023802b167a088c67c8e67124607dc3b086f31c2e439a336cadd15fa2d6a31dcdeb0c69176e10b8f788ab706e435f44fda512251a279c8f113960c1c51344ef95624572269cf53009b2ac402644258fa62cd2192cb83082a32d2179cc5d192a196c64c424f89a611bc8b1418989de494a039cc1100e501d677b89b680e7062403980ed00ea3c041d183b9176e2fe45a58c770a5a37ec3b1871319fa25748c0418980ea09ec9318e2081e331e489e8b4a81d703ac7fc893081d7046c815407384fe01ca062d23d05a101ce03a807301d603c40c4885f18860a0c85b884d1ec20bec06288df049e239c3278d2702a6246414381eb10c205b474488e9119619d419c84b11daa0c92127c27b018a23bc31f84df050642dc37988df00ea01cc07580f1049e0624114885f1886213417d848111ea3884288855b072a24644718b671b8e030c6b488cb0f4612c2062c07500e603ac078824f03120d54114885f18860a0c85b884d1ec20bec17989e90de609ec24088f51c42157428885190ab60e5448c89dd018a371c3bf87df084a2784229863f028a32146b883f10cda19cc33a91a313d6278c0618701030e04dc49b9283093a3ad2212cfed119d0bce03a807301d603c4127818906aa217c14190b7109a0bec18786fb05e605b40ef81871d1228644a384dd0cea0ce425887a70f461f7c3cc8325050e349c17a8a110c7619340a2880b1c4216ec4ff8eb9070e0d7421242f383f20c3c07580f11ec207ac09e8283216e1bec03a807301d603c412781890452217c621884d05f609ec24088f51c4214441ca89ff1b8e1e0c6b48df50f4605c41b589470676030c51341898312275c4e6830f11b9062642f8c43109a3d840c481eb20c2297a127c84d188601d417d900d00e6217c0119061049e13f451389d704f627a414190b70dda23bc0fc833b06d61e8c3cc87ab0ffe0bec42687cd1422137c07680f111ea16f477d863b05e60a1c5fa8d43128e286463184c9093a13cc94144fd80ea0bec4268c43201a01cc42f8023049e1f3414190b701da03c43798bcf13c227ac26f863f04f6418447a89cd0b7a19cc77d882710a2168c34f85db13b2196c631849d09f91a7e33986f31df6209c42885db0cb61a7a5e7c283216e1bcc03a82fb109a310c806807310be008c12787cd061e239c26f863f16cf23c46218283216e213407680f104f6418447a925f11ba16f477d87a310a212c44658c63093a4222127c85f1886213417d824f0a3e14546e1424f988603244268f01049e41bc32690f30abd093e12780ed04b1093e03a82fb109a310c80680730046032478080c304aa093c8798b670abe149431790b296cf3eec90644818522120259ccca523a10ba636d86d31b360ba257dc89d136626d4609898a95c317d45b34acf84f6043a52cc00900c6345251dc2bf1921285659c815d142928ce299802b1f052856392806e93a700a41628f028a1f2b847c582df1e3a143c7b649238a5a2e7c1d491cc90bb14b48e6874a907f3e2c6c88f6c900f201c1a48347134d201e4988345126d1e6e2c2858318351d768ea8db28e2f353412c4665816231122f8cdfd1b0907a647281e9124649fa0f4c9b7061e28ea09dc9cd1cca274a09cc85f233e4452079c0d11c15030e0618ad70186386c08780b110662d22061c0c301e614fc6b340f381e6030c29f885f1bd6070c9528bc9222a0e1412c8015002e30dc5de813903d2447c09d824d06b71ef4239413b9aa6070c35882590276127488a92a50aea37ac2398441177a08fc308885f087e245431b863b07fa0ad414f82cf04920bec50a8c2909da1fec422866513fe288c5058a1913ae1c5c42e41e981e6070c12c8c371bd625e48a2413b8c0617f4769826d208d04e629f877507d630ac82386031da503ce6f280c38d7e04ec6f48513007a030c12c8a750aea17c407981e703d218e476981071466201a079ca750d7e030c12c8c370eea15d42f8813b035e06d408b823f093a352c6f580f306b609fc709827903d60bec09e8979185228542768de30fee235c4428e6311d903ce53a86bf0186096461b85750be2352c09d8de90a2a00f40d781b51aee37ac3ae813901e6453487992ad228904e642f8f91050a33ec0f58e8b048e04e452f8f748ebb06bc0da885f045e03cc7c4828503d6091c91f413b877604ea222c3191a6104ee53a8d770186096409d8703040a09e404c81ba8277030c6a58d770276096488a8a7517921afc61b8775088a1d7488a8deb0c8a11cc83582d28ebb44542ba8deb0d1206443ae883f087a))))) (q (q (q (ReplayFast.packedGroup 6 0xe443db8aa30076138426e84df09b6028c1c2837f0a2e04345408a89150a100c079410d87221edc551803b070a14e4562837f159a138426f810d14fe11bc5418abc821b348401d837f0dbe101c2048d9d090e043410584e887232b042088aaf15922b3434a87b71546138426f803b0f662a9c1c2837f155614e41628ac508d22af48a683af153e2adc8778047072111a64888469156e0ecc54f47b38f6e2a8c5608411155e2b2456687b3157a1a545958539158a24442348ab721e62a7a234c65909be136c1d584690fd61fa440b883719fd1ece2088aaf15922b346848ac50f661f5c55d47b389be0fdc3e8914d00ca1ecc54f83af1e3a2ada208caaf15922b34208841708362aec55e8aa70faf2aac3eb914d153d1f5e6848ac5005641c41d183af156e3d142b787b905423eb23dbcaaf15921edc1eb8ac087030ebc1c047b7959a2abc56487b71576028c1ea8ab88f6f1edc55e840d07ee1f5c3b58aab0fea2ad23dbcf33229a2b140328a9f15560e8c1d78b9f0f6e2ada488c4df09b60e9432c90eb1e8918164888da2890b18146838da5085212143734aaf955e2efa0e4c53303912abe566825704aa036c5518aaf15562ad4043853301522b5c5534d9d880a10242648f94993b35cc6c18705050913365bf8c9d0999101e20384049b23049467240cb80ca032a6c3c65b1ece44e26b8c1fd214d35be3bc82849ad709ec4ca4d678462428242dc6ed10b5357e2b68d6b0dc1355e2378ee887a339e42af83d0935f26dc46c89a718ae26ba21fc127087d2be6749802b15f1194632886e695633d4418a474782364adc0f787468b132ac42c443d195620f42417cab1105d188e55886228c572ac43154189956206226a9cab124a52ce65588b3899372ac464d4665956219926a5cab11b71169e55885a68c8f2ac43234d459562471a5bccab116f1350e558924293072ac44c14d35956249ca04acab1012934c655892769a5b2ac496e4d2995624c4268acab11bb5341e55892e699f72ac498241939562064a676cab125f129065588a4099972ac49534ca59562355a623cab1188d318e5589200972b2ac45ca4911956224422c8cab10b21042e558810a98ab2ac49084c4f95624aaa2cacab10b2931265588e72988b2ac490b46d995621b625a1cab11685015e558805697832ac45e041279562049a61fcab11d41024655880908c0b2ac430245fd956217f2274cab109d12f5e5588bd6986f2ac46654c2f9562361a60dcab11d592fe65588dca90ab2ac442a4bf5956233ea373cab10dcd07ae55881ea979f09ac81c41c78756071a5dccab118a92ebe55881ad24ce06cc02b4209841608243854b9b956247441284b7d83ee391a5b6c1fd0b7602f4624918896d739fc3ea898e82c7058c8224b67a036213225ccc7519c612e432d8cde81b32ac47b480d91d4116b6141810f0b5a0df25a6d29113b52c4e878908095ff07bc7e24ae18a5a4bb256cc62d0c5e1492561cb6d08752afe15f80311f6d15e629c8551076215e2545c5390709244e2fa841501fa244a493c1f71bbe3b1a395c4af0e5517962f28baf177110962a48424912f1744142412391ca232c09188d891131d9c4128ae087030e0428a8f18903b3a9c61f47b18a660b1422a45579112225c2ab47898f6233b2370c6fb24d5034606883e88c4708bc1b78eaa85670eac7d3424386f203f4738400d86ae190456c400b8d2e14bc2fb831d0b0a0acc0058789103a20d461785a50c46090c2b1800d0dc1218614188ec90a3249c4fa41bb840a06ea386ccc519d20f545af462580e601da005c7770f0e17dc00545db86ea2afa2c4c2e7244100a64288b6900522bc22b6c5bd04cd12460588b488003151c2418e691022000477744838a8e0e942b643d18a4a357c2c486bc844f32c40928b5b044e37945c783d7223e337c66c8cfd002e00dc8878aff16362f7c1d18cd102be14c407e840f162634d48fc82af181231dc6b7800e844f2d6c1eb812519ce089c5c78cb119be37a483890c9075e2f7c6688cd90bea10341e88767104a219c64a43d18a5e37ea113c3d7024a089c1e88491169a2f7a1e8ccdf19a22c6c8648f3e844f0f5c09283d1044e32c466f8cd919a20ebc864837c844f0f4420c815f07ae049466f8cd109062f7c306822701f6003a248c06519620ebc66c43d18e3a3252051d0c9070a005400b80a2800714c40014097812e03441e543918ec21d9c38788250722142c483412589220f445ef8cc11e7600ec5618ce7024a3364721914d1a420e8c1d78625171e06e48058a290206176a312cb1b1962011c015853104220ddc7078c7708e21d843bb870f04a6308c04682430e1a0c6c07a80fb10c2313c20f829f1a7a0b84604412587a23cec6738bdf0a62390c1d18625171e2dac20c81251636057c22ac03108e23c245458768824b0f4479d8ce717be390c6908625171e00c459585110746110403983b319622d346688125083e33bc64a8ce71a5a1d843878d3d1b3a3022092c41910c210246d69063080a3e5462790830322454c22a81248c4b06e4561862502912d3629881c908e10f4666083d119bd0b0e16180fb0bee2e6a57ec0fd05863d6c6944a99881a18a2496d12f1d3120be0db8a992401176e5a18f9483931d9c412876900620b142fa81c915c112464968b5a83c7078c248401f8036) (q (ReplayFast.packedGroup 6 0x230411e910907fa012c4ca8a07114e304c504404b80524cb469287610e1e061c0f18325082a012c60641e399a232ac16f8b14830f2e3c57482df170504d600f81030372318c264813482730b54169810b05c60a7a09ac13908e5041664b8c51184a2e4467482c31985040e00f8b2b0a2e3484758803b19fa390c79482530136040c7a480b521fe3e540c3808f0f2a04146988bb9110645e495e91230dba3d340aa813505ce0b8c13b822d05a6233c51b89311f0e26e473f898a826b0b5477b8779136e2534179410589f2136453a8d7712c6083a081c03b003e026c59585170a2614446908eb119fa3ca41ce80db01d203bc08181df1802121c246818d04f609fc2f6823721622e54116831905ea310c6bb894d0535040e00f8d21168600ec04d82531656145c67e80ef01d202ac13f879514be18ac11682d3066e233a04dc135145243b40818b42803f00ec00f809b026a040c0828b431f29026e00f8de90a2a3ca41ce8e4315ae37942ad80ad0136365c084841f08de3b5c15081dd19c22c6466f8caf17ba407c27141dd9ba6288425f8a068137060c63585670db61b4436e8d172211007e721825704a61e5400f828301d203bc05880ab04f609fc42f803b073a2cac67e85110a261afc04d81dd08e6140436886d509260fb41e541dda48a24545eb82372179026e28a8bb91836315404d80d108de10a4227870b03c5007e129879510be390c794803b073a10b400f8f49016a3e540c38c5b0932023c6f9860919fa10245dc846f041e0dbc47990b30d0212e200fc39d085a094c3ca885f1e5200ec9658c81030602b4902912f1c2a06fc3048cfd040a23cc23984030046007c8fd82d503ba12e2216c39d012643fc2e49205037e08145958513079636646a8889687c3324c6678bdd19c617d441e439f87522e3a1cec3af1c360e7c1ce8cd3075e01921cfc3af084e33aa1cec3af1c8601941be851106fe004c1cf8427085a00541ce8b5507aa32ec1f083d7199e064c23c483d90ce20f43b58d7f08e22baa2afc55f20dd233e4678b7e91a7043c46983a3050601cc12a8ee921fa1c241de91210a7a3fa456b85191ede095c567874316920cd42ae88e393b21562469c8d31dd2043a469c5eb0e023bd2460cf95051e2faa405ceb9262d1e1634a8c928e0f23c42d188ec8903092414243f98cb2120a1e0c78507f106be087910e825f1abc37340c5854218d47ff8081172502ce05982d51bd2144c83883af15ae00f438380c5025d02ce79982d515ae3d341fe8de90a2a094c76c80b31ee904be16a81310506217c07880971aa2342c3dc40c5909a16b440582fb018a0ff47a68a7a818b09f440583fd05f61c1c0618c4301660964062812f22060ebc91d40c5818a3d8a059d2990166298467e82d4825f0bec3838c4304fa202c7a680c304b208fc8ce8cc9118204bc7598e15257104be62182cb051e0bec240880b1e9a06bc0da8de90a2234d43e68ffd0f6e23d40978d910e1a0f0432d8a189183230416a45a19d924a0c98086ef0b4120de670869719c520d6478830f13d5202e17d85391016030c2f485ef188a3d1c16a4817999a337420a8b8a90170a0462147f5828a3f523f5c6ab0d621b9a0bcc17903a9098611f82608fd315246c347d78da62b0c71847d1934e2b9c4d947b9821e096239fc65900620b142388f590ece142c412873e8f6f27dc4ee89ff11c6261c4fc4123935227d41a289da81d703ac09147b38dee35c21d3cadd074e2d42176c2ed0dcd1d6e3ad828113691d6e6f589b90eb646ac13c898a8eb737ac4dc85a30dda09fc44e88d903ee20a441c827913163a3404f8909136226b47f990d0867b24c44c589b509d6459444e827f0c890cde96b8337126e0cf44e6433786860cda3acc27f05920c623abcd9b04711c6e22092de8d9f30b464345c199fa005c7c245a78d521abc2d38d2c827b03f490f40f381e604f2006c0f30019074607981d08aff03cc6ba44e981e615fa270c0f31a05137e079915a89bb03cc3ab44db81e61d6a0eac0f303a911a6079871a882303cc3ac43f981e61b3a1fbc0f310150e46316862f18550e2e1dc9070837b14dc2fe8524821b0ebc72740f3821a3cec079410d81e614fc4af810c833b13240c18207037904361c58aa301e62a9c2088391221e2a8c560819d01e6138426e84df021a0fdc4b7896d08de44921fbcaa31582067407984dd09be1b7c4bf83d7224a2b247888c69021d04360ce80f30a7e138426f84db12e226041c98ab711a60e1401b8a9f155625dc086815f02421ee455e876b076e3a4c562439181e614fc5538cfd07ee005c01b8abd153e0fe455d80a3177a2ae41c891271e6d0e4607984d90d6a0e42208c0f30a7e2a9c27084db038633f41fb910f002e006401b8abd153e057c1fc8abb0c02028c5de8f852252170448d43f781e63c4454f853f154e3ccc88f8aab158a2adc2968f45008e1ee4707876b15663a4c66382aa87230f54564438b9bca03ca086c4e109be0e2a079cacd0f6e2a8c079803b16560dfc29c8aab158a0e440868aa68723138420c8abd229a0ebc54f8ab7176243ba086c7b7154603cc1c88acd155e2b24297810d1f822aea086c40d082a2af4553803b1c8645341d781b907462aac54f8ab7008e40d469c40f3955e2b2456680f315760fdc3e788350bea2aac4338ab481e7) (ReplayFast.packedGroup 6 0x110c0398da121e2188c67b91eb1f5e0a7a03acea907660ee41068075029a110c64840759d5201cc57780371d5201cc03a853f038a2ac403b407596fe3c0475483b9041a01d41168bc7187a00c46518c3501f60c5416b8e10841b35cc1174075877626da028cea907660ee403983a31e0200dc03b805100ea0a8467e8c5f05aa42cc106860518b225e203acf011d5201cc01b83b915de33f462f8074841b152c6508a711789078e4448470836f05848fc41b18a660aec32e8f0d1465061e15d865b1f7d058e2a1854509d1010e020804309b501f6312807c827741140b1911c825f1aa4097413584f209443dc412d822a42d435a8ad72185045635986ad0d6a04545df80db04aa42d40618e1b00e604b409a8eb115ae1d0c77b82d514ee0cdc14d41358416355c0398bc104ae0f8a096c6ad0d66045409685ab0b62217c5df8e1b026a42d412a86b5093a3ec42398cfb08e611041d7908b052e1f4209ac85f18e6234c88b844304f63ee4624412d8d5a1ad46d841158bd61acc3568d2c8223035c1348720821718f433786130dd60fdc72041058c6615f466c41038dee1bc454e40f9820e0b1c76b40f781da13ba05ad1690929026e36a8500812f293451e8901130e2942046cb191176337a00fc1112009002e01d8cfd1e520e74046809701f2094c87a801f0096002c0ec81e720022b5c6f4855b01362fd428985150542102c6a680f710be02b491f400b816a012c00f803b01f2094c42f8097011a33f4794839d16563ac400585130a2a1afc1508d4d020602447da80230816017c067810501ef1dc40ee80f6820b0a1475990c08207217c0ed820500be466c4608316816b025c046803b19fa2cac005851100aa02d40d9820523f502d60f58edb035a02d207cc0b1011902d659b82d2812f00ec67e8097229a002a04dc38b0015025e0c2808d1e5200ec1ce82d515ae37a41c590710372156c0d981310a26145400f83a30816353405980b104a6025c250809b06021a6c28087710daa35b204dcc7919662f846728b1d2426444a046c03b013602d404683b91a45026e076808d813600ec67e808c813700ec1ce80f901da026c0258771165633f428b80e901de350c07690b305a647ec0858cf5062d03e6150803b04a63ca41ce90ff1f2a095c7218b2b229a33f428a801f00961afc20580f90ee211bc35f82a101ee2b7c972897481f30f4c07bcce1199e338c04b91e107c1026e150804b003e3ca41ce80db0ef9002e025801f1e5200ec1ce8b2b1d62144c28a8d4d011a002c129809b01a3415459f81848137156c6d28097041a3acc2099296812f324c25c8b3f1861002e046801f1656144c6a685151d62012c7218f290d7e025c496860d045a128c129822d020a2e346498cdf19c630840058c4c812f007c59585131a9a390c025808d240a13fc1dd8b2d1492290c7758a49041a12b46f58a4e811b02040258eb1003e02341dd8b2d12aa0f84670408d96561454203840b08563e540888b428097007c7218f2900760e7424e8cfd16563ac469085270a26145c6a6808d09a2094c04d84d708de13e427b8407012e02d47ca8d31145a023c0688ad1077604e45ca89b7182a04146c8804b12b6295c5268a45117a23541ee404b8de6158c2eb804b148628d45248877148d012e014932d1a4a1d843b4804b01ee185420a8a791975025e04b894f077619f44db85cf22e60cdc179409781d200ec0648d77129e0b54169867d0272332c59b809100be1ed2046c1b90322007c59585131a9a149c6908eb1007633f47218f29073a00a41dd8253011a030c267892d01aa084469287610ed21d9c3b587770e1e1d04412809700963a6c07b841519a24c9465d8cab0f3618541bb85470ebd03de5c78b8916ea2e0c2a38cbe812f0eec014809717262dfc5c48b910bea219a04bc12d000a03d407e80f701f2033c60e8cd1264a323c58a8cd5012e078c4ca86570ca6056c19185be81ab0eec5f18b6917c22f0c8be8bd880972e4c58f8cb519aa011c025408d80763ca4721801f19fa3ac46908b2b0a26145c6a6852709fe023406184ce811b20bc631825303720eec237808d01aa3d3476c80ad14be086206ac9b71bd603540568a5f062a1de417e88b51fe631ea06aca4314ce40c4524408d98c606e401481b1036e064416a82d302720b8c8f8831b007e1b648f2808d19d22e445f08cd31d3617fa046c3bb01aa040c0468c8f17b23354089c697157d02361218feb174602345e9410387762e4c5b48b7f16ee2e2206ac3bb265a34943b087690ece1ddc3cf809700962e4c5bf8697069d025e60e8d8d1975012e1bc80fd082a0044662808d184d007e08180b1003e040c59585170a261444690803b19fa0e7409a804b016e094c3ca84cb0992127404f8441012e0a0413e8fe32602168409d910b1c52179c4f2409784a6025c3ca88f30996132406a80cf04f209c4201870b19da191206ac2530f2a23cc26481b9093a027c06a82d515f5035626484cb04a6079c04b926d0f2a23cc0dc849d013e035408a85d301a2044c1698afa822b0f9c3738665085211aa06ac3710e15025e0f384c907de1b6c854404b8076007c09a808f0206094c3ca81b1099206e459585170a26149c2888d211d6233f424e8e4307463ca41ce83cb012e028c1f280d5022a012c85f829880973ae41ed809f0542))) (q (q (ReplayFast.packedGroup 6 0x287c6f5894704fe22c40f8930d04f2267c05d80e30e621d3c5058bbf098239745d481731431014602889e9016601fc1144051816601fc02880d7021e27a41918a23144e168c6208345136e0a141718317109a31e206bc9e90116287c059807f064623bc0fc8207144e0144511887f00e6282c0f28345136e02c4978407f80a227a40598a230df6022c50f87011bd6251c03f833913ae035c87e8d57071623bc5058441142204740a2881c81af022c50f8deb128e27a403f833913ae19f41a189b70e0201440598a2310fe22c4986810f1cba28b450c80e10e9a1d443a787c317761e946308d7d231227fc4cf839101ae213c176884c81c3022c50f8deb128e01fc4f48051021e397450c817314160ce44eb8e75093a4c340fa407f93d2022c50f8deb128e07cc0598a230df60dac3d5875300fe22c46aa84c1141501fe0458a1f1bd6251c4778a0b236a047426081a5143101464f480b314461bec0458a1f00fe37ac4a381f300a20dac3d5875301c2282c24e84c7143208040d240e180fe386c88786be80a3022c50f807f1bd6251c38089e90672275c33e8051221e1aea028c07f0116287c6f58947093a131c5058a1902e6014498688ef01c2369c74a40519416022c50f807f1bd6251c4f4833913ae0d0c4db81f313e602cc51186fb04f60e2c477899f0dc2047422e85bd0f46014440e8d6903a6099203fc9f30166288c4f4808b143e21fc5138323040e23bc1268c41068a06044db85a304c6132450c8a0b08ba01fc45880b1129605f413d84d3133e31a46b089fe84c7022c50f8181040e3e02126c9e9016608a647781f9144e288c11485a302a108a651384bf141507962d184bf02a3393470240e1916248a407040b383ca251c0458a1f1bd627a413e899f050622c41148c41144e0d144db8d110e0a02ec0c08eaf040e21fc68b8a0b143216b40598fe5048628442028d4107e627fc5158fd08167022c50f8705050622c447782071a1a37ac513922922ce0bec0a880b284530a0c45881fd0116287c6f58a270de20dac3d587cb0e0a081c68b8e511a1a286424e87910b3a37644ff8f331a8107960f28a27098a0a0c0c8930d13d20d1c37888b121561eac3a98a0b035223ba100c11d11dd07964f481e513fe0a0c4588191261a022c50f827d133e35f439787c31bb213c450c41e5850622c40c8930d0b5e022c50f87051a8209f42b0899f1afa1ccc39887bb0e9e080486c84fb03ca23bc1c3844113e648a41d642018116287c24e84c7141628640b981f59d2a23ba0f2d0d9076a4392045c1f503ca022c10088b1050609fc1914201933e0794513808b097a251a0fac1e5011609e413e832283cb022c4a384eb049a08a44f481f5191609140f288651c8a0d0c4db8ebd109907d6114820103ea0a12114c1f511620804511808b128e09e48b2899e83eb09fc4f488ef0116251c0fa89b72032282a0fac8ef04fe27a41008a230116251c0fa84eb049a0e2c53787ab0ffe32dc4f987a31ad21e9c3ef827b133e16f40288263073e08a418b8df91d7a0bac32691590d85014613d899f0f4e1e4c3d5838b04fe27a41a988ef047e29dc6e28ebd02da0a1c4e482db028601421cfc0c904c62b2c11489ff17aa441c1ff89c9070e28442218e2c871709fc17d8c43109a0cc654782619d7a193432486c2849b022c4a38a0b096e275c1008a23049a22c46f388030f5a09844f483391bfd0986045894703ea282c25b89d70402288c12688b11bce1ff44168bbb0fee35a440184eb02e230a4477897904f2267c05d8aa50ada3bfc6c78b7d09be14a4212424d9416275c045894704fe23bc6b189e884030a0c37f808b128e13ac43f88ef050227a450589791ac640644eb89b722de19f4821862f039a213475e824d2439073637e8dbb10061eb4275888e8347054c6b3408b8186289c0458a23034609fc13c88b1234a267a0d1c0c3144e27a40d189b7068a391425a8a0a8347022c0d18285116227a40618a27141612d46bd886518820b8c42641a393d208040458a230186289c13d833081170a0c45881ff0186289c0d187f71ad20a044f481cd04fa46dc724899f18820d1405d89b7109a1f64146822904c2022a0e6c2fb050227a47068a0a83471bbc84841658ff61fe43a4874f02ca07340d143239446289c4f48947068e07cc19143318ae2267a191c4c50b463934713407f8df6036c03f80692196272419182fb1efe0cc43ec82e30452267c2de87f2866337ac6208b06864701a48b381d3124d059e19185650ef20cc4399874905f60c8c034909521ae380c0b389c902420c44319433196fa02ec13c899e864723b4477856511c10c0647688af00d227c217ac98512ea25f2173cd13068e3a4470442e383020a3443142d99bca0b3a161c46f11a50aee1cf8b82853714cc2988ce88533168c42d40ed81da2c4a14bc14305b215fa138c1471bcd097611f918e848715cc938423d849a0cc210cc5e9037908362cc825880a70ecc02941c58b8e170c2e292872075054631a8de5029b14fc0a84077889211dc63940758dd63f9c350405184ba0752027c2d30631007e60890f4803b014475483b9041a053403b80751d520ecc1dc8073006e071400d801d009e188c221843919ee007c6e68cfd05a5071601b807c829b3aa41dc8c9080ef01d48ed8ea907660ee401b885f1922) (ReplayFast.packedGroup 6 0x1cc42f812f0a7a0bec13f85ab1d6238bc0cf83af220243f42e7831722b20a9491382c7051e07b20cfc073025e3ac4717804d15ae16ac13f885f0a7a47ec2e78317244e456406482e50abd04be09785ab04fe217c35a931b0d521abc29d804d00e606941de819f0631069609785ab10be1aa43578bc115b2173a0cfc0c9189211ca097c2831ede14ec79b8635059a01cc2488f2b10be09540979257075e3ac491e829520a209fc717827b23e6165418b915904123452097c04d00e60fec026827f034901360cf812f050601cc0de83991af2154413f83170a9e313c98d8d49076e3ac46778e2f08860be46d6804c837b0a0c95182831a51067e2e7812f8732095c2d5812d0a6a0a0c80b81bd025a4c6c2ba827f073e04bc1d68ef7188626dc0cf838b076e31ca1d6c57501020e7e29a807304aa0a0c1cc812d019215d42d5885f037a04bc16a82d1020e47246a4900b1c5e1d0c77c8960837b217c369854f037a45b21ccc2831de90e5e0af902487172334232895885db041c76b4169860e05a214cc30715fd045630886b9022a1aea0eecbe116760f5c5ee416b83e2029c14c407f80fe030c03f849d02d607741c58397073212fc4598183040e3e046378a2513d6014456f88350dbe0bb21ccc397071601fc0ee816b093a283447289df114e07e4028928501ca31bc50485a316da21a42db85b918b227b40fc8f9f0f4e1f7c3a48873088211bc50187dd18ae38647e4852b0c2620321cbd15703b906fe0df877887170e2c50684a714350e2e25f84ad14090c361868050864f039447541bf840a060c7428039037d0bb65b68a0082d70774141807f093a1dc40b582ed097e282447289df250a42540fc87f100e627dc0588c6885db1dc4141885118b211bc56f416b80a212743b8828302d612fc6b58a0911ca277c94285bd0b461ca20b5c49d0ee20a0c5068a2511e227ac22f87dc80ff01fc972893d098a283203fd25102d61304503849d0e0237bc03f429f8716237203fc16b095e130450290db02d6130403f89df114e23944f680e500a101fe25784c1093a28148da88e510be19ec38090fb088211bc5018051028a0a7c4fb87710d0614044ef83c303ae076c37b900f026e02cc4d683f11b5a2b646428d9500fe1f944e88a090f5a12c214fc8a721b6277c9428b6d09e228220b5c93d24a2250c380849d00a205ac49c84fb119611bc49f8771130e24da0b5d251128624f4253894102d6232a12ed10f1c3611620b5c93d074646d4449922b02d613c44a2416b80a21bcc27380e5151a05ac49b8933223224c210ec9df11be278c4f0847f0d920b6a0fac33713b20b54167862d053d07962de8781105a361412e8830834b069403981e511a631a412c8d0b228a01cc19381a50e8638bc0f2912109ae3ba43688c6911a60964685849b0daa1b4c7de83bd0746217c1ae839908022b0c778803d06f618c429282ed11c507964bc832709b206940398e2f0e860bdc10e81e506c2276464f41a5815e02ac193807310be07d417b897906ba448477481a517661f5a0fac02303ea0c62193c07301621d0c71780e10c6a173c19342f7909a0c5c639429d850621844f38945204628920fac073077a008c42f831105f60e8c01d80b1015603a45958b6f01de094c91f8cfd0a2614540f58d4303ea0b4c172828f24aa063c1cb83cb03da1a0c471421d8b9e008a0f6c4090886205c8d6402380e60ef48808023043a07b4084827b227609fc05880ab04ae094c6ad8e3910be166c369853f1dd242cc222421d80e60ef48808023021203341cb821d015603bc7609238843b01cc0f6ce2f05e20bdc028821d241a14fc4ae410980e6006401d837b1c5e3be2011c07304f644ec1de85190a26147c29081090046004c01d83a11b6e166489f41098a320f12011c5210a3201cc1de910104f644ec13f828301b60e8c71c8a5f0da60bc4774844318e6310c94190b705420a3c011839702120f8c0f687b71f2e1f12084c0db04ae41f2082d1432381024632c82c117e101361da8cdd17b60b0464840398072002c42f81b9035a06cc082804d0126024414e843301ee0eb2026c039020a3c4c084800b1872217c0d681b3175e01341cf844d218a0f4c18889ee87a706cc0d68039020a3c4c42f92670db22cfc18b923f22b212246cb43b597b6324458b8cd719ba4c84666802b0d31041601c837f020a06cc0d680f70016217c1da839e820b04140058c39062a1c6c01c8b3f0372030c1ee4105801630e418a871b036606b407b8039187e47541e98b3f10be06e42728ec30c6a4ba45d6826f0f1215741de810487bb18d45d684a319ad0f4e6998283035a06cc5fc800b10be00e41d683b58c422eba1d6c37f073f3c9c1de43958da614021b5c65f00a10cce47b883b18e50c8e32d8be285db1a148fa42db888e1fd2131c1df0b11093610985da81671444059423d8d0a08f2081c6fb020508261418208845314fc3354201902e34ea0c4c189187d07d671e928e83cb38f419941d1895207420d2c013153505f625783dc82cf14dc6a540e196f239aa059c51b072901fe37f85af0d6d0146028807f144e23bc1408a2304fe09e4458899f03ee02cc08780d7a3563a34413809f1ad2394c12c40b393e602ec477807f144e01440458a1f0baa1bb40b3873880ff022c50f8deb128e282c10080510116)) (q (ReplayFast.packedGroup 6 0x217c140929303ce230a10ec53714b6221c31b8e9d0a4605a210cc85f0aea085a001cc4b183e333466d8c9100062f6a10bc537247a3e740b4857683c307840ed9041092d082e1db910e84130144333892b109224dc3f187a1043907ee85d898283eb39e442a41f387463cc20eac4bb1d9d0336066820b1936354c01a8c68839b07ec2318faa83970b1c62341bb97862c1c5fd8c950056011457041a98422085c5d5419796be10d459d417da2a203ac5c9408d99be02347c58cae82f30dbc1074173977e008c70d41698bde08620b2c00b077905664f6811f914e01a4472411b90ca250a079cb07192a0eac64840c98a6e2ab458440c5859218d2021cfa702be010c440400f968e003c6284075819201d44768a09136a04840b2861f0d1218d45c98aef115e07dc02886eb0c3a283c22f80f3018a328c0be8b0a81e703140b28a0900ea26d430f88ed02421a2406488af03ee0d2419f8345128a27544f382070eba06043bc870900a218d47578fe90dd6117c30e8b93141e00e448e89090b222d8c2379070818b05945048075136a187c4768121019222bc0fb8a1d12421bbc991407582ca23b450480c5128a046c07989c700a2185c22f8641023e0c1c50b807f0ce201d2079c11b02ca28240ac8a1d124212d407989e7216e373a079ce3d01e627520acc11b223205644ea807f216e059488c89e7019222bc47681f71412211c3d28839200601420acd119018a25140648168823703144a281650192046c4f3833b13aa05640b4c2e30509056606289450236014454989c702ca279c37880c9115e23b40fb8a090c2e117c3bd811f05ee05a450e8a1706021f040f9411b82ca032445788ed03ee2824028845f023627541aa817301e6271c0a183070c824044424827903ea0752079c17302ca0d544768a09018a2514028845f0c2e1bac06488af03ee461418891190da609e450e899d039612d405d87fb0fee03cc42284690d9a40440ac841c82e705944768a09018a2514028845f0c2e1bac06488af03ee073c0b6817b142e01fc08f89c7223228745da809f2646045c0dd411f82ca032445788ed03ee282428683070ef6045c8978a1c823723b450480c5128a014422f81650c2e1bac1b182a1019222bc0fb887d10f60c6c13c8e3d069626744e3879d06b202ec2868143060e19043bd84dd02d2045c08f9011143a018c89788490e2a05e450b40c582ca032445788ed03ee28240b983470682279c4ea80c504f238f450e899d138e072c05d87fd1006137c5dd8197023505ce0b28a09098623b406488af02e6031450e81cb0ff21d3c05381a882e723b450481650192279c0e689d505ce05cc50b8c8b050907360b288ed141208244f3417d88de0c020b2c16513ce23b45048a250186251408e80c9115e014485b86f708be073450e8255062e45244c38231177e0c045078dc91cba27f40be8a1684ab23b45048165216e014422f8c73046323b40648a0902ca279c51280c3128a42dc028845f039a287437b811d2292261c18081f388de283a0b2c8ed141228940618945023a032445781f7018a287449084b703e6075c1188051185220240b287fb0e920a644e38fcb13aa0d540b88279133a02ec68c8145141e193c89d91551a4e03cc2ae85b512c64ae2118ca25018602044768a09128a04740288b8702ca2dea0f9ca250e063564028816585f6289406189451412031450e84b7124223b408e80c9115e07dc40480a702c9046e06488af04f245044ce4115863231ca062c0c9115e09e44ce80bb06b21de417d8051018a26d488c89c711da050c504845f205e3dac5128a17177e3972062c2a100a203244578279133a02ec1ac877905f606444769131018a01fc0538a09177e117c72e8a1702fa05cc7b589fd0e8e051418086df141d03164da811b03220312064c0c904fe279a064ca0910c207cc50e8051019237ac5128115147e26d208ac115138e07cc50e8051019237ac51286170416218442f823113aa40740c0828d0da21b74343832f142e1f04507908d065908c60f98a1d00a203246f58a250c2e21841b190b703f219cc19d807f20b104560f98a1d00a203246f58a250c2e218422f8363216e07e440940c990c207cc50e805108be1bdc1b190b7128a0a7408e870100fe36241b489b513aa032433e86e704c2271c18b81151b3d07ce0f98363216d07ce11884b5096e127c0f94231a3222182104c17105cd07d605d899c83e728944a289a3142d06f60fc90331f3d06960f984a51f65067e6ea8b9f19c904be009801b046238e2096c5eb19724512087c023021d01361998050804704bc039827f10be008c6f2853b04aa095c13d87431c5e2d2467e8013002e013409686af0d5216ac53b87571df201fc0fa8c92809b2004011c12f00e60a0c13f80230a7a3b8c12a8ad71d622d2477b82d50e860cd44a688ce8047067c097812d22e2441c1ff804d263609fc1d7802308860bda0cfc5ab033e0f2c00a8f0a833f04bc096825700e61d0c6f9825514ee4c6c13f80c304ea2b5c15382d5066e3b2a097c073025e0134141853d033e3cac56b81a5077a16cc334800b0b161d0c13f8b490b9e0c5c15082d3051e4cd438582c309ee3ff40de81eda0fe0bd20dec0db0465069656b812f00e60a0c248819f0a7a09ec2ae85b3075e0e8c2ac825704fe1d0c75789d8833f) (ReplayFast.packedGroup 6 0xd481a87751aa63ef4730813509f209a418b844b0779062606186bf1aee00f40848189075e414c8604189821208bc12c885f077a440c59f903526110076087801d160e2f0c015818918ba3d1c64a8c9707462e7c3b1871302c606e47348de505e506e600e8b070056142c2b18bf31bca32620c4cc971e8e3254294801d160e0e8c08b82fb1786062464883af01f2322461983750a8e2e7c33a81b90ec217dc5948c168373151c00e8b070056325c2948b9f0cea1d842fb82b10e1e29e416f91ff191906265e183a3003a2c1c64b8f47192a00ac2208b9f0ec61c4c0b181891cd2379499841898ac601420b1c5291a0a25a2068d07101a2043c0b18de504ea1e1464c4163992e379413a40d1a0e203440c48ad717c2336c64b82a70d12217c0b180cd16b9058e56b81631bca33a20b1c52d1bf61d8c389802f158e0e8c348868d0cb239a40b18504831341c40688de5031106c6080828a83132b5c42f8689054e158415a8061077a03341528529074600f40dc83850146144c6008261036a015c0d8869717c633545af802b033e1d843b187870e26062459f895d0b4614120c4cbe317de314c7908e3b0512309c18d82d71a1618e41c9818883634cc45a78bc31932323c20685f503620a747824261807a136426b8081212e35cc88d82a113b24cc45e18c9904c2323a0dcc70d0d2e2d3c1ea8c8c819b00f46f481b90a26136426b81491dd203347e08dcd0da2356c95e42b595ae379412a80730c090a9e56b82a7056a379415683b119121a5c65a42ad855a325215acce5076232ca153cad7054e3d1c67242a795ae0a9c6f28255003a3c04156c69719cd0a9e1c380611e8e0ef2152cc910d2e337214ecb3f20a903466f29071053a034434b83b719ce0ebc65a83b915ae09545f185a312450346068829d075e0ee41db83a3160e3254644852906ea151c6f28c99178608440158e931f7e1d8430991931245034601e86892482034214ecad70d12325c14e82a105da3144156863519d10a761d78ad719660dd41dc8b1d076e339456383a31bca002c5f08ce90ede08441108ae31f7e248c34686910c26194c3b0879709d10a56160848e81232c7c58d8b150bea024213ad1ef106d06c65838bc318ba324464c8c8f0bea06c2133c52917c10986206862684af46fc13e82590036398212acb1d24de2c1a025cbe315e2012c5e1424380ee0eea11ec2e5062d08c629c8dc080972da4297802917b24cb457e8b610e3a0f845ed804b16750876797856a84330f04133410b8b4a042c2b4421791464b344ed42099bee3afc6f341f592ba01420f3c8f1068a23620c5c3af13d905f66738cd1082a2e3a0bcc3a915f105a6191805082cf0c94655414b98e62dec207841918f900d601a8dcd00f90426918870309b103c6040817c8167223444840778416022c08480b318e609846b980770a6e0dcc2bb81d9244a110a059c0f1021e09840848703041635cc0a5853700ee2c24045885f06e6405c2bb914303b2076c0b3854f186e3be4059896305fe0f3c12a9260821301dc2be8169109a05a40c5814b0a6e01dc584808b0a3a450c084817882d3082c130818b21fa3c040458c7308863c9c0b441dfa30615520d0cb5119660f54654418b90be3c04130814b00ee022c10585370b4e405c2bb9143050a059c2a885751d7237941e5813b1e4a05e4465803b0c9505e603b808b0a6e450c5848b6682d301dc10585371c5e48942bb414f888e117c464414b802a2a2a078c57d00ef01dc04585ef0bd217f416c8e9680ef14dc03b808b0506217c2f785e90bfa090c2f58f3b18061ee42cc80f100ee0a0442f85ef0bd217f41218855041617ac426864f025b0d748a2407790be17bc045820b0a6e3704096828109f6052c3e6807703e61b920a5c44d05ed04de46b8aa51109041603f90a2819335541b240938cc63e947cf408b9e760414105808b0126140c0ed80c902e60ec46a8922322890416105808b1ae6217c29b91c906320c5c164810503b2062a045c85f0a6e022c1418f010eb22c242bb855104fe0c5c082814f03b2079c0a5890e8117024c09b857310be05a428f821d05920864064817305f614dc2b08179050208f404581f50c61022e04f8611093a493c04586671b7a06820bcc20b02e6032410e82c9026e024c2b9885f02d208f413e82591e9e451209bc21d0592032442f821905f614dc3088561161247240bc8755062e122408281df0296085c2048647026e08220bcc5370aee48f41b88ca5043a0c4429b85770aa2153c2a09143202e472458482c9043205e406481730416191c4b1867d1f9a1014780827516422fa46788c0f17fe00ac298873d1f32096c04a40c98192082c11886351f3a0a52118c0c9041635cc0648537046218dc12b825484630324300862d0462082c6b940c984c214dc663817304160c6418b862d053a0a9467784890c9e2a5c06442a588863974202429d862e082c68d835c852b35cc12ac85f0a6e110c15a826115b218b412a426190be085a12bc281228509562a8854d12c629f2118c71b062904b629b857b0a9a43540b3923c812714dc6e0820b237a024c2be87051d8a230a049c57d237a08c45ce82c90a6e15ec2a88dc110be05cc10588c3062e34fc13e809304b22b4c8a24093862e34fc01d923f012604b2118c57d0a6e15ec2a8851b1b82)))) (q (q (q (ReplayFast.packedGroup 6 0x8e01682250ec61c4c3b3879f0ed21c9c3b0870f0a5a2a8429f802300a62d2c0b98cc716ba2d1c4b5806d1a6e04740ad815700fa2d5479b8b4f0d122afc0b18351063e0c7476884db15c202f45a282df0f162d4203ec787154206c425581770172136a029c53f0a5a257c707404995ba014c11287250565008e016802300922b747888b5702c22d2c0b9808b00f22d745ad8b4116a22ff41d28fbf0ec2114c387807c8093008c024815f16ad008e0118f0880a701dc5ad4049805a045c29f820b16b614b41128f1f0d161d845a5870f0f9e331c5a3804908f63ea45aa8f370c96131c239839d083e3c745a840498a7e082c5ad8f1f1696331c5a3817316ba00b411287610f9e14b478481570d1607bc3b5821100a62d4c1bb85830092005c5de8b551e2a17ec20f875f08ea151c05fc3af16a101261bb820b16b60844550810d16a2011c81b804902de136a029c0ef005a2d6c1df8023044a1d843878053017d03be07e80fb16aa18345a340bf96b6008c784807d15ba3c740af8b51073a2d5a03ecb5b006e3c445ab81b7169601e45a88547074a0e3c01f807c80f3304403c40538062107c07780bf1e122b747888b57036e11442298b4b01162d6c7ac8fbf0a82014c5a840238a622d740d78023221d03be07a80fd1f0a2d5205fc0311a4a1d8c389841f0a7e08443c3870f15421a2c78481ef028a057c0ae8b571696082c66390a516b611d45a38b5507460ebc0d8837916a205c416f8f8b017e1e32074c0a71d1d0266131809903d5038604f81e481b3475406c40db96962d445ad8b3b030e2d7a063c1c7161a0e9458d40b5874641c415d8ae881633cdc05a40af8a66078a055cb8d19be2f74667864b027902a6053895080e74bcc4d9406f81460194992404b827e050400840418a5617d41bc8211058a43bc3c181e30ec2167c8044009931221d2003c283000e15f4004800700de010470d8b5b19ca0f5466080a300ca3342020c04b000e01040548b9f0ed21c9c29680db1a1e09ec70d801d196601141ce8cdb056601ca054ce1b17c1010603780070012010459d83d517a6028c0328bd8808314a4039804b00120a0c03a859d00de09ec13f800701b6343c04189db13221b1450a8cf9161e030c0208d5f1271020e03083ab01060e740d080918146032a041d145014601946664073800e41c402580db16d2343c5c19101073a2dc45c583ab161d01be0258009000e41c406d817300de01fc5ac8bdd171a067c6878769195e1c9c8808c07008a0acc1ce8cd680df01fc66f406b861e0142025c0071d5200240038add00fe2c6402580651629012e70d80a3163a0f5458840099c86001e039800900962c6c003816522022bd42a48af1160e217c07780e90746002c58b806b183638c41cd85c1163e0b041b3406b80e60024003800b162e012c5788023015e33f458382550121012e7938006801309ec00380ab015e00240258b69000e002c6f2800310be01fc0668bdc8097001c05780ab0012012c005806b02be2f6a035c28300ea001c00580b1013e232c383807f04fe43f446f88eb0df62194438829e8097008c5f0400980460e8c06d8009009633e48269013053614c415c8ce5011631e2025c00b00e6008c1d180db007e011c022804b003a0e5c6024009801601cc01183a30506036c0048b0f19f200fc0258b7112ce30144928de501a215e45fb8c0d1812196451d404b8aba38740b2401d996615746054009853614c46f28b90800f01cc01183a301b609ec00e804b000e2e445748531161e33e45b880470aba2e0a003c04b00e60074014827b00460e8c14180db000e15e41d7855d001203843b4872700d601bc022815f18090026039827b000e15741d782830af2012c00e802900460e8c58e8add16362c5c57a873f01062c7c32f8b0307aa173c1648b1125420962003c04b00e60074014827b0046001c58e8add07aa0f5c5888b1901462c540048b1f19fa005405480731f7a31a406383c9236a3e72054ccfd003201cc03b83bd0a7e028c717802308e608343de400980e6008c58e8dd50ece2094298828300ea0b1420a85a30c51001e01183a301b6001c14d822319f222043b08009007e011c4b3815d0f0e319c65a823505c20b1416b8bcb1875001e01183a301b601dc07087690e4e01ac003804719622d44659852901523222083c0a3070a004c00a823b046a42b40c990be81c3088c0cf8b40809701cc00e802904f6008c5f08b3b15e22da4070872307aa0f5c5e98bdd01462f641bc80fd020e2f3402391351746086c9508d0b0096180c29f92b4820f2da4578839d06be2f6a070c07315e20e8c06d806b00de011c0af8bcd075e2f6a00ec0730046034412c801d047e379442f80d1007a09fc00180e11372181c5f78203020e4772070c00301a200f413f8e2f0e8603844ec90971c5e1d0c0708949050601d413d89a10b7a09fc4f586fb11e207e4168911b05f6286c1b687ab0f461ffc6b481a504ca288405b8fbc83731b8c836418986121eba094c73b068a04a2084c11d083900d62b28050800741c4068810f1e8e007400180c3007a42cc040400381860bec35f803504a6002c028818909a204243ca929d066e21bc16384571f82000a0c4d0fd029100d606186bf1aee29d401e8259031228b44a7870108b20e140e585970cee0e2428886391b4a) (ReplayFast.packedGroup 6 0xafc0cd85490ad2116c2338004810b1f4c94f834f0d120a9429f8c03254101ee063904a808b007c1d1801d0046010c2d6856100a617541ce910f016a022c599819b022500ae00f85d5003a008c1ea8043162200ac491839d195100ae3cc8cbc803f15840218af1003e01ec403401f803e00ac5b4804315e200fc5e1801f004600ac5b4819b0b5a010c578802704fa2aa400e80530baa036c4088819102a1c9c3968821017e1a248f186930d2e1a3c5f1853f01122e841098549008a3e343b68d9301be03740628f370c622eac5ec85f306f202144028581052d022629f80270aba2f340238f6d05662f6c0628f37020e06a426a808917a502fe5e1801f004600ac5b4819b0b5a010c578802704fa007402985d50b4a077491b858501462e8c06a87e7254100ae5e185ad003e09f4011801d0baa48dc6f29071007a2f8c05f83a3176e00ac40a882121ba16145d18b3f2541036e7c59137179a15745d0401fa1f2007a03dc3ab01b500ae2d680530baa3e2c89b8bcd25762e8200fc01f15e20a040158bdb06d608bc5db402b803e2bc4140822f176e0ee4372401f803e002c5ed401f803e2da4030802902be16b402985d502022e8495d883f1799007e00e856104a62e8c2c282810b5a09f404f805305061754568800b01a227ac5ed88b3134216946be836b103e1f24363401d8b5a2f842d6810b0056042c2d6801f18f200742b0828307723c4403d907124263bdc5f28c0a821716b400f8c79003a14b414185d5074641c45c8803102162c74788807b19d21fa4605410b8b5a00742b080610219007e00e85610b5a007c085810d873a3e6a085c5ad003a007c015cb1d005614b42d685d515da1d8c38991370216302a00ec52d0b5a175466d810d004609f4021802f163a0eac5768923003a1d8a086c0510b5a336c32c8f3b19d1042e2d68be10baa4aec4918cb282030eac0af8d92817f37940b4406d808616b42ea8c7916f60344077403f8086175408b803f02ba04ec5db839d1246319a01fc023004e16b4029827d0baa364c05f881910361c9c3b58f8f00da00fc5768ba11bc22f3205fc5ad00a617542828f8b017e2edc5e6865f01b70e745ed40bf80a6008c59e8881014e296415c82bf18b9006e01185d51baa1d8c389853107ae1da4393804301de034401780db017e006c812806d014e296200dc5d50ad615047c59137008609f42d683fd02be03e4656928d0342023411c8237038a028c00d82e124ba064c23940f98aba0e7460240f58baa010c077802301a2036c05f8b1b044e37543b487270a6200bc1ba80471eda33e4017812507ae298c66f80fd01463342077c0231baa1d8c389876510421d843878531005e058c2d28b1b044e04942848585008e0e348ff8c2281b7008c6ea87630e2614c4021827d0baa2ba45c78923226e2e0c2ae8b70817f0afc12180231baa1d8c389853104fa175405f855d192a44dc5fd40bf80861754045cc89192a248c583401d8f920072021cf010d3e010a03ec5411c42340203cccfd19cd014e29682668093042c4024043a29a01447a0895c808313f4465402380462d5c0208b2f005a2d7c59d853308e21d8c389804302c2057c5a58add1e0201e45ad83f916a1010e59d802316ae0104597802d16be1064021865916b63c043888add074e1ec2021c17316ba0104597802d16be2cec23887690e8216a40118b57083204ac07d8b47000a06443b388250fda07245aa85070d121a545ac8dad083e11b427584d8805b01dc887810f07462d7459d8b5b0a5a0104597802d00462d5c5508b4f057e08843b487271e822b74024815f204a29640cc8195008501066f28b5f169e01045a582b700462d5c32e80d120e20e8c01e8b3b17e2142c5388a8b16b501060689071021e2d742978b4f00462d5c59d82c104421d9c4128a9916aa15bc1638b470bee274c7a38b5a804701046f28b2f008214fc1058f1116b62b7459d852d073a2d4433680471c1e2d2c6638b47055e03ec011404196762d7c03e8b55008234241db8b2f08e21d843e7891280832d6c06d804105420bb42d4404196b6036c5af80530082022c5978547017e41c206dcb5f00a601f45aa85f506f214cc5a3819702020104597907101a2043c5a783b9075e2d741108bf115ba2d443b086570056011c81b817912461c3c7088e3b043e07dc2eb8f1d02ee0c8405c82a880fb2d7c29983f100fa2d6c02980db00822cbc8388381021e0ee45a88b5d04422b742a387610ed21d8c015903701161c3c39387130a1e496c5a340db854215bc2d4408b96be2d6c0298041165e03e46328a7080fb2d7c68483b707062cbc2d4801308e23c5c3b0876716a21c3c412808b1b5a107c1188b4500fa34f2045c3b70706004c78b8b510f0e34245978533168e05cc2fb8e4b16ba241c16b8b5901462d4c2c1824d0aa62d1203ecb5f00a63ccc5ad4053874641c459784710ec21f3c4898b5508ea109c2b0914d0cd901065af873f16ae010420a8b5500a605cc5ae404196be1cfc5ab802d044a1d8c38987610e1e14b42b0807d16a2036c7df8f8b02e62d7400f8add008214b422a90371e3a0b7c0ad8c85017a38d43f0407d96be1cfc0c58b5680a700b411287610a5a084420d8b5901462d4c1bb858300fa2d443c58b450a92014c8dc407d844a1d8429682110a8e3efc029c6151009)) (q (ReplayFast.packedGroup 6 0x33f4026405d8152024202ac3111a4e0a3c8aa81530c9e0814099805503d605fc0c1805d257202da0cdc9f512721f544ed41598dd618fc16d8159084643443ed85d72591012e26f8469166a012c3b940bd817a1caa0ccc0bd1ac9065e36689bc83270c24432418b8df2029c0a0402f810200ba0c3cd8b011503a60f880e882f30c3c0de417781a6068a0b7c005015d05a626481be82cb16b477141638752143a09cc1d9027105863548d5c80030e9400040cb8746032a0aec17324f9056e0b9923082b31bac0e841578d9e443209ac13511d5053e3bc8c428293353c64341419a3a073c767413f827207aa09ec3a31d5104ee1ac80bb0821041684e8104805f242c4b28b7e800f001c01740d9800e036209bc007042d04d600381368257001c899411f800e047a092c0070269044e0038d6e821b001c240410b90be466a083c0070f71041642f83d08203217c1c840fd800e2f3a07dc00702b103e6003855681ef217c93340f5800e0522079c85f25d103be003888e81db001c30d40df800e161a06ec85f25e9036e00392d481ab217c572402d800e00b2066c0071d91031e42f923e818b001c44a40c190be433a05fc0071e9102de42f860e816b001c7ef40b3800e3e52058c85f14bd02be00382848157001c107409b800e222a04cc0071171024600388b6811b001c454408b800e226a044c00711390216003889e8107001c449407d800e228a03dc007114101e600388a480e7001c44c406f800e229a036c007118d019600388be80a7001c4624049800e22b2022c0071109010e00388b2807f001c455403b858a02ba016c3c7029e02cc44540198a7e33f4005803b002a00b400c84d909ae13dc7ce8c03188a446c12c826d04a100660168cfd002a00ec005820b0a7e379400c820709ee3774622803f1c3e37b201fc53f003200b427b8c4519fa00547ce800b1bca06741e6863100760e745e483e90b2a09b412c401999fa0064005839d1bca4454021402d801637940e1803f0c6a0a8429f8c031e6e33f4012803b0016082c787839d1bca00b40ee80ab001e08cc58c8b8d199e028407d80631521010e29f8f371f3a0d6a01fccfd003200541ce853f06c207b40588f371f3a48f41e581e10cfe0fb40eb809a807716b47bb40338b4606e2018c1651c8500be13482e9050a0c441b7837104e62c1404c402b86160142014c0b703a63e4a010ce9d0c6a3654128401f84a2008481a8a64803b29a416a401b8286190c1fb85f905b9001603f80050b5a0074140827d00ee17bc1dd8f3300360bec7938259003e44546c1807305a6014411e8711185e10f44b98dbf2289007e0028077003a0eec141802320ae16b412c80051e66006c29c8f0100ee0074140801f05a608f43888c2f0656095c4ec92650ab1007e14080050aea07cc03f85ad050601dc904910500a2276c49c88a5249a273a00dc01b000a3c0400e813b07760b5446c401d9e8e001200dc077000b001464a801b0b5a09646728c230b0a2f7c29885d5007600fc03c401b8b5a00146728bdf04a6006c1d180f4803716b413e800519ca2f7c2988253004600bc111801b19823d3c18d87670f3e32548388b8f057e066c1a7910f0559006e2d68005077e3642002c27d003e00742b085d50052010c002907101a20e8c0774005803e00a401185ad0ac2014c6fd87630e26010c00e85d5000a2ba44918b83073a2e2c1d590e3003601b2002c029004600741eb85d50b5a014c00f8dfb07aa1d8c38987610eee00bc021803112d20014518824106aa19cc0158b111632028c58a837901fa44d40608065074644dc2b585050a8615143758218805700740148023003e16b40298dfb0ec21ddc0028a3106aa090401887630e261d9441082110baa248c01583ab00660bec022839d01f245148c5854904be028c0248379199901161d18029004600741eb801f0b5a15840298dfb0ec61c4c02185d5034202440464033874600a4011801d07ae007c2d6856100a637ec3b1871300861754019839d221e06840468c67241e01ba019d145231604ec051910f040100ae00f80290ac200ac00e4005803e00a42b08005008600742ea8af7124630641ce8c1f075600aa018c029004600741eb801f0b5a158402980051bf61d8c38980430baa14242c2856b15ee30841d18923010500a601885ad000a007c00e80530baa00a401980ed008a2dd42c28b7f007e33f45c94045836606b407b4029806243e42b080290b5a2b440224029803e16b402985d500522ba411189230ec62e0c38992bb226e2dc2022c00b10be379402880cd00fe2d92018c5ad00a6007c01882230ec61c4c2ea90f9226e21740228bfb0aba3222022c5ad0ac2014c00f803104461d8c38985d5003a011487c8163226e002c568869700f6059495d8f3b181901ee14082830dca041464e8ff0808b16b4029801f0062088c3b1871305061754879807d043900fe86e82c11ef6208a002c253003e00742d6856100a6175401180431bf61d8c38983d5000a03bc2b580d10a8200fc0228b8500562c42022cd0b0b8a4aec02a83ec807f007400f80230b5a15840298dfb0baa1d8c389804301de034489b8b7115ea00ae00d803e800b007c01185ad0ac2014c00e8dfb0ec61c4c3b3879f0ed21d0402185d5074641c4015919d06360114079807b257602141d58ae915ea) (ReplayFast.packedGroup 6 0x51470c8e0118ae05e46429175008e019c2b1838d0b9a347a00fc015002e00744db86df000e24145298987149d00764d58015000e00744828015000e05fc0448a2f136d0076044807516da02244db801503fa3dfc7fa8199101e027c48488fe802f26dc00a8007137201d437d8089002e42ac3d387a9108a20b44d48565122e1b344d68ff308b6198200bc9a90112039400a800703cd00564d689b3002a269c00b8c4310c9005613c80151315005e25989b2802b26cc259825b02de00544988075136e26cc22b8fc30ffa20b43fb8d69100616f41ac8205011207fc05d8c1323522a946c28853013e021c013821510da2364025814702da26948d5871f038226e426589b0802b26dc4d98457002a269c9258c43002b26cc0c882790351004e05381d4801f240c65387dd0a9208aa004c17304b1001e00387011bd605cc00a90fb1a1a02040ec80091d3a3cec29f822900b618dc06e8603228a00b415592470025002600a80071ae600240f48115002a002403a87011a1a076c0ec80071bd6020487d849d224e35cc0b98d7714ea28b401786fb002e10ec00f88d1001e029c43883431469005e03a860d014608b43ba89b711fa02645178a42801f07a407c801f121a0324468400982e629d400a8701000e37ac04090fb224e35cc00781730012101c30680a3024e351400b80b30a720dfc8a283bd08621b9c33e822d136e269c22f9331119a0ce447c4009800e00546f580811ae6002468d82fd0626052a004c015000e37ac0408009003a491c30584cc803b00540038deb0102205a00ac025000e37ac04081730016008c72e80150c1a08a4203822d08de017200ac00b0046001c6f58081001e2b54799839d004a00740b98689002a14fc996817d02ce00c401091d915d100861ba804700422e7c09e876107ea0284809403186ea4c946698b1519aa185409e40158016008c0038deb0102003c56a8f33073a009400e81730d120e1400a932d02fa059c07f86a706ea011c01083d5173e04f43b087690ec6404c38787270e2602841fa816280432e44674878319a500561c2801502e63974005839d000e1c0474e8e7b079a17f4301825904da06f48338020804b003c1d1837d06fe3cc41ce8515002e032c12e840a803f0264036807300ca026c5928052803b05cc00580071bd6008c0408013018a02640398b910c960f541dd805b1709004e01180a71279003e75483b91ae6001c6f580811e023d0418c8060800f05cc08281c90e0237ac0078a2d1aee1ae453a8677000e002c05f80b3165604ac07a8f271ae6102c288808f21d20b5409c822f08760e840184007801e004c6f587010d7219dc33c8a2d04b20074003801f2232476c0b7825b004a3cc46c881bb00ea00d47e94025820a003c00982591bd628b438086b90cf219dc0e48639003a007c88c816f048e476c0038d77004a005c01e837b031e04e448c80d51b5e04b2012c0f3212e0ca4147813f247213e40bb812c803f007c13c831680271c0435c867903920e2438b400f820a1aac0e480370c5e1c046f5837d165633f46f282590026005c00781d91a1a220c0aa911902c20bbc17582ce801f18b40e4810519fa005c2058deb00ee009400a862f165609641be803705421a2407e83631ae61de406a87e7246a3644007818f044a0c6c3b081b10ecd03f631681c9020a33f400b8deb00ee00543178b2b04b21c041be86ab006e072c0c780d5222e2f040868f7081ab13e41d781eb01aa03f20e5c62f16560964122816e83631e1c3cf834d0362323a0b0c6e704da05ba082c1c90e0243ec28081d91cea1afc35e862d0c5e082c0e58cfd16560ebc00a8259020a09a40b041cb88ea443c1bf839d1b6a2fb400b843e839305cc72e41c7821e3382030c3b900c21794028406180c20ee42f18061057a0b544db406180c200020e2c7031c261de40ae41c39d7205ba0dfc05f0203034c0b740e18492172a055c0e11af9027601a807480b73cec01b81010916016c6ca86031cf5016e35a81c3006e030c080809d04b23a741e5848b101609440df82790fd6016c1c9844480b702ac02d41019e7618b431780370d561ac435a82591a1636a40808bc107da3ae440581db25420b246ac8004806f3cec01b41c39e76131c01bc6b5150d00160028036800f001400341bf800a077a03ac00500e906f600281fa836f00143624103800a040a089c0050225025e0028096835f0014383410d800a04320d4c005067906960028c28834700145a641a1800a1a6a076c00501d9067e0028be6833b00145364185800a24a20c1c005120105fe0028a5c827b08442a38529173e248c7b287608237001485b40e79286219449b40b7889a014409b8e65064e0122057d0d721ed02a671b84d6812301fc02680db014e046a026c07d10ca012201dc2cb0b1d00de64580ae80032c0c026914d18e63c0463b8bb70a5200dc01d907107460ecc633854701220004538841f084206147418c70812337944ae403b98da31cc01d8bb716f63c0463b809118f604f439f4091976e2dec7808c770a5202443a5403b87aa008c7808f3b12b900de780914d006e00ec67e8c7a81231d8c3898f0118ee120c0738c66807731dc2948bb718e6196401d8c750d2a105c14a8c5c807718440518c71081a00ec5bd80d100062a52026cb03229a2c0c41980371e02))) (q (q (ReplayFast.packedGroup 6 0x16c01e84cf000a01040308302808300e400182fb005a045c00c849d007a13640da842f02de03040f5813300e500f606180cd00824a0c0c5811a8007013c01c802d009a33cc01d849d0882045c01e8cfd01a2000c02b403b807200b400c803b038a1364099926300a9013603a849d0882045c0b7805b009a2b9c5b689fb07d633cc0cf839308f9013e0278019059a014c188837102b6030c24e8441022e034402b404f80320b1c01c810f000e13e427b800b08de05bc12c92a1062208fc59c804f261602a407b897b01a2280402f91971435014e00c82c70072043c029918c809f05cc005825908de013c8238e610a32147c3284061860a36ac7e34057939623c47fb8a20809f002c237816f04b2446404a403988f20034003807511ce27d400c8441022e11d402789ed00a2185c01c82cb1a4e015a027c00d000e01d447389f509f200642208117009e446402bc9ed00a201e447089bf0c2e45aa027c019058e0b340b9816f230e09bc02980571a8500e63bc800d0dca31ea00cc39d003100d600680788033020400c8d2f003200e4838810f02de09641028035007a0bb406c93071496202a01ac019007205bc102890920e2043c00c825907120c5401e82ed01b24bfc5b9402d8016044a00cc01505da0a8a006c019000e0e8c798802d009e01d401a8051001a016c0308045019a010c23381f91256185c07d4061803200b402783a31e6201d401a8051001a018402d800701ca23c463b802b00820d1c64a406180b6014403a803507460bec03080af18fd018600380450086119c0fc892b0c2e047a006c0750de6001c13c8779192a446417d8061008a010c042808b08ce19042de800d0d1e1762030c0750de601a447888d711b60d6485c85bd0c8220ac270884523ad013e1d18f311d52027458d402d87463aa400c80071e620054016809d009e2c1c1608af2809f18d4593402d805a005400c800700ea00d4028804f00b6019402288f103fa1864030406588ce01a476e8042809f014403a802d002a00640038279009e119c034808b008618645c0404f80a201d400388f111ae186486b8b80805b006417d814e80330e8c798809d1d5200b4027801900a202741d1807504f2037c226813500d2012448f808a809f0e8c00c8051013a019494180b70746013a032c05b08c201c471284f505f6310c4268041068e0ce4980833111b901860cb809280bf09e44d04019803202741d18279009e01d4226813500d2012404585bd0399013e7988ea9005b1134591401980a20e8c02d819d005603bc00c8e25030a11342f0401987463cc404e802b1d5202dc2338b228017043c0058259075e09e41db826b04d2006402f803d06f600b40278319062e0a44535405f875e09a400c824504d6091c13c83b708de0ee4003825b00be00b40688ade80bf001c18c8317018e017c91c828f17d627640dd4019800e006202bc31900a629848fd402b80ca41c402d802b002a213403281310266015c0d680ad0366042c058810103d5015e02b805b005600540328133021e213417d8061174e2e940b791cb05e203848d792810a7207d2030c05b00560054032884d02de04cc098807680af016c015801500ca04cc098884d00c20bec239805700da05bc03bc0cf148201ce0588247020d01b6099816f040e1b041ca812e80af016c015801500c211cc10383b900ca04cc098884d035a02b4530810b00ae02c40df406585f6016c015801501860534016406185f6046c42680cd00c2110423783b92506321c3fe8bbb109a0bec693828f0f9a033408d817300b602ac029810b02ee23d2030cd27051e1f340b98cef22760e6c08591ca80bb185c0ac405b80ea016c02e89e5000e27ac03f806100ca278c2d184c9038d019646f805100ca117c4ef406593be01744f288df000e27ac02d805100ea185c0ac880f13c21b7c4ee406180ba279400389eb00ea0144379807d126e07c406d85a302d62dac4e682451916278c33881a7017a181c4ee83eb02220a34125405d80fe018403a807d1bce1fec3ef805b00a201941df820913ba237c02e81c280cb27ac03689e300ea01f46f387fd105a1fdc3e18c61235601944ee406d93d601d403e8de70ffa20b40ff80510b4646ac4c78c8b139a19cc924906c80cb0fac4c7406180c2030c49b406180ea01f46f387fd1776018407489dc80c301d403e8de70ff245944c7819101b61efc1f583bf07b101761c383931601016e0d18f31026e3aa458d40598be2321a029d1cb02dd011e0f881ef008900de375806f205e1a8c0428e3d00f5003e0af800e8063016c26c402f861a0052016cef705aa0052013c2070302218c76682e3048a0a4c36e80271db609dc02c8f570216059412c402781a6042c52a40258616351a00fc63502e61cd4268805b031a08a48bc4017869235542d188591c0d005600f8015002e1d6c4d3401f802a0076003863501e1005e03a801f011226dc00e8a2f002d00760138015000e26e200bc01f1efe26dc03a86fb0112007400b83a3002a0084012402780ea1f54044401f802a001c482801f030500964ab86df12a5007e00e80890faa233200ec01706c6005400e86df136e007c0128ff5135d009600a8017003a3dfc00f8007020626dc36f83db03220e8c0448363012e00845238ff3135d00860fe836d0f4e21143ef874908a6) (ReplayFast.packedGroup 6 0x3612001c0070002005c03a8173000601bc0078a0c8007005c00380152232002400180010016014422f800500221de417d807500a21bcc041808502d2190401f8fdb10864342008c17300ea003e0fb800d84f2003a002d11900ea014437980048017446403a80510de6002c30b845f000b010c4e5894903ee05a447d8a1b0f8e20ac6308eff14020444002400ba23201d402886f3127a28344e0816906ae1904502867109d216f42dd8005022227da001c009002a001c009800d0002005c0238019000628346b980510016004400240038c224464028861708be04744e582990e8a1e3c65382871ae6000c1694019832244643bc817305f6127403a80510de6006c00c845f0d46367c08e801d137611bc127930b1731006602880370ef2446417d8075138235cc32081430de6110400588fb2092320c002885710961a940ca813a8013001c00a911900ea01440008017001200642d1801a803b01d43798d9f023a385c4e1401b80ea1bcc4e58d9f1419006600480070ef2005488c82a105f601d402886f30002005c00c845f003a010c4e5894903ee0d5c0a1864102d223ec8248c8314361ccc3bf81191082212c02f878f027616f405d8d85194e006c0bd871901c500762d180748033008403a4009802a001c000801700ea008488c807500a21bcc30b845f0086272c0fb88fb0e661dfc02f80bb1b0a038c11f809f001100560038001003a18ec8a8801f002a2e4c00c8d72802b0054000801700ea0484010c5a31419007e00e800122a218ec0b98ce880271dc4003401180ea39fc2d18036801b001c000801700ea00d40fb800d13ea09e40b9800f81ae0012003c16f001e0004021801700b60144187800703f201d484c87a510720044076807f1dda34ac03d80270029004602d80430106408c037400f82de0044009800f093a014400b805b00ea29cc3d4882d0f4a20e43d38845061e001c37d80010b463bb409485df002a1b340138fdb13a1004e009800718b20042009c075000e005c02d8051002629cc3d4882d001600148d5800e802700440288075002e016c072800113ea001c53987a9105a07e437d81b71dfe01fc00281510dae009c091401180ea005c028805b01ca00040cd80170002016c0038051002201d453987ab0e6e1e9c3ef830f0df6004c03f8a2f014e35545008d7d1ae21b7c0028a130ba2114c31f80288027005c000805b000e0144016801180ea039418781f90df6252449c807f145e168c49d8d2b02a21b7c0108a12801f014400b805b00ea29cc3d587cb01ca001c0008a0d13ea2b7c22f846f0dbe0bdc50083df1f9d001e00b805b03f2001c035807500fe360440187ad2132016a003c007002a005c02d81f9000201d40d08a21009201fc3ea816f02a2250c94d818105c609141978303138a0a1c434918902861b347364007802e016c0fc800100ea0a8403f80070342288421b8150800f064c02d4001802e001c0008015001e030c02d830900ea1bec03f80e7035606240538048801f001c4bc800f002e00040178051000e06940618703016a03ac0ae80310c220c5470b801102a63a74017803102e6096413c836f003e2e6a008c00101d602040038473127e02340538b30801f001c061870300450006061800100a2001c0d28017016a01d400784651e7a1bd43fb87f90ffa200c3f7874f177609e40028b9700fe004404180851c7a01ec0b880131d2a01ba009c07f00a2119400381a50e0602d40b983d51c4600fc51c806f0c220422008c07f00ea16f41ac8d6900b202ec8a08aa510a6085404380130292029459a886b00c61dcc138804b002205d449a400f8002001c3818943001e008e79d815c801f001c02480a700450006061805b000e005c03a8051061e01fc01980010076012443c894314e6018c03380a70f66493c3d387ab039e02ec05c83310f261d4c5d4800f138900ee038805a8067005c061831700fe016c028830f000e05bc0388091249e19f4146884e805709e400240178066005a012c2790ae2001200bc03d00a2016c01d88eb008a01d44bc88e5004a351c00b801505f600ac42688f111960cc419c88dc807b016c01d88eb12f213d201dc03b006709e4019403b800e016c01e925f03ce23c403a80450faa00ea01ec04503fa23c403a81af00fe054201dc8cb004e05ba019c03302e6001402280bb00ea23ac4bc815700b200e604f823f04b100ce0228007000a01d40d788f100a216f49878e7f0dda20a4465883902d223a486f88e4806331cc00c8b7a802f0d4c0ff86ef08ae185c7ec84b51cca13d40dc90c70fee195434785d707ed00160b780051336005c49788d7000e268403a8051001a05a44c88999132a117c30b805d101e265c36f8992802f00144cd80071342005c2618994802f00144cd803100b601440458007134201d400b80152232235c4c6902f132900c6002899b000e2684045802d8faa01d2002c99511ae022c03a86f9000a24bc25b811d030e0502002c995000a030c4d04005811607fc03a84b500a2185c019400381ea00e400c800305f600b4002803b018607141b9870309a240d4165803103ae446c8bc8125090a164c083403b800a00e400182fb005a127422084d917a211cc374803b09e601d42c684ed0ff220e42d18adb0bba0144365865b0d39001601c800305f600b424e8441022e)) (q (ReplayFast.packedGroup 1 0x400b8003016a001c0128074800b001c0018001002e012405a8173001a01d2000c001000e000c0b98a2100fe01d4021802b1bce1fdc6b48c130072) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26530 : (runProg 6 (evenMask 217) (s26530,get4 s26530 0) p26530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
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
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h76 h82 h84 h86 h88 h94 h98 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R (R Z5291 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2121,Z7369,Z2121,Z2121⟩,(R u113 Z2946 113)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4561 u106 106),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5819 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2319,Z7679,Z2319,Z2319⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z426 1),(R Z4976 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,(R Z6818 u94 94),Z1398,Z1398⟩,(R Z2504 u104 104),(R u127 Z3293 127)⟩,⟨⟨(R u79 Z647 79),Z5179,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z7123 u94 94),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u49 Z2701 49),Z3540⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5309 u20 20) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2191,(R (R Z7470 u40 40) u104 104),Z2191,Z2191⟩,Z2986⟩,⟨⟨(R u38 Z251 38),(R (R Z4772 u20 20) u84 84),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1288,(R (R Z6073 u40 40) u104 104),Z1288,Z1288⟩,⟨(R u38 Z2350 38),(R Z7724 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3200⟩,⟨⟨Z475,(R (R Z5039 u76 76) u106 106),Z475,Z475⟩,⟨Z1454,Z6874,Z1454,Z1454⟩,(R u113 Z2536 113),Z3341⟩,⟨⟨Z691,(R (R Z5221 u20 20) u84 84),Z691,Z691⟩,⟨(R Z1817 u97 97),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u38 Z2756 38),Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),Z5541,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2242,(R (R Z7605 u40 40) u104 104),Z2242,Z2242⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z317 15),Z4855,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1306,(R (R Z6639 u40 40) u104 104),Z1306,Z1306⟩,⟨(R u38 Z2366 38),(R (R Z7800 u40 40) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u15 Z517 15),(R (R Z5068 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1510,(R Z6914 u82 82),Z1510,Z1510⟩,Z2594,Z3418⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u38 Z1873 38),(R (R Z7239 u82 82) u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z2834 127),Z3675⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R Z1150 u24 24),(R Z5656 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2259,(R Z7639 u94 94),Z2259,Z2259⟩,Z3092⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4927 u20 20) u76 76) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,Z6728,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7828 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨Z581,(R Z5136 u124 124),Z581,Z581⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7027,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2647,Z3488⟩,⟨⟨(R u79 Z748 79),(R (R Z5262 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2015,Z2015⟩,(R (R Z2884 u24 24) u40 40),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7380 u40 40) u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u1 Z201 1),(R Z4740 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,(R Z5843 u106 106),Z1259,Z1259⟩,⟨Z2329,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2329,Z2329⟩,Z3177⟩,⟨⟨(R u65 Z441 65),(R (R Z4989 u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R Z6835 u94 94),Z1406,Z1406⟩,(R u49 Z2514 49),(R u127 Z3300 127)⟩,⟨⟨(R u79 Z658 79),(R Z5192 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,(R (R Z7152 u40 40) u104 104),Z1786,Z1786⟩,(R u113 Z2727 113),Z3557⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5420,Z917,Z917⟩,⟨Z2218,Z7479,Z2218,Z2218⟩,Z2990⟩,⟨⟨(R Z268 u22 22),(R (R Z4778 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1293,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1293,Z1293⟩,⟨Z2354,(R (R Z7769 u40 40) u104 104),Z2354,Z2354⟩,Z3208⟩,⟨⟨Z482,(R Z5051 u76 76),Z482,Z482⟩,⟨Z1490,Z6883,Z1490,Z1490⟩,(R u49 Z2542 49),Z3359⟩,⟨⟨Z696,(R (R Z5225 u20 20) u84 84),Z696,Z696⟩,⟨Z1828,(R Z7219 u82 82),Z1828,Z1828⟩,(R u86 Z2783 86),Z3617⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1053 86),(R Z5567 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2247,(R (R Z7612 u40 40) u104 104),Z2247,Z2247⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z331 79),(R Z4892 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1318,(R (R Z6647 u40 40) u104 104),Z1318,Z1318⟩,⟨Z2378,Z7811,Z2378,Z2378⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5072 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,(R Z6971 u94 94),Z1519,Z1519⟩,(R u49 Z2598 49),Z3434⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5245 u20 20) u84 84) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7247 u82 82) u94 94),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z2846 127),Z3684⟩⟩,⟨⟨⟨Z159,(R (R Z4122 u20 20) u84 84),Z159,Z159⟩,⟨(R u88 Z1156 88),(R (R Z5736 u106 106) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2263,Z7655,Z2263,Z2263⟩,Z3096⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1376,(R (R Z6741 u40 40) u104 104),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7832 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3264⟩,⟨⟨Z590,(R Z5146 u124 124),Z590,Z590⟩,⟨Z1629,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1629,Z1629⟩,(R Z2669 u20 20),Z3495⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5266 u20 20) u84 84) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2025 u104 104),(R Z7283 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u88 Z2892 88),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5301 u20 20) u84 84) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2142,Z7389,Z2142,Z2142⟩,Z2965⟩,⟨⟨(R u65 Z225 65),(R (R Z4749 u76 76) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,(R Z5849 u106 106),Z1265,Z1265⟩,⟨Z2340,(R (R (R Z7713 u40 40) u94 94) u104 104),Z2340,Z2340⟩,Z3190⟩,⟨⟨(R u65 Z450 65),(R (R Z5010 u76 76) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1421,(R (R Z6856 u40 40) u104 104),Z1421,Z1421⟩,(R u113 Z2525 113),Z3319⟩,⟨⟨Z671,(R (R Z5212 u20 20) u84 84),Z671,Z671⟩,⟨Z1791,(R (R Z7156 u40 40) u104 104),Z1791,Z1791⟩,(R u113 Z2738 113),Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,Z5510,Z960,Z960⟩,⟨Z2229,Z7577,Z2229,Z2229⟩,(R (R Z3012 u106 106) u124 124)⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1297,(R (R Z6466 u40 40) u104 104),Z1297,Z1297⟩,⟨Z2358,(R (R Z7779 u40 40) u104 104),Z2358,Z2358⟩,Z3215⟩,⟨⟨Z491,(R (R Z5059 u20 20) u84 84),Z491,Z491⟩,⟨(R Z1495 u94 94),Z6896,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u49 Z2548 49),Z3393⟩,⟨⟨Z706,(R (R Z5230 u20 20) u84 84),Z706,Z706⟩,⟨(R u98 Z1847 98),(R Z7224 u82 82),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u86 Z2797 86),Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,Z5574,Z1075,Z1075⟩,⟨Z2251,(R (R Z7616 u40 40) u104 104),Z2251,Z2251⟩,(R Z3068 u124 124)⟩,⟨⟨(R u79 Z341 79),(R (R Z4914 u76 76) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6707,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z7820 u40 40) u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z556 79),Z5105,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1526 u22 22),(R (R Z7002 u40 40) u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u113 Z2623 113),Z3455⟩,⟨⟨(R u15 Z733 15),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u38 Z1932 38),(R Z7263 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z2852 127),Z3699⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4210 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1165 88),(R Z5768 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7667 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1388,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1388,Z1388⟩,⟨Z2477,Z7844,Z2477,Z2477⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z621 15),Z5168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),(R (R Z7061 u40 40) u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z2673 u20 20),Z3501⟩,⟨⟨(R u15 Z760 15),(R (R Z5274 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R Z7290 u82 82),Z2083,Z2083⟩,(R Z2906 u104 104),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5305 u20 20) u84 84) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2152,(R (R Z7454 u40 40) u104 104),Z2152,Z2152⟩,Z2978⟩,⟨⟨(R u65 Z237 65),(R Z4761 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,Z5865,Z1283,Z1283⟩,⟨Z2345,(R (R (R Z7717 u40 40) u94 94) u104 104),Z2345,Z2345⟩,Z3196⟩,⟨⟨Z463,(R (R Z5019 u76 76) u124 124),Z463,Z463⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z6865 u40 40) u104 104),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,(R u113 Z2530 113),Z3324⟩,⟨⟨Z683,(R (R Z5217 u20 20) u84 84),Z683,Z683⟩,⟨Z1799,Z7165,Z1799,Z1799⟩,(R u113 Z2745 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z5531,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2237,Z7597,Z2237,Z2237⟩,(R (R Z3017 u106 106) u124 124)⟩,⟨⟨(R u15 Z302 15),(R Z4819 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1302,(R (R Z6603 u40 40) u104 104),Z1302,Z1302⟩,⟨(R u38 Z2362 38),Z7795,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R Z3225 u94 94)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5063 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1503,(R (R Z6906 u82 82) u94 94),Z1503,Z1503⟩,(R u113 (R u98 Z2570 98) 113),Z3399⟩,⟨⟨Z715,(R (R Z5234 u20 20) u84 84),Z715,Z715⟩,⟨(R u98 Z1859 98),(R Z7233 u82 82),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u63 Z2811 63),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5581,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2255,Z7631,Z2255,Z2255⟩,Z3085⟩,⟨⟨Z349,(R (R (R Z4923 u20 20) u76 76) u84 84),Z349,Z349⟩,⟨Z1356,Z6722,Z1356,Z1356⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7824 u40 40) u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3252 127)⟩,⟨⟨Z568,Z5111,Z568,Z568⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7018 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2634 113),Z3463⟩,⟨⟨(R u79 Z743 79),(R (R Z5257 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R (R Z7272 u40 40) u82 82) u104 104),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,(R Z2880 u40 40),Z3708⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4239 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5777 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z7671 u40 40) u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z411 1),(R Z4967 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1393,Z6810,Z1393,Z1393⟩,Z2493,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z633 15),(R Z5175 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7107 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2696 u84 84),Z3521⟩,⟨⟨(R u15 Z764 15),(R (R Z5286 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2105,(R (R Z7336 u40 40) u104 104),Z2105,Z2105⟩,(R u49 Z2930 49),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2122,Z7376,Z2122,Z2122⟩,(R u113 Z2947 113)⟩,⟨⟨(R u1 Z195 1),(R Z4733 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5821 u106 106) u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2326,Z7684,Z2326,Z2326⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4977 u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z6822 u40 40) u104 104),Z1400,Z1400⟩,(R Z2505 u104 104),(R u127 Z3294 127)⟩,⟨⟨(R u79 Z648 79),Z5183,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z7138 u40 40) u104 104),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R u49 Z2706 49),Z3542⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3817,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5310 u20 20) u84 84) u124 124),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2212,(R (R Z7471 u40 40) u104 104),Z2212,Z2212⟩,Z2987⟩,⟨⟨(R u38 Z256 38),(R (R Z4773 u20 20) u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1289,(R (R Z6075 u40 40) u104 104),Z1289,Z1289⟩,⟨Z2351,(R Z7726 u94 94),Z2351,Z2351⟩,Z3201⟩,⟨⟨Z478,(R (R (R Z5040 u76 76) u106 106) u124 124),Z478,Z478⟩,⟨Z1456,Z6875,Z1456,Z1456⟩,(R u113 Z2538 113),Z3351⟩,⟨⟨Z693,(R (R Z5222 u20 20) u84 84),Z693,Z693⟩,⟨Z1818,(R (R (R Z7195 u40 40) u82 82) u104 104),Z1818,Z1818⟩,(R u38 Z2767 38),Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),(R Z5559 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2243,Z7607,Z2243,Z2243⟩,(R u63 Z3031 63)⟩,⟨⟨(R u15 Z318 15),(R Z4857 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1307,(R (R Z6642 u40 40) u104 104),Z1307,Z1307⟩,⟨Z2367,(R (R Z7801 u40 40) u104 104),Z2367,Z2367⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5069 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1512,(R Z6915 u82 82),Z1512,Z1512⟩,(R u49 Z2595 49),Z3420⟩,⟨⟨(R Z722 u94 94),(R (R Z5241 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1911,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z1911,Z1911⟩,(R u127 Z2837 127),Z3680⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨(R Z1151 u24 24),(R Z5661 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2260,(R Z7640 u94 94),Z2260,Z2260⟩,Z3093⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,Z6729,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7829 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨Z585,Z5137,Z585,Z585⟩,⟨Z1606,Z7030,Z1606,Z1606⟩,Z2652,Z3489⟩,⟨⟨(R u79 Z749 79),(R (R Z5263 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2016,Z2016⟩,(R (R Z2885 u24 24) u40 40),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z7381 u40 40) u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u1 Z207 1),(R (R Z4744 u76 76) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1260,(R Z5846 u106 106),Z1260,Z1260⟩,⟨Z2330,(R Z7704 u94 94),Z2330,Z2330⟩,Z3182⟩,⟨⟨(R u65 Z446 65),(R (R Z5005 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R Z6838 u94 94),Z1407,Z1407⟩,(R u49 Z2515 49),(R Z3316 u124 124)⟩,⟨⟨(R u79 Z659 79),(R (R Z5208 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,(R (R Z7153 u40 40) u104 104),Z1787,Z1787⟩,(R u113 Z2731 113),Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5424 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2219,Z7487,Z2219,Z2219⟩,Z2991⟩,⟨⟨(R u86 Z276 86),(R (R Z4779 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1294,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1294,Z1294⟩,⟨Z2355,(R (R Z7776 u40 40) u104 104),Z2355,Z2355⟩,Z3209⟩,⟨⟨Z483,(R (R Z5052 u76 76) u124 124),Z483,Z483⟩,⟨Z1491,(R Z6884 u82 82),Z1491,Z1491⟩,(R u49 Z2543 49),Z3375⟩,⟨⟨Z697,(R (R Z5227 u20 20) u84 84),Z697,Z697⟩,⟨Z1838,(R (R (R Z7220 u40 40) u82 82) u104 104),Z1838,Z1838⟩,(R u86 Z2788 86),Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R Z5568 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2248,(R (R Z7613 u40 40) u104 104),Z2248,Z2248⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1324,(R (R Z6650 u40 40) u104 104),Z1324,Z1324⟩,⟨Z2384,Z7816,Z2384,Z2384⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z550 79),Z5088,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1521 u22 22),(R (R Z6975 u40 40) u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u49 Z2610 49),Z3437⟩,⟨⟨(R u15 Z728 15),(R (R Z5246 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7257 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u127 Z2847 127),Z3686⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4123 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1158 88),(R Z5741 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2264,Z7659,Z2264,Z2264⟩,Z3097⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1377,Z6744,Z1377,Z1377⟩,⟨Z2454,Z7833,Z2454,Z2454⟩,(R u63 Z3265 63)⟩,⟨⟨Z591,Z5147,Z591,Z591⟩,⟨(R Z1630 u24 24),(R Z7047 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2670 u20 20),Z3496⟩,⟨⟨(R u79 Z757 79),(R (R Z5267 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2027 u104 104),(R Z7284 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u88 Z2898 88),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5302 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,Z7396,Z2143,Z2143⟩,Z2966⟩,⟨⟨(R u65 Z227 65),(R (R Z4751 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,(R (R Z5850 u106 106) u124 124),Z1267,Z1267⟩,⟨Z2342,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2342,Z2342⟩,Z3192⟩,⟨⟨(R u65 Z452 65),(R (R Z5014 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6860,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u113 Z2526 113),Z3320⟩,⟨⟨Z676,(R (R Z5214 u20 20) u84 84),Z676,Z676⟩,⟨Z1796,(R (R Z7157 u40 40) u104 104),Z1796,Z1796⟩,(R u113 Z2739 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z5519 u124 124),Z961,Z961⟩,⟨Z2230,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2230,Z2230⟩,(R Z3013 u124 124)⟩,⟨⟨(R u86 Z290 86),(R (R Z4783 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1298,(R (R Z6467 u40 40) u104 104),Z1298,Z1298⟩,⟨(R u38 Z2359 38),(R (R Z7780 u40 40) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3217⟩,⟨⟨Z502,(R (R Z5060 u20 20) u84 84),Z502,Z502⟩,⟨(R Z1496 u94 94),(R Z6901 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2550 49),Z3394⟩,⟨⟨Z708,(R (R Z5231 u20 20) u84 84),Z708,Z708⟩,⟨(R u98 Z1848 98),(R Z7226 u82 82),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2800 u102 102),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5576,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2252,(R (R Z7617 u40 40) u104 104),Z2252,Z2252⟩,Z3073⟩,⟨⟨(R u79 Z343 79),(R Z4917 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6713,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2397 u106 106),(R (R Z7821 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z557 79),Z5107,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7009 u40 40) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2624 113),Z3456⟩,⟨⟨(R u15 Z735 15),(R (R Z5254 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1933 38),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z2855,Z3703⟩⟩,⟨⟨⟨Z174,(R (R (R Z4225 u20 20) u84 84) u106 106),Z174,Z174⟩,⟨Z1167,(R Z5770 u106 106),Z1167,Z1167⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7668 u40 40) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z401 u104 104),(R Z4952 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1389,(R Z6761 u82 82),Z1389,Z1389⟩,⟨(R Z2478 u40 40),Z7846,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z622 15),(R Z5172 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u94 94),Z7062,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2679,Z3505⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5275 u20 20) u84 84) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2084,(R Z7291 u82 82),Z2084,Z2084⟩,Z2912,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5306 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2155,Z7462,Z2155,Z2155⟩,Z2979⟩,⟨⟨(R u65 Z238 65),(R (R Z4769 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,(R Z5869 u124 124),Z1285,Z1285⟩,⟨Z2347,(R Z7718 u94 94),Z2347,Z2347⟩,Z3197⟩,⟨⟨Z471,(R Z5032 u76 76),Z471,Z471⟩,⟨Z1447,(R (R Z6866 u40 40) u104 104),Z1447,Z1447⟩,(R u113 Z2531 113),Z3325⟩,⟨⟨Z688,(R (R Z5218 u20 20) u84 84),Z688,Z688⟩,⟨Z1800,Z7166,Z1800,Z1800⟩,Z2750,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3848,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z967 u84 84),(R Z5535 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2238,(R (R Z7598 u40 40) u104 104),Z2238,Z2238⟩,Z3018⟩,⟨⟨(R u15 Z308 15),Z4820,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1303,(R (R Z6631 u40 40) u104 104),Z1303,Z1303⟩,⟨(R u38 Z2363 38),(R (R Z7797 u40 40) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5065 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1504,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1504,Z1504⟩,(R u113 Z2572 113),Z3412⟩,⟨⟨(R Z718 u94 94),(R (R Z5235 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u98 Z1860 98),(R Z7234 u82 82),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u63 Z2814 63),Z3654⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z5583,Z1129,Z1129⟩,⟨Z2256,(R Z7634 u94 94),Z2256,Z2256⟩,Z3086⟩,⟨⟨Z353,(R (R (R Z4924 u20 20) u76 76) u84 84),Z353,Z353⟩,⟨Z1362,Z6723,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7825 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨Z576,Z5112,Z576,Z576⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7019 u40 40) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2635 113),Z3464⟩,⟨⟨(R u79 Z744 79),(R (R Z5258 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,(R (R (R Z7273 u40 40) u82 82) u104 104),Z1977,Z1977⟩,(R Z2881 u24 24),Z3716⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4241 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5784 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2295,(R (R Z7672 u40 40) u104 104),Z2295,Z2295⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z414 1),(R Z4968 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z6811 u40 40) u104 104),Z1394,Z1394⟩,(R Z2501 u104 104),(R u63 Z3273 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5176 u106 106) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u98 Z1754 98),(R (R Z7111 u40 40) u104 104),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R (R Z2697 u84 84) u124 124),Z3524⟩,⟨⟨(R u15 Z765 15),(R (R Z5288 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2107,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2107,Z2107⟩,(R u49 Z2932 49),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7378 u40 40) u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5839 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2327,Z7685,Z2327,Z2327⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z437 65),(R Z4978 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,Z6824,Z1401,Z1401⟩,(R u49 Z2509 49),(R u127 Z3298 127)⟩,⟨⟨(R u79 Z656 79),Z5186,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R Z7145 u40 40) u104 104),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,(R u49 Z2707 49),Z3543⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R Z888 u20 20),(R (R Z5311 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2214,(R (R Z7472 u40 40) u104 104),Z2214,Z2214⟩,Z2988⟩,⟨⟨(R u38 Z260 38),(R (R Z4774 u20 20) u84 84),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1290,(R (R Z6142 u40 40) u104 104),Z1290,Z1290⟩,⟨Z2352,(R Z7731 u94 94),Z2352,Z2352⟩,Z3202⟩,⟨⟨Z480,(R Z5043 u76 76),Z480,Z480⟩,⟨Z1470,Z6881,Z1470,Z1470⟩,(R u113 (R Z2540 u97 97) 113),Z3352⟩,⟨⟨Z694,(R (R Z5223 u20 20) u84 84),Z694,Z694⟩,⟨Z1826,(R Z7215 u82 82),Z1826,Z1826⟩,(R Z2775 u22 22),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),Z5563,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2245,Z7609,Z2245,Z2245⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z320 15),(R Z4883 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,(R (R Z6643 u40 40) u104 104),Z1308,Z1308⟩,⟨(R u38 Z2368 38),(R (R Z7802 u40 40) u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z5070 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1513,(R (R Z6925 u40 40) u104 104),Z1513,Z1513⟩,(R u49 Z2596 49),Z3432⟩,⟨⟨(R Z723 u94 94),(R (R Z5243 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1913,(R (R Z7243 u82 82) u94 94),Z1913,Z1913⟩,(R u127 Z2840 127),Z3682⟩⟩,⟨⟨⟨Z150,Z3885,Z150,Z150⟩,⟨(R Z1153 u24 24),(R Z5707 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2261,(R Z7642 u94 94),Z2261,Z2261⟩,Z3094⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R Z6731 u82 82),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7830 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3261 127)⟩,⟨⟨Z588,(R Z5141 u106 106),Z588,Z588⟩,⟨(R Z1627 u24 24),Z7034,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2664,Z3491⟩,⟨⟨(R u79 Z750 79),(R (R Z5264 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2019,(R Z7278 u82 82),Z2019,Z2019⟩,Z2886,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z794 79),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2139,(R (R Z7382 u40 40) u104 104),Z2139,Z2139⟩,(R u113 Z2958 113)⟩,⟨⟨(R u1 Z213 1),(R Z4745 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,(R Z5847 u106 106),Z1262,Z1262⟩,⟨Z2331,(R (R (R Z7705 u40 40) u94 94) u104 104),Z2331,Z2331⟩,Z3184⟩,⟨⟨(R u65 Z447 65),(R Z5006 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z6849 u40 40) u104 104),Z1410,Z1410⟩,(R u49 Z2522 49),Z3317⟩,⟨⟨(R u79 Z660 79),(R (R Z5209 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R (R Z7154 u40 40) u104 104),Z1788,Z1788⟩,(R u113 Z2732 113),Z3561⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z5462 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2223,(R Z7567 u94 94),Z2223,Z2223⟩,Z2998⟩,⟨⟨(R u86 Z281 86),(R (R Z4780 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1295,(R (R Z6266 u40 40) u104 104),Z1295,Z1295⟩,⟨(R u38 Z2356 38),(R (R Z7777 u40 40) u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3211⟩,⟨⟨Z484,(R (R Z5054 u76 76) u124 124),Z484,Z484⟩,⟨Z1493,Z6889,Z1493,Z1493⟩,(R u49 Z2545 49),Z3378⟩,⟨⟨Z702,(R (R (R Z5228 u20 20) u84 84) u106 106),Z702,Z702⟩,⟨(R Z1843 u40 40),(R Z7222 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u86 Z2792 86),Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R Z5569 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2249,(R (R Z7614 u40 40) u104 104),Z2249,Z2249⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z335 79),(R Z4907 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1330,(R (R Z6651 u40 40) u104 104),Z1330,Z1330⟩,⟨Z2390,(R (R Z7818 u40 40) u104 104),Z2390,Z2390⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z551 79),Z5103,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1522 u22 22),Z6978,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u113 Z2621 113),Z3451⟩,⟨⟨(R u15 Z731 15),(R (R Z5247 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u127 Z2849 127),Z3688⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4199 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1159 88),Z5747,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2265,(R (R Z7660 u40 40) u104 104),Z2265,Z2265⟩,Z3124⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1382,Z6746,Z1382,Z1382⟩,⟨(R Z2475 u40 40),Z7841,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3266 63)⟩,⟨⟨Z618,Z5166,Z618,Z618⟩,⟨(R Z1631 u24 24),(R Z7048 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2671 u20 20),Z3498⟩,⟨⟨Z758,(R (R (R Z5270 u20 20) u84 84) u106 106),Z758,Z758⟩,⟨(R Z2028 u104 104),(R Z7285 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u88 Z2900 88),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5303 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2146,(R (R Z7416 u40 40) u104 104),Z2146,Z2146⟩,Z2968⟩,⟨⟨(R u65 Z232 65),Z4754,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,(R (R Z5852 u106 106) u124 124),Z1268,Z1268⟩,⟨Z2343,(R (R (R Z7715 u40 40) u94 94) u104 104),Z2343,Z2343⟩,Z3194⟩,⟨⟨Z455,(R Z5015 u76 76),Z455,Z455⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z6863 u40 40) u104 104),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,(R u113 Z2527 113),Z3321⟩,⟨⟨Z677,(R (R (R Z5215 u20 20) u84 84) u106 106),Z677,Z677⟩,⟨Z1797,Z7160,Z1797,Z1797⟩,(R u113 Z2743 113),Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z5525 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2235,(R Z7583 u94 94),Z2235,Z2235⟩,(R (R Z3014 u106 106) u124 124)⟩,⟨⟨(R Z295 u102 102),Z4815,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1299,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1299,Z1299⟩,⟨Z2360,(R (R Z7781 u40 40) u104 104),Z2360,Z2360⟩,Z3220⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5061 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),(R Z6904 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2568 113),Z3395⟩,⟨⟨Z710,(R (R Z5232 u20 20) u84 84),Z710,Z710⟩,⟨Z1852,(R (R Z7227 u82 82) u94 94),Z1852,Z1852⟩,Z2806,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5577,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2253,Z7623,Z2253,Z2253⟩,Z3080⟩,⟨⟨(R u79 Z344 79),(R Z4918 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6714 u82 82),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2398 u102 102),(R (R Z7822 u40 40) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z562 u76 76),(R Z5108 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7016 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2632 113),Z3458⟩,⟨⟨(R u15 Z741 15),(R (R Z5255 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1934 38),(R Z7267 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2859,Z3704⟩⟩,⟨⟨⟨Z180,(R (R (R Z4226 u20 20) u84 84) u106 106),Z180,Z180⟩,⟨Z1168,(R (R Z5772 u106 106) u124 124),Z1168,Z1168⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z7669 u40 40) u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R u63 Z3140 63)⟩,⟨⟨Z406,(R Z4955 u76 76),Z406,Z406⟩,⟨Z1390,(R (R Z6772 u40 40) u104 104),Z1390,Z1390⟩,⟨(R Z2479 u40 40),Z7848,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z630 15),(R Z5173 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7075 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2685,Z3506⟩,⟨⟨(R u15 Z762 15),(R (R Z5276 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2099,(R Z7292 u82 82),Z2099,Z2099⟩,(R u49 Z2920 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5307 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2162 u34 34),(R (R Z7468 u40 40) u104 104),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z2981⟩,⟨⟨(R u65 Z239 65),(R (R Z4770 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,(R Z5872 u124 124),Z1286,Z1286⟩,⟨Z2348,(R Z7722 u94 94),Z2348,Z2348⟩,Z3198⟩,⟨⟨Z472,(R (R Z5036 u76 76) u106 106),Z472,Z472⟩,⟨Z1452,(R (R Z6867 u40 40) u104 104),Z1452,Z1452⟩,(R u113 Z2533 113),Z3328⟩,⟨⟨Z689,(R (R Z5219 u20 20) u84 84),Z689,Z689⟩,⟨(R Z1814 u97 97),Z7171,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2753,Z3601⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3849,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z969,Z5539,Z969,Z969⟩,⟨Z2240,Z7601,Z2240,Z2240⟩,(R u63 Z3019 63)⟩,⟨⟨(R u15 Z309 15),Z4823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,(R (R Z6635 u40 40) u104 104),Z1304,Z1304⟩,⟨Z2364,(R (R Z7798 u40 40) u104 104),Z2364,Z2364⟩,(R Z3227 u94 94)⟩,⟨⟨Z512,(R (R (R Z5066 u20 20) u84 84) u106 106),Z512,Z512⟩,⟨Z1506,(R Z6912 u82 82),Z1506,Z1506⟩,(R u113 (R u98 Z2573 98) 113),Z3413⟩,⟨⟨Z719,(R (R Z5236 u20 20) u84 84),Z719,Z719⟩,⟨(R Z1869 u104 104),(R Z7235 u82 82),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u63 Z2815 63),Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5585,Z1141,Z1141⟩,⟨Z2257,(R (R (R Z7636 u40 40) u94 94) u104 104),Z2257,Z2257⟩,Z3087⟩,⟨⟨Z354,(R (R (R Z4925 u20 20) u76 76) u84 84),Z354,Z354⟩,⟨Z1364,(R (R Z6724 u40 40) u104 104),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7826 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨Z579,Z5114,Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7020 u40 40) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2636 113),Z3465⟩,⟨⟨(R u79 Z745 79),(R (R Z5260 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z2882 u24 24) u40 40),Z3718⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4243 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5788 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2300,Z7677,Z2300,Z2300⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4972 u76 76) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,Z6812,Z1395,Z1395⟩,(R Z2502 u104 104),(R u63 Z3274 63)⟩,⟨⟨(R u79 Z645 79),(R Z5177 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),Z7114,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,(R (R Z2698 u84 84) u124 124),Z3536⟩,⟨⟨(R u15 Z766 15),(R (R Z5289 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2108,(R (R Z7363 u40 40) u104 104),Z2108,Z2108⟩,(R u113 Z2940 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7379 u40 40) u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u1 Z200 1),(R Z4737 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5841 u106 106) u124 124),Z1235,Z1235⟩,⟨Z2328,Z7687,Z2328,Z2328⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z440 65),(R Z4980 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R (R Z6832 u40 40) u94 94) u104 104),Z1404,Z1404⟩,(R u49 Z2511 49),(R u127 Z3299 127)⟩,⟨⟨(R u79 Z657 79),Z5189,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z7149,Z1765,Z1765⟩,(R u49 Z2719 49),Z3553⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z889 u22 22),(R (R (R Z5312 u20 20) u84 84) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2217,(R (R Z7473 u40 40) u104 104),Z2217,Z2217⟩,Z2989⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1292,(R (R Z6143 u40 40) u104 104),Z1292,Z1292⟩,⟨(R u38 Z2353 38),(R Z7732 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3203⟩,⟨⟨Z481,(R (R Z5045 u76 76) u124 124),Z481,Z481⟩,⟨Z1471,Z6882,Z1471,Z1471⟩,Z2541,Z3357⟩,⟨⟨Z695,(R (R Z5224 u20 20) u84 84),Z695,Z695⟩,⟨Z1827,(R (R Z7216 u82 82) u94 94),Z1827,Z1827⟩,Z2781,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),(R Z5566 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2246,Z7611,Z2246,Z2246⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4887 u106 106) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1317,(R (R Z6645 u40 40) u104 104),Z1317,Z1317⟩,⟨Z2377,Z7808,Z2377,Z2377⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R (R Z6964 u40 40) u104 104),Z1516,Z1516⟩,(R u49 Z2597 49),Z3433⟩,⟨⟨(R u15 Z726 15),(R (R Z5244 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z7245 u82 82) u94 94),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u127 Z2841 127),Z3683⟩⟩,⟨⟨⟨Z152,Z3886,Z152,Z152⟩,⟨(R Z1154 u24 24),(R Z5732 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2262,(R (R Z7653 u40 40) u104 104),Z2262,Z2262⟩,Z3095⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R Z6737 u94 94),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7831 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨Z589,Z5144,Z589,Z589⟩,⟨(R Z1628 u24 24),Z7035,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2668,Z3493⟩,⟨⟨(R u79 Z751 79),(R (R Z5265 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R Z7282 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u88 Z2889 88),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3774,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),(R (R Z5300 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2140,Z7388,Z2140,Z2140⟩,Z2961⟩,⟨⟨(R u65 Z221 65),(R Z4747 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,(R (R Z5848 u106 106) u124 124),Z1264,Z1264⟩,⟨Z2339,(R (R (R Z7712 u40 40) u94 94) u104 104),Z2339,Z2339⟩,Z3186⟩,⟨⟨(R u65 Z449 65),(R Z5008 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z6853,Z1413,Z1413⟩,(R u49 Z2524 49),Z3318⟩,⟨⟨Z669,(R (R Z5211 u20 20) u84 84),Z669,Z669⟩,⟨Z1789,(R (R Z7155 u40 40) u104 104),Z1789,Z1789⟩,(R u113 Z2733 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z5486 u124 124),Z943,Z943⟩,⟨Z2224,(R (R Z7571 u40 40) u104 104),Z2224,Z2224⟩,Z3009⟩,⟨⟨(R u86 Z285 86),(R (R Z4781 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1296,(R (R Z6323 u40 40) u104 104),Z1296,Z1296⟩,⟨(R u38 Z2357 38),(R (R Z7778 u40 40) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3214⟩,⟨⟨Z485,(R (R Z5058 u20 20) u84 84),Z485,Z485⟩,⟨(R Z1494 u94 94),(R (R Z6894 u40 40) u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u49 Z2546 49),Z3392⟩,⟨⟨Z704,(R (R Z5229 u20 20) u84 84),Z704,Z704⟩,⟨(R u98 Z1846 98),(R Z7223 u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u86 Z2794 86),Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),(R Z5571 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2250,(R (R Z7615 u40 40) u104 104),Z2250,Z2250⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z340 79),(R Z4910 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6705,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7819 u40 40) u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z555 79),Z5104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1525 u22 22),(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u113 Z2622 113),Z3452⟩,⟨⟨(R u15 Z732 15),(R (R Z5248 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1923 u97 97),(R Z7262 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z2850 127),Z3697⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4206 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1161 88),(R Z5752 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2273,Z7666,Z2273,Z2273⟩,(R u63 Z3125 63)⟩,⟨⟨(R u88 Z393 88),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1383,Z6747,Z1383,Z1383⟩,⟨(R Z2476 u40 40),Z7843,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z620 15),Z5167,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1649 88),(R Z7052 u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z2672 u20 20),Z3500⟩,⟨⟨(R u15 Z759 15),(R (R Z5273 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R Z7286 u82 82),Z2029,Z2029⟩,(R u88 Z2903 88),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5304 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2148,(R (R (R Z7437 u40 40) u94 94) u104 104),Z2148,Z2148⟩,Z2977⟩,⟨⟨(R u65 Z233 65),Z4757,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,(R Z5858 u124 124),Z1282,Z1282⟩,⟨Z2344,(R (R (R Z7716 u40 40) u94 94) u104 104),Z2344,Z2344⟩,Z3195⟩,⟨⟨Z459,(R Z5017 u76 76),Z459,Z459⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z6864 u40 40) u104 104),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u113 Z2529 113),Z3323⟩,⟨⟨Z679,(R (R Z5216 u20 20) u84 84),Z679,Z679⟩,⟨Z1798,Z7163,Z1798,Z1798⟩,(R u113 Z2744 113),Z3578⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3843,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z965 u84 84),Z5529,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2236,(R Z7587 u94 94),Z2236,Z2236⟩,(R (R Z3015 u106 106) u124 124)⟩,⟨⟨Z300,Z4816,Z300,Z300⟩,⟨Z1301,(R (R Z6575 u40 40) u104 104),Z1301,Z1301⟩,⟨Z2361,Z7788,Z2361,Z2361⟩,Z3224⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5062 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1501,(R Z6905 u82 82),Z1501,Z1501⟩,(R u113 Z2569 113),Z3397⟩,⟨⟨Z712,(R (R (R Z5233 u20 20) u84 84) u124 124),Z712,Z712⟩,⟨(R u98 Z1858 98),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u63 Z2808 63),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5578,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2254,Z7626,Z2254,Z2254⟩,Z3082⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z6720 u94 94),Z1341,Z1341⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7823 u40 40) u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3251 127)⟩,⟨⟨Z567,Z5109,Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7017 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2633 113),Z3460⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5256 u20 20) u84 84) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1944 38),(R Z7270 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z2860,Z3706⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4238 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1181,Z5775,Z1181,Z1181⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7670 u40 40) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z408 1),(R Z4966 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,(R (R Z6786 u40 40) u104 104),Z1392,Z1392⟩,⟨Z2492,Z7852,Z2492,Z2492⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z632 15),(R Z5174 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7100 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2695 u84 84) u124 124),Z3517⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2104,(R (R Z7325 u40 40) u104 104),Z2104,Z2104⟩,(R u49 Z2921 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5308 u20 20) u84 84) u124 124),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2189,(R (R Z7469 u40 40) u104 104),Z2189,Z2189⟩,Z2984⟩,⟨⟨Z247,(R (R Z4771 u20 20) u84 84),Z247,Z247⟩,⟨Z1287,(R (R Z6003 u40 40) u104 104),Z1287,Z1287⟩,⟨Z2349,(R Z7723 u94 94),Z2349,Z2349⟩,Z3199⟩,⟨⟨Z474,(R (R Z5038 u76 76) u106 106),Z474,Z474⟩,⟨Z1453,(R (R Z6868 u40 40) u104 104),Z1453,Z1453⟩,(R u113 Z2534 113),Z3335⟩,⟨⟨Z690,(R (R (R Z5220 u20 20) u84 84) u124 124),Z690,Z690⟩,⟨(R Z1815 u97 97),(R (R Z7177 u82 82) u94 94),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2755,Z3602⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1023,(R Z5540 u124 124),Z1023,Z1023⟩,⟨Z2241,Z7604,Z2241,Z2241⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z315 15),(R Z4852 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1305,(R (R Z6636 u40 40) u104 104),Z1305,Z1305⟩,⟨(R u38 Z2365 38),(R (R Z7799 u40 40) u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u15 Z513 15),(R (R Z5067 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1507,(R Z6913 u82 82),Z1507,Z1507⟩,(R u113 (R u98 Z2575 98) 113),Z3417⟩,⟨⟨(R Z720 u94 94),(R (R Z5237 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1871,(R Z7237 u82 82),Z1871,Z1871⟩,(R u63 Z2826 63),Z3672⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1142,(R Z5606 u124 124),Z1142,Z1142⟩,⟨Z2258,(R Z7638 u94 94),Z2258,Z2258⟩,Z3091⟩,⟨⟨Z364,(R (R (R Z4926 u20 20) u76 76) u84 84),Z364,Z364⟩,⟨Z1366,Z6727,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7827 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨Z580,Z5127,Z580,Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7021 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2645,Z3467⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),(R (R (R Z7275 u40 40) u82 82) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z2883 u24 24) u40 40),Z3719⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4246 u20 20) u84 84) u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5817 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2318,Z7678,Z2318,Z2318⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z424 1),(R Z4974 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1397,Z6814,Z1397,Z1397⟩,Z2503,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z646 79),Z5178,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R Z7121 u40 40) u94 94) u104 104),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,(R (R Z2699 u84 84) u124 124),Z3539⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5290 u20 20) u84 84) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2109,Z7365,Z2109,Z2109⟩,(R u113 Z2943 113),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26530 ok26530)
