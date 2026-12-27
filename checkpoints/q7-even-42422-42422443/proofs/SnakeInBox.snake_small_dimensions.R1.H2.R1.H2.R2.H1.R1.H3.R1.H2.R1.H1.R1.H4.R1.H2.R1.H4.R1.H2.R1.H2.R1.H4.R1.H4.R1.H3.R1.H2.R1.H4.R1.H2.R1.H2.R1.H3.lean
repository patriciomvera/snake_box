import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s31607 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 79167790317584) (lf 90119) (lf 90119)) (node (lf 64325524299827) (lf 1008901980485435432) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711885015) (lf 9298167932724164952142) (lf 16711885015) (lf 16711885015)) (node (lf 17249050817) (lf 846767993437601804) (lf 17249050817) (lf 17249050817))) (node (node (lf 1243008891927830546) (lf 6420169582758764707864) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 94905178124558541550600218) (lf 1135039055815114792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 122608834625556) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 972880879511109652) (lf 3522857) (lf 3522857))) (node (node (lf 120957017759898) (lf 8855256894083166552088) (lf 120957017759898) (lf 120957017759898)) (node (lf 9445602264933595545760) (lf 837765192095268910) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131957436039342) (lf 122609640030276) (lf 131957436039342) (lf 131957436039342)) (node (lf 3359063) (lf 891806191687614506) (lf 3359063) (lf 3359063))) (node (node (lf 1425575) (lf 1116978477548273692) (lf 1425575) (lf 1425575)) (node (lf 15101190345) (lf 8043681236124437119030) (lf 15101190345) (lf 15101190345)) (node (lf 8389615707) (lf 7247921160) (lf 8389615707) (lf 8389615707)) (node (lf 3359103) (lf 103361878491196) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205143287027277830) (lf 963849490866208784) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101717107957927) (lf 900819985864507432) (lf 101717107957927) (lf 101717107957927)) (node (lf 9150593986187843141784) (lf 9298240000213807661152) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3318163) (lf 891813885987192844) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 819738698689347608) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 131948911951916) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305049) (lf 1004413778718703654) (lf 15101305049) (lf 15101305049)) (node (lf 3309875) (lf 7785480212) (lf 3309875) (lf 3309875))) (node (node (lf 1319067) (lf 8043681219631762702360) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1080963973643681844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727597867123) (lf 122608834936902) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408225) (lf 97863783186482) (lf 3408225) (lf 3408225))) (node (node (lf 90068884478223274941366282) (lf 7379535384781250838556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 9298059835337991585850) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672658419772) (lf 972875381952888840) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 1008892084880695324) (lf 972886378143219782) (lf 1008892084880695324) (lf 1008892084880695324)))) (node (node (node (lf 1206988890464952330) (lf 1116971880478572560) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 66524279136309) (lf 927847081589604392) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 14965833736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457297) (lf 7248314380) (lf 3457297) (lf 3457297))) (node (node (lf 119309428072601) (lf 927825091356885016) (lf 119309428072601) (lf 119309428072601)) (node (lf 68723570810925) (lf 927847081589604396) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500754985) (lf 860290894866645042) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440961) (lf 828753598149492774) (lf 3440961) (lf 3440961))) (node (node (lf 2214830097) (lf 8855419023669752184856) (lf 2214830097) (lf 2214830097)) (node (lf 48933166948361) (lf 963880277192015924) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 122610042863704) (lf 7986798647) (lf 7986798647)) (node (lf 3309933) (lf 101162049634360) (lf 3309933) (lf 3309933))) (node (node (lf 61026049777679) (lf 8265069172313467502620) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 8855419045659984740416) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007735) (lf 972880879511109640) (lf 1007735) (lf 1007735)) (lf 1008916274136809539))) (node (node (node (lf 10035172900632860393480) (lf 8265042144118633463824) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279021593) (lf 1008919572671741992) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810651) (lf 111057050353676) (lf 1810651) (lf 1810651)) (node (lf 3473693) (lf 990885382684229652) (lf 3473693) (lf 3473693))) (node (node (lf 119859250954395) (lf 819738698689445912) (lf 119859250954395) (lf 119859250954395)) (node (lf 1581247) (lf 1135020364117164076) (lf 1581247) (lf 1581247)) (node (lf 1639378441600868458) (lf 122607895412792) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424585) (lf 801734199408476202) (lf 3424585) (lf 3424585))) (node (node (lf 12953329809) (lf 981870486713860124) (lf 12953329809) (lf 12953329809)) (node (lf 1802442) (lf 1008926169741606964) (lf 1802442) (lf 1802442)) (node (lf 113643749955258445950943288) (lf 103358119641096) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3375481) (lf 101162855268408) (lf 3375481) (lf 3375481))) (node (node (lf 16107700398) (lf 3490021416) (lf 16107700398) (lf 16107700398)) (node (lf 9076798001593970114710) (lf 9150548940839411433544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023615) (lf 118754235842568) (lf 2023615) (lf 2023615)) (lf 8855121781696298680336)))) (node (node (node (node (lf 1543577607) (lf 927820693310341136) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864341) (lf 100059182432296) (lf 64325255864341) (lf 64325255864341)) (node (lf 136903762043081) (lf 8265123247394833252438) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248952545) (lf 91267250044940) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237015) (lf 7084252369413516525592) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 927837185984806956) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 14966128660) (lf 778319) (lf 778319)) (node (lf 3326251) (lf 108856349327380) (lf 3326251) (lf 3326251))) (node (node (lf 120958896832669) (lf 7896044216647034552344) (lf 120958896832669) (lf 120958896832669)) (node (lf 680003) (lf 1116988373152989230) (lf 680003) (lf 680003)) (node (lf 13577380161132323242088) (lf 7248314431) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211609) (lf 93466273873962) (lf 3211609) (lf 3211609))) (node (node (lf 57728185999399) (lf 837755296490618908) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101190289) (lf 9298059833138968330294) (lf 15101190289) (lf 15101190289)) (node (lf 16980598971) (lf 91264028819464) (lf 16980598971) (lf 16980598971)) (node (lf 3473791) (lf 108858631045188) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1812045835) (lf 1134986279256424464) (lf 1812045835) (lf 1812045835)) (node (lf 135802102669479) (lf 1080963973643681832) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 14965792788) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 101162317971468) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 927825091356852248) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 900819985864507436) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 122606687453222) (lf 942183) (lf 942183)) (node (lf 3359031) (lf 765703203097755686) (lf 3359031) (lf 3359031))) (node (node (lf 1826977) (lf 9298059816646293913624) (lf 1826977) (lf 1826977)) (node (lf 117661570236615) (lf 981886979388424244) (lf 117661570236615) (lf 117661570236615)) (node (lf 1675407239156768882) (lf 972888576562495562) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3514795) (lf 972875383832248370) (lf 3514795) (lf 3514795))) (node (node (lf 12483674283) (lf 8265006121918684200988) (lf 12483674283) (lf 12483674283)) (node (lf 12470512451469747699730) (lf 7896107289032050409536) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139105067049149) (lf 101159633616904) (lf 139105067049149) (lf 139105067049149)) (node (lf 4496719912) (lf 118754504409176) (lf 4496719912) (lf 4496719912)))) (node (node (node (lf 1140973575) (lf 9150404794865009737744) (lf 1140973575) (lf 1140973575)) (node (lf 31339772715033) (lf 1080969471201902632) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 122610042732552) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277077) (lf 118754504278028) (lf 3277077) (lf 3277077))) (node (node (lf 118759605084310) (lf 1080947480969183256) (lf 118759605084310) (lf 118759605084310)) (node (lf 139101174472891) (lf 1116998268757737516) (lf 139101174472891) (lf 139101174472891)) (node (lf 66527500509225) (lf 122607492759602) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 846767996390572070) (lf 3547567) (lf 3547567))) (node (node (lf 4362346521) (lf 9298167903037351002136) (lf 4362346521) (lf 4362346521)) (node (lf 12101532535098123517960) (lf 1117002666804314164) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16712130743) (lf 122610311299164) (lf 16712130743) (lf 16712130743)) (node (lf 3375473) (lf 891813888269008952) (lf 3375473) (lf 3375473))) (node (node (lf 11745452175) (lf 8855401011470265925660) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 9298167925027583557696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 909375) (lf 103361878130696) (lf 909375) (lf 909375)) (lf 5756068777307456864272))) (node (node (node (lf 1224996691971784712) (lf 9150512881256066826256) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136902151184537) (lf 1008923970718318632) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 7248535564) (lf 14832853149) (lf 14832853149)) (node (lf 3408159) (lf 97861098684436) (lf 3408159) (lf 3408159))) (node (node (lf 18143888187405) (lf 927825091356950552) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1117010363385823276) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 1004411581171810364) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 7969822195638356869162) (lf 3244363) (lf 3244363))) (node (node (lf 319523) (lf 1134992876326158364) (lf 319523) (lf 319523)) (node (lf 61028197556239) (lf 1080987063388209204) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955257345633878072) (lf 120952453169160) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3473785) (lf 103361072889916) (lf 3473785) (lf 3473785))) (node (node (lf 1466419) (lf 109955994976296) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 9150566955237920948296) (lf 53332287348761) (lf 53332287348761)) (node (lf 8658067569) (lf 120953527566344) (lf 8658067569) (lf 8658067569)) (lf 702640709660016656)))) (node (node (node (node (lf 4765048839) (lf 1080943082922639376) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 113254932578344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950553) (lf 9150666042126304673878) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 93466273333260) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 8043483061248158040088) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 100059182432300) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 1004396186532397094) (lf 1827023) (lf 1827023)) (node (lf 3359023) (lf 108858631045140) (lf 3359023) (lf 3359023))) (node (node (lf 516129) (lf 7600923333064909127704) (lf 516129) (lf 516129)) (node (lf 21743837250) (lf 9150485876150976970798) (lf 21743837250) (lf 21743837250)) (node (lf 1657395039200723048) (lf 14966227012) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440987) (lf 828760195219259442) (lf 3440987) (lf 3440987))) (node (node (lf 1333122668064743462) (lf 981870486713958428) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1646737) (lf 7379562422871689527354) (lf 1646737) (lf 1646737)) (node (lf 68727732084845) (lf 846770192460890120) (lf 68727732084845) (lf 68727732084845)) (node (lf 1080947480969109528) (lf 115455969345604) (lf 1080947480969109528) (lf 1080947480969109528)))) (node (node (node (lf 5033287691) (lf 837748699420852240) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651925158) (lf 900822184887795752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 14966128703) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195149) (lf 990895278289027084) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846089) (lf 1080947480969150488) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860061) (lf 1135007169977434156) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 1004403883382341674) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 801732000385220646) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 9150512885654113337368) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 1135009369000722484) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 111058459811914) (lf 2023543) (lf 2023543)) (node (lf 3260771) (lf 846777889579302968) (lf 3260771) (lf 3260771))) (node (node (lf 59927477723179) (lf 7600959364060951412764) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832836819) (lf 9150485886046581620800) (lf 14832836819) (lf 14832836819)) (node (lf 1153060609606779068) (lf 990893079265738760) (lf 1153060609606779068) (lf 1153060609606779068)) (node (lf 117653515960355) (lf 120954064568412) (lf 117653515960355) (lf 117653515960355)))) (node (node (node (lf 5301723143) (lf 9150422809263519252496) (lf 5301723143) (lf 5301723143)) (node (lf 35737953542169) (lf 963880277192015912) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567320846489067610) (lf 14966161416) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3408153) (lf 801731996492808212) (lf 3408153) (lf 3408153))) (node (node (lf 1946378259) (lf 6715398552731947221016) (lf 1946378259) (lf 1946378259)) (node (lf 138551351550138) (lf 1008916274136809516) (lf 138551351550138) (lf 138551351550138)) (node (lf 7449976939) (lf 122607895085112) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 91266444984358) (lf 3260741) (lf 3260741))) (node (node (lf 6510092321) (lf 85764860084252) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 1080977167783411764) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528440393817) (lf 7785480287) (lf 66528440393817) (lf 66528440393817)) (node (lf 3482023) (lf 972878681561825336) (lf 3482023) (lf 3482023))) (node (node (lf 96218744414351) (lf 9150566931048665137180) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 8043708267617806041160) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105583) (lf 6979878920) (lf 2105583) (lf 2105583)) (lf 6715299469142098378768))) (node (node (node (lf 1543675923) (lf 8265123208911926280208) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475160) (lf 1008926169741606952) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101304989) (lf 105014500835348) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 97864319909908) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569869) (lf 1080947480969248792) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 1117012562409111596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584210991) (lf 122608163815484) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 828755797709619242) (lf 3359055) (lf 3359055))) (node (node (lf 30239724216359) (lf 837755296490553372) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 1135039055815114804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140754200477880) (lf 97859890479112) (lf 140754200477880) (lf 140754200477880)) (node (lf 3219847) (lf 891816087560699964) (lf 3219847) (lf 3219847))) (node (node (lf 12483739827) (lf 123151745122344) (lf 12483739827) (lf 12483739827)) (node (lf 66526963769417) (lf 9298167929425630068808) (lf 66526963769417) (lf 66526963769417)) (node (lf 8658034785) (lf 97859890479116) (lf 8658034785) (lf 8658034785)) (lf 7084252365015470014480)))) (node (node (node (node (lf 22541666230281) (lf 819734300642869264) (lf 22541666230281) (lf 22541666230281)) (node (lf 93694038668630720082395158) (lf 131948911951912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711884953) (lf 9298167939321234718810) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 97863783038988) (lf 3252619) (lf 3252619))) (node (node (lf 12282175639) (lf 9297861658262689251352) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 113254932578348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517664) (lf 1004406082137194534) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522863) (lf 118754504278036) (lf 3522863) (lf 3522863))) (node (node (lf 188431) (lf 9150449835259330035736) (lf 188431) (lf 188431)) (node (lf 56630687948871) (lf 9150666020136072118318) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251)) (node (lf 3277149) (lf 8117414167024857743410) (lf 3277149) (lf 3277149))) (node (node (lf 1400875) (lf 1134992876326256668) (lf 1400875) (lf 1400875)) (node (lf 16175079625) (lf 8043681238323460374586) (lf 16175079625) (lf 16175079625)) (node (lf 68727329366109) (lf 93465468026888) (lf 68727329366109) (lf 68727329366109)) (node (lf 85764591607836) (lf 120953527566404) (lf 85764591607836) (lf 85764591607836)))) (node (node (node (lf 24740152582155) (lf 963849490866274320) (lf 24740152582155) (lf 24740152582155)) (node (lf 1515577) (lf 1008908577555300392) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 122607894986760) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326221) (lf 108856349327372) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252196339615170568) (lf 83566373732376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738221912093) (lf 1080966172666970156) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986798663) (lf 1004411579963850794) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 7453313359374526644262) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 8855401009271242670104) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 1080969471201902644) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147447) (lf 115455969452114) (lf 8121147447) (lf 8121147447)) (node (lf 3211625) (lf 846777892800528440) (lf 3211625) (lf 3211625))) (node (node (lf 1351139265865949226) (lf 8855337961075482624028) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1802450) (lf 9298086860234290741312) (lf 1802450) (lf 1802450)) (node (lf 1056891) (lf 103358656905224) (lf 1056891) (lf 1056891)) (lf 136347495456820))) (node (node (node (lf 113261375783055) (lf 9150449830861283524624) (lf 113261375783055) (lf 113261375783055)) (node (lf 66524279119897) (lf 1117002666804314152) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305051) (lf 122606686879756) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 91267250044948) (lf 3522841) (lf 3522841))) (node (node (lf 6107389979) (lf 7895990173451506008088) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 963883575726948396) (lf 532543) (lf 532543)) (node (lf 7449960491) (lf 972882535221231672) (lf 7449960491) (lf 7449960491)) (node (lf 3211591) (lf 91266713714726) (lf 3211591) (lf 3211591))) (node (node (lf 15100813469) (lf 864776894657396764) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 1008923970718318644) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306077753) (lf 1342275592) (lf 66528306077753) (lf 66528306077753)) (node (lf 3277173) (lf 990893080339775544) (lf 3277173) (lf 3277173))) (node (node (lf 12953444497) (lf 9150666010240467468316) (lf 12953444497) (lf 12953444497)) (node (lf 9076798002144061571270) (lf 9298086864632337252424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056431) (lf 990900775847247880) (lf 2056431) (lf 2056431)) (lf 7600743184681767469072))) (node (node (node (lf 5570453523) (lf 9298239956233342550032) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1080987063388209192) (lf 33539064487979) (lf 33539064487979)) (node (lf 2072797) (lf 101159298072596) (lf 2072797) (lf 2072797)) (node (lf 3309863) (lf 101162049536020) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 7084369463003828371480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559201) (lf 1135030259721961516) (lf 12953559201) (lf 12953559201)) (node (lf 110620845065368920025317422) (lf 122608834625604) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539279) (lf 846770196219133994) (lf 3539279) (lf 3539279))) (node (node (lf 88859811120682653817520134) (lf 963856087935975452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695945) (lf 8043645207327418089526) (lf 1695945) (lf 1695945)) (node (lf 140754200232120) (lf 108856348934152) (lf 140754200232120) (lf 140754200232120)) (node (lf 3441021) (lf 972880880853516348) (lf 3441021) (lf 3441021))) (node (node (lf 12483739827) (lf 95661001654312) (lf 12483739827) (lf 12483739827)) (node (lf 12691900407449987498056) (lf 8265105228598277226574) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8657838145) (lf 6979485708) (lf 8657838145) (lf 8657838145)) (lf 8264843985735028801552))))) (node (node (node (node (node (lf 155659) (lf 79168327188496) (lf 155659) (lf 155659)) (node (lf 64324987412501) (lf 1080959575597105192) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384921) (lf 9150666037728258162766) (lf 14564384921) (lf 14564384921)) (node (lf 17249018097) (lf 990883183660941324) (lf 17249018097) (lf 17249018097))) (node (node (lf 1243022086067363858) (lf 702645108243398680) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 103916399648939) (lf 1135043453861691432) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 122609103093780) (lf 794719) (lf 794719)) (node (lf 3162411) (lf 103361072824340) (lf 3162411) (lf 3162411))) (node (node (lf 990895282853224602) (lf 9150404799263056248856) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 565315) (lf 900815587817979950) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 120952655151172) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 891806191956049962) (lf 3424599) (lf 3424599))) (node (node (lf 1491111) (lf 1134992876326191132) (lf 1491111) (lf 1491111)) (node (lf 16174932169) (lf 8265042165009354391606) (lf 16174932169) (lf 16174932169)) (node (lf 8389615675) (lf 7784792072) (lf 8389615675) (lf 8389615675)) (node (lf 3383707) (lf 103361878523964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152083120300038) (lf 1008885487811002384) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101717107957911) (lf 963870381587218472) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 9298276029010826690656) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 972878680487821324) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 837753097467265048) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 136347495333932) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890961569) (lf 1004418176765280294) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375413) (lf 7785512980) (lf 3375413) (lf 3375413))) (node (node (lf 1319063) (lf 8265042148516679974936) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 1116992771199516724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528306159669) (lf 108859436556358) (lf 66528306159669) (lf 66528306159669)) (node (lf 3440993) (lf 97864320057394) (lf 3440993) (lf 3440993))) (node (node (lf 90068884532266470469812234) (lf 7379562406379015110684) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 9150666026733141884986) (lf 50033618214931) (lf 50033618214931)) (node (lf 114852675792889672658288700) (lf 97863514603528) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 1134992876326117404) (lf 990900776652734534) (lf 1134992876326117404) (lf 1134992876326117404)))) (node (node (node (lf 1206988891270258698) (lf 1134986279256490000) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737953558569) (lf 963875879145439272) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 122608834625544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490065) (lf 7785185292) (lf 3490065) (lf 3490065))) (node (node (lf 101165808427158) (lf 963853888912719896) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723570810909) (lf 963875879145439276) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 1004406082942500914) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 828753598686363686) (lf 3473729) (lf 3473729))) (node (node (lf 4362346525) (lf 9298140881439586730008) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 981894675969933364) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 118754504335448) (lf 7986667575) (lf 7986667575)) (node (lf 3342701) (lf 101162318069816) (lf 3342701) (lf 3342701))) (node (node (lf 11142328850567594852366) (lf 9150512887853136592924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003847) (lf 9150566950839874437184) (lf 65426781003847) (lf 65426781003847)) (node (lf 1007727) (lf 990895278289027080) (lf 1007727) (lf 1007727)) (lf 1080973869248479267))) (node (node (node (lf 10035172900632860393480) (lf 8855337954478412857360) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 106115288719513) (lf 1080977167783411752) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353243) (lf 122609640030220) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 93465468026900) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 837753097467363352) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 981902372551442476) (lf 1564859) (lf 1564859)) (node (lf 1639371844329750572) (lf 122607895478328) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3457353) (lf 801734199945347114) (lf 3457353) (lf 3457353))) (node (node (lf 15100813457) (lf 1008892084880736284) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 1080983764853276724) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950812216) (lf 4563501064) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3408249) (lf 891816085010546748) (lf 3408249) (lf 3408249))) (node (node (lf 16107552912) (lf 100059182366760) (lf 16107552912) (lf 16107552912)) (node (lf 1777753) (lf 9298122893429356281928) (lf 1777753) (lf 1777753)) (node (lf 9445859000902036996286) (lf 118754504278024) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 9150269686876188377104)))) (node (node (node (node (lf 2617319431) (lf 963849490866176016) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299797) (lf 102258474123304) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441666201) (lf 9150566962934502342742) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248952513) (lf 828755793682972684) (lf 17248952513) (lf 17248952513))) (node (node (lf 1677910035) (lf 7379400274593406222360) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393259) (lf 963865983540641836) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 7248535572) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 6979878932) (lf 3391789) (lf 3391789))) (node (node (lf 270363) (lf 8855274908481676066840) (lf 270363) (lf 270363)) (node (lf 178125716103234) (lf 7600959373956556062766) (lf 178125716103234) (lf 178125716103234)) (node (lf 13577380161132323242088) (lf 7248535620) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277145) (lf 828760192534904882) (lf 3277145) (lf 3277145))) (node (node (lf 57727112241161) (lf 864776894657495068) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174932113) (lf 9150512902146787754038) (lf 16174932113) (lf 16174932113)) (node (lf 16846119099) (lf 990883183660941320) (lf 16846119099) (lf 16846119099)) (node (lf 3506559) (lf 108858899480644) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2885787659) (lf 783705503489703952) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 1116992771199516712) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 122607895044152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 101162854842380) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 963853888912687128) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 963870381587218476) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 105014501474342) (lf 942187) (lf 942187)) (node (lf 3408183) (lf 765703203366191142) (lf 3408183) (lf 3408183))) (node (node (lf 1269911) (lf 7896134288639582126104) (lf 1269911) (lf 1269911)) (node (lf 13826064583) (lf 1008908577555300404) (lf 13826064583) (lf 13826064583)) (node (lf 1675405039932162100) (lf 990902975072010314) (lf 1675405039932162100) (lf 1675405039932162100)) (node (lf 3539297) (lf 97863783481394) (lf 3539297) (lf 3539297))) (node (node (lf 1425579) (lf 8855301932278463594524) (lf 1425579) (lf 1425579)) (node (lf 12470512453668770955282) (lf 8043681241621995257920) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141304224522429) (lf 891813885987192840) (lf 141304224522429) (lf 141304224522429)) (node (lf 131948911853603) (lf 118755041280088) (lf 131948911853603) (lf 131948911853603)))) (node (node (node (lf 3154255887) (lf 7379535378184181071888) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136297) (lf 1116998268757737512) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 120952655151112) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293461) (lf 120953259130892) (lf 3293461) (lf 3293461))) (node (node (lf 972878685320454294) (lf 1116976278525018136) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 139100906021021) (lf 1135012667535654956) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044872) (lf 122607492825138) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178821) (lf 846767996659007526) (lf 3178821) (lf 3178821))) (node (node (lf 6509830169) (lf 9150666008041444212760) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 1135017065582231604) (lf 14564270279) (lf 14564270279)) (node (lf 16577650871) (lf 120953527591004) (lf 16577650871) (lf 16577650871)) (node (lf 3408241) (lf 891813889074315320) (lf 3408241) (lf 3408241))) (node (node (lf 16040452267) (lf 9150548916650155622428) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 9150666030031676768320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138689183988937637950) (lf 108856349327368) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 684626310882066448))) (node (node (node (lf 1224996691971768328) (lf 9298086833846011674640) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 105565532897432) (lf 1080981565829988392) (lf 105565532897432) (lf 105565532897432)) (node (lf 139103053766813) (lf 14966161420) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440927) (lf 972875381952888852) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 963853888912785432) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 1135024762163740716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211051) (lf 1004413780195098684) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 8117396148228301717546) (lf 3260747) (lf 3260747))) (node (node (lf 352291) (lf 783712100156801052) (lf 352291) (lf 352291)) (node (lf 12322920488879339946054) (lf 1117015860944044084) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905775325369) (lf 6979420168) (lf 136905775325369) (lf 136905775325369)) (node (lf 3506553) (lf 103361341325372) (lf 3506553) (lf 3506553))) (node (node (lf 32439284441139) (lf 113254932512808) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882121) (lf 9298140907827865796680) (lf 66526426882121) (lf 66526426882121)) (node (lf 8658067553) (lf 7248609288) (lf 8658067553) (lf 8658067553)) (lf 6420169578360718196752)))) (node (node (node (node (lf 13745036271623) (lf 1116971880478474256) (lf 13745036271623) (lf 13745036271623)) (node (lf 1499191) (lf 117653515960360) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 9298239994716249522262) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 828760191729549324) (lf 3195139) (lf 3195139))) (node (node (lf 3691175955) (lf 8264843990133075312664) (lf 3691175955) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 102258474123308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 860285396503117862) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 108859436351508) (lf 3408175) (lf 3408175))) (node (node (lf 778273) (lf 7896071238244798824472) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 9298059828740921819182) (lf 1630279) (lf 1630279)) (node (lf 1657395039200706664) (lf 909835982755938374) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490139) (lf 828760195756130354) (lf 3490139) (lf 3490139))) (node (node (lf 1333122667058085896) (lf 1008892084880834588) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1974497) (lf 8855301948771138011194) (lf 1974497) (lf 1974497)) (node (lf 68727732084829) (lf 93463052107784) (lf 68727732084829) (lf 68727732084829)) (node (lf 1080947480969371672) (lf 118754235842628) (lf 1080947480969371672) (lf 1080947480969371672)))) (node (node (node (lf 2885902347) (lf 864770297587728400) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651925142) (lf 927843783054671912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139035) (lf 14965374984) (lf 138003542139035) (lf 138003542139035)) (node (lf 3244301) (lf 103361072824332) (lf 3244301) (lf 3244301))) (node (node (lf 84626873552489231146975240) (lf 1116976278524985368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738221977645) (lf 864793387331960876) (lf 35738221977645) (lf 35738221977645)) (node (lf 7986815079) (lf 1004406082405629994) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 801732000922091558) (lf 3391803) (lf 3391803))) (node (node (lf 1237135) (lf 9298086838244058185752) (lf 1237135) (lf 1237135)) (node (lf 48933166964805) (lf 900825483422728244) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147507) (lf 122609103437898) (lf 8121147507) (lf 8121147507)) (node (lf 3309923) (lf 7969840217733447778360) (lf 3309923) (lf 3309923))) (node (node (lf 59926403964941) (lf 7896107269240841109532) (lf 59926403964941) (lf 59926403964941)) (node (lf 14765719762) (lf 9298059838636526469184) (lf 14765719762) (lf 14765719762)) (node (lf 1153060609606779068) (lf 101162049536008) (lf 1153060609606779068) (lf 1153060609606779068)) (node (lf 123151745187875) (lf 7785513064) (lf 123151745187875) (lf 123151745187875)))) (node (node (node (lf 5301985295) (lf 7379562399781945344016) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023605) (lf 981894675969933352) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567305453124927516) (lf 7785406472) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3424537) (lf 828753594659684372) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 6862972505321892069400) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 1080973869248479276) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742795) (lf 1004411580903374904) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 91266713419814) (lf 3293509) (lf 3293509))) (node (node (lf 10805813401) (lf 85765396955164) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519692063694914) (lf 1117005965339246644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528440295513) (lf 14966227048) (lf 66528440295513) (lf 66528440295513)) (node (lf 3506545) (lf 972878681830260792) (lf 3506545) (lf 3506545))) (node (node (lf 131403384971431) (lf 8855446047466539712540) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 8265069196502723313736) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105567) (lf 7248314376) (lf 2105567) (lf 2105567)) (lf 6862873421732043227152))) (node (node (node (lf 1812111379) (lf 8855446040869469945872) (lf 1812111379) (lf 1812111379)) (node (lf 1116998273120780440) (lf 1080983764853276712) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980386013) (lf 122606686879764) (lf 16980386013) (lf 16980386013)) (node (lf 3162407) (lf 846777889042399252) (lf 3162407) (lf 3162407))) (node (node (lf 85835946946058649289785356) (lf 1116976278525083672) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 1135026961187029036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960527) (lf 122608163848252) (lf 7449960527) (lf 7449960527)) (node (lf 3440975) (lf 846770192997908522) (lf 3440975) (lf 3440975))) (node (node (lf 56628540137479) (lf 864776894657429532) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893198023) (lf 1135043453861691444) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315055288) (lf 101158828015624) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 3375485) (lf 909830485801779260) (lf 3375485) (lf 3375485))) (node (node (lf 12483739827) (lf 131948911886376) (lf 12483739827) (lf 12483739827)) (node (lf 53332287234073) (lf 9150666034429723279432) (lf 53332287234073) (lf 53332287234073)) (node (lf 8658034753) (lf 101158828015628) (lf 8658034753) (lf 8658034753)) (lf 7379400270195359711248)))) (node (node (node (node (lf 40133852274697) (lf 837748699420786704) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407855654) (lf 136347495333928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622395033) (lf 9150666044325327929434) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 97864319909900) (lf 3260675) (lf 3260675))) (node (node (lf 14429659287) (lf 83565836828696) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 117653515960364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 91265841004582) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162419) (lf 118755041148948) (lf 3162419) (lf 3162419))) (node (node (lf 516119) (lf 9298023787849274884120) (lf 516119) (lf 516119)) (node (lf 47834057990151) (lf 864791188308672564) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 108858631249990) (lf 7852679219) (lf 7852679219)) (node (lf 3293533) (lf 846774593460338738) (lf 3293533) (lf 3293533))) (node (node (lf 32438747504683) (lf 7084369465202851627036) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101141137) (lf 8265042167208377647162) (lf 15101141137) (lf 15101141137)) (node (lf 68727329366077) (lf 93465736462344) (lf 68727329366077) (lf 68727329366077)) (node (lf 85764860043292) (lf 7248609348) (lf 85764860043292) (lf 85764860043292)))) (node (node (node (lf 24740957888523) (lf 981863889644191760) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953558581) (lf 1080966172666970152) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407790235) (lf 103358321360904) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 118753161936908) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107210760) (lf 819738698689380376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311917) (lf 1116994970222805036) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 122606955855914) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7969822193439333613606) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 9150548914451132366872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166964745) (lf 1116998268757737524) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986896983) (lf 122609640243282) (lf 7986896983) (lf 7986896983)) (node (lf 3309929) (lf 891813885987291192) (lf 3309929) (lf 3309929))) (node (node (lf 1351139265865949196) (lf 9150485866255372320796) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1802456) (lf 8265105220901695832128) (lf 1802456) (lf 1802456)) (node (lf 1056887) (lf 891816085010481160) (lf 1056887) (lf 1056887)) (lf 138546787024931))) (node (node (node (lf 1187857) (lf 9298023783451228373008) (lf 1187857) (lf 1187857)) (node (lf 35737953443865) (lf 1135017065582231592) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305051) (lf 122608163454988) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 801734195516096532) (lf 3375389) (lf 3375389))) (node (node (lf 12550643867) (lf 8264925054926368129048) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1008919572671741996) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 1004421476508172344) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 91267250618406) (lf 3293511) (lf 3293511))) (node (node (lf 10805780625) (lf 900805692213231644) (lf 10805780625) (lf 10805780625)) (node (lf 14698537163) (lf 1080981565829988404) (lf 14698537163) (lf 14698537163)) (node (lf 66528305946681) (lf 91262015340552) (lf 66528305946681) (lf 66528305946681)) (node (lf 3309941) (lf 990893080876646456) (lf 3309941) (lf 3309941))) (node (node (lf 16174817455) (lf 9298239962830412316700) (lf 16174817455) (lf 16174817455)) (node (lf 8191327264458147414166) (lf 8043744296414825070664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056415) (lf 108858631045128) (lf 2056415) (lf 2056415)) (lf 7895891089861657165840))) (node (node (node (lf 15944596496403) (lf 9298275985030361579536) (lf 15944596496403) (lf 15944596496403)) (node (lf 67623924949035) (lf 1117015860944044072) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810589) (lf 122607894986772) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 101162317971476) (lf 3326247) (lf 3326247))) (node (node (lf 121508719730843) (lf 7379517368183718068248) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559293) (lf 1117024657037197356) (lf 17248559293) (lf 17248559293)) (node (lf 16175194319) (lf 111057050353732) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 891806189405896746) (lf 3162451) (lf 3162451))) (node (node (lf 88859811120685952352403462) (lf 981870486713892892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1843407) (lf 8265006136212335362102) (lf 1843407) (lf 1843407)) (node (lf 2056315) (lf 118753161543688) (lf 2056315) (lf 2056315)) (node (lf 3473789) (lf 972880881390387260) (lf 3473789) (lf 3473789))) (node (node (lf 31339638579221) (lf 837765192095219752) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691900403601495359512) (lf 9298122896727891165262) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249050873) (lf 7784792076) (lf 17249050873) (lf 17249050873)) (lf 8855139796094808195088))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 864770297587630096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 33538930286613) (lf 1116988373152940072) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930391) (lf 9298239990318203011150) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018081) (lf 91266444738572) (lf 17249018081) (lf 17249018081))) (node (node (lf 1243022086335799314) (lf 6715317487938654404632) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 103916399648923) (lf 95661001654316) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 122609640030228) (lf 778331) (lf 778331)) (node (lf 3244331) (lf 103361341259796) (lf 3244331) (lf 3244331))) (node (node (lf 990895282853224602) (lf 7379535382582227583000) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 581699) (lf 981880382318608430) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 6980100164) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473751) (lf 972870985248866346) (lf 3473751) (lf 3473751))) (node (node (lf 12215238823) (lf 7895990175650529263644) (lf 12215238823) (lf 12215238823)) (node (lf 13893181585) (lf 8855337975369133785142) (lf 13893181585) (lf 13893181585)) (node (lf 8255135803) (lf 765703198936973320) (lf 8255135803) (lf 8255135803)) (node (lf 3408255) (lf 972886377069330500) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205152083657170950) (lf 1080943082922672144) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 135802102669491) (lf 981884780365135912) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 9298276037806919712880) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 990893079265738764) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 864774695634141208) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723839311931) (lf 138546787024940) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272225) (lf 1004423674323501094) (lf 15101272225) (lf 15101272225)) (node (lf 3391797) (lf 6789167522324991524902) (lf 3391797) (lf 3391797))) (node (node (lf 1319055) (lf 8855337958876459368472) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 864793387331960884) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727329415221) (lf 122608835002438) (lf 68727329415221) (lf 68727329415221)) (node (lf 3473761) (lf 891810590539431986) (lf 3473761) (lf 3473761))) (node (node (lf 90068884532267569981440010) (lf 7600923335263932383260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63228026183699) (lf 9298239979323086733370) (lf 63228026183699) (lf 63228026183699)) (node (lf 114852675792889672121417788) (lf 97864319909896) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 2953117731) (lf 108858899759174) (lf 2953117731) (lf 2953117731)))) (node (node (node (lf 1171471) (lf 7084369458605781860368) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 981890277923356712) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 122609103093768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522833) (lf 108858631045132) (lf 3522833) (lf 3522833))) (node (node (lf 118757994471574) (lf 981868287690637336) (lf 118757994471574) (lf 118757994471574)) (node (lf 68723570745373) (lf 1008911876090232876) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642281) (lf 1004411580500721714) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 846767993974652966) (lf 3506497) (lf 3506497))) (node (node (lf 6509830173) (lf 8855446045267516456984) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745161) (lf 1008916274136809524) (lf 57730333745161) (lf 57730333745161)) (node (lf 113038991888536552793096246) (lf 122610042962008) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3211631) (lf 101162854940728) (lf 3211631) (lf 3211631))) (node (node (lf 11142328850567594819598) (lf 9298086840443081441308) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 8855446067257749012544) (lf 47834326425623) (lf 47834326425623)) (node (lf 974959) (lf 103361072824328) (lf 974959) (lf 974959)) (lf 1080973869248479299))) (node (node (node (lf 1224988445433233416) (lf 9150485859658302554128) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 1117005965339246632) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 120952655151116) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 93466273333268) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 864774695634239512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 1008923970718318636) (lf 1564855) (lf 1564855)) (node (lf 1639378441399517228) (lf 103360468910140) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3490121) (lf 6936804527508742930474) (lf 3490121) (lf 3490121))) (node (node (lf 15101075617) (lf 1080949679992406044) (lf 15101075617) (lf 15101075617)) (node (lf 61028197556295) (lf 1117012562409111604) (lf 61028197556295) (lf 61028197556295)) (node (lf 113643491687329514818043960) (lf 108856348868616) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 3424633) (lf 909830483788464188) (lf 3424633) (lf 3424633))) (node (node (lf 131954281660560) (lf 102258474057768) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332287348809) (lf 8265123239698251857992) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105473) (lf 118755041148936) (lf 2105473) (lf 2105473)) (lf 9297843639466133225488)))) (node (node (node (node (lf 4764803079) (lf 981863889644093456) (lf 4764803079) (lf 4764803079)) (node (lf 11363464596172608782356) (lf 105557411659816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 136903762043033) (lf 8855446079352376918102) (lf 136903762043033) (lf 136903762043033)) (node (lf 17248821441) (lf 972870983906312204) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677910023) (lf 7600761203478323494936) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 1080959575597105196) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 14966161428) (lf 1827035) (lf 1827035)) (node (lf 3457325) (lf 7248314388) (lf 3457325) (lf 3457325))) (node (node (lf 270359) (lf 9150422813661565763608) (lf 270359) (lf 270359)) (node (lf 178125716103234) (lf 8265042160611307880494) (lf 178125716103234) (lf 178125716103234)) (node (lf 1657386792662171752) (lf 14966161476) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359067) (lf 7969822200036403380274) (lf 3359067) (lf 3359067))) (node (node (lf 57728185999369) (lf 900805692213329948) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843401) (lf 9150593966940080570422) (lf 1843401) (lf 1843401)) (node (lf 138555311210682) (lf 91266713174024) (lf 138555311210682) (lf 138555311210682)) (node (lf 3539327) (lf 108859436351556) (lf 3539327) (lf 3539327)))) (node (node (node (lf 5033271307) (lf 7895990169053459496976) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418983) (lf 1135007169977434152) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 122608163479612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 103358656905228) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 981868287690604568) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064438813) (lf 1080963973643681836) (lf 33539064438813) (lf 33539064438813)) (node (lf 876611) (lf 122606687518758) (lf 876611) (lf 876611)) (node (lf 3424567) (lf 6789203551122010554406) (lf 3424567) (lf 3424567))) (node (node (lf 1269903) (lf 8265069170114444247064) (lf 1269903) (lf 1269903)) (node (lf 14362935495) (lf 1080966172666970164) (lf 14362935495) (lf 14362935495)) (node (lf 1675407238955417652) (lf 111057654505546) (lf 1675407238955417652) (lf 1675407238955417652)) (node (lf 3162467) (lf 97864320352306) (lf 3162467) (lf 3162467))) (node (node (lf 1523883) (lf 9150449837458353291292) (lf 1523883) (lf 1523883)) (node (lf 14698602707) (lf 8265042170506912530496) (lf 14698602707) (lf 14698602707)) (node (lf 140754468946140) (lf 909828284765110280) (lf 140754468946140) (lf 140754468946140)) (node (lf 131948912074792) (lf 118755041312856) (lf 131948912074792) (lf 131948912074792)))) (node (node (node (lf 5301739535) (lf 7600896307069098344464) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 1135012667535654952) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 6980100104) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326229) (lf 7248609292) (lf 3326229) (lf 3326229))) (node (node (lf 118759605141657) (lf 1134990677302935576) (lf 118759605141657) (lf 118759605141657)) (node (lf 139101174472861) (lf 927851479636181036) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282160193960348811304) (lf 1004406083345154104) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195205) (lf 846767997195878438) (lf 3195205) (lf 3195205))) (node (node (lf 4362346513) (lf 9298239960631389061144) (lf 4362346513) (lf 4362346513)) (node (lf 14497161414) (lf 981897974504865844) (lf 14497161414) (lf 14497161414)) (node (lf 136356019486902) (lf 7248609375) (lf 136356019486902) (lf 136356019486902)) (node (lf 3441009) (lf 7969903268128231079992) (lf 3441009) (lf 3441009))) (node (node (lf 11745419407) (lf 9298122869240100470812) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 9298239982621621616704) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105595) (lf 118753161936904) (lf 2105595) (lf 2105595)) (lf 684626311150501904))) (node (node (node (lf 1187983) (lf 8265105194513416765456) (lf 1187983) (lf 1187983)) (node (lf 136352328261814) (lf 1117010363385823272) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 7785406476) (lf 1843421) (lf 1843421)) (node (lf 3473695) (lf 97863514603540) (lf 3473695) (lf 3473695))) (node (node (lf 51129237020685) (lf 981868287690702872) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 1008926169741606956) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584211047) (lf 1004418178241675324) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 828755796904312874) (lf 3293515) (lf 3293515))) (node (node (lf 417827) (lf 85765396987932) (lf 417827) (lf 417827)) (node (lf 12322848423038629232654) (lf 1135030259721961524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 141303956054201) (lf 7247855624) (lf 141303956054201) (lf 141303956054201)) (node (lf 3539321) (lf 103361878196284) (lf 3539321) (lf 3539321))) (node (node (lf 92487031301390908245950482) (lf 117653515894824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106505241) (lf 8855446071655795523656) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658067521) (lf 7785480200) (lf 8658067521) (lf 8658067521)) (lf 702640710196887568)))) (node (node (node (node (lf 40133315338247) (lf 1134986279256391696) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339772796967) (lf 119852807651368) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 8855446081551400173658) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 846774590507466764) (lf 3219847) (lf 3219847))) (node (node (lf 5838659603) (lf 8855139800492854706200) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029098) (lf 105557411659820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800609) (lf 1004400584578973734) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440943) (lf 111058459639828) (lf 3440943) (lf 3440943))) (node (node (lf 221207) (lf 8265006119719660945432) (lf 221207) (lf 221207)) (node (lf 47834058006599) (lf 8265069182209072152622) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974511) (lf 1004418178912763974) (lf 1974511) (lf 1974511)) (node (lf 3539291) (lf 846774591044419634) (lf 3539291) (lf 3539291))) (node (node (lf 10920940896786378440712) (lf 1080949679992504348) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1843345) (lf 9150449853951027707962) (lf 1843345) (lf 1843345)) (node (lf 68727732084797) (lf 891806189405683720) (lf 68727732084797) (lf 68727732084797)) (node (lf 1116976278524944408) (lf 118754504278084) (lf 1116976278524944408) (lf 1116976278524944408)))) (node (node (node (lf 5033517067) (lf 900799095143563280) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651826838) (lf 963872580610506792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 14965440520) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260685) (lf 103361341259788) (lf 3260685) (lf 3260685))) (node (node (lf 84628054144109948558278664) (lf 1134990677302902808) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738221977629) (lf 900822184887795756) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 93464864260138) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 6936804525309719674918) (lf 3440955) (lf 3440955))) (node (node (lf 1564823) (lf 8043744270026546003992) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 927847081589604404) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147495) (lf 990907373118521426) (lf 8121147495) (lf 8121147495)) (node (lf 3342691) (lf 846777891995222072) (lf 3342691) (lf 3342691))) (node (node (lf 59927477723149) (lf 8043681221830785957916) (lf 59927477723149) (lf 59927477723149)) (node (lf 14765719762) (lf 8855365002464456196160) (lf 14765719762) (lf 14765719762)) (node (lf 139104999932092) (lf 101162317971464) (lf 139104999932092) (lf 139104999932092)) (lf 123151745310772))) (node (node (node (lf 11745239183) (lf 7896071233846752313360) (lf 11745239183) (lf 11745239183)) (node (lf 31339638497305) (lf 1008916274136809512) (lf 31339638497305) (lf 31339638497305)) (node (lf 1567320846287716380) (lf 14966226952) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3473689) (lf 846767993437601812) (lf 3473689) (lf 3473689))) (node (node (lf 6107144219) (lf 7379481339386699038744) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 1117002666804314156) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742763) (lf 1004413779926663224) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 891803992664358950) (lf 3342661) (lf 3342661))) (node (node (lf 10805813393) (lf 819740897712603164) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 1135020364117164084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926621122665) (lf 7785513055) (lf 70926621122665) (lf 70926621122665)) (node (lf 3539313) (lf 972878682367131704) (lf 3539313) (lf 3539313))) (node (node (lf 131403384938639) (lf 9150593952646429409308) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 8855365006862502707272) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105535) (lf 7785185288) (lf 2105535) (lf 2105535)) (lf 7084234350616960499728))) (node (node (node (lf 3422724115) (lf 9150593946049359642640) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261784) (lf 1117012562409111592) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101304989) (lf 122606955347988) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 101159633616916) (lf 3211559) (lf 3211559))) (node (node (lf 85837127537679366701088780) (lf 1134990677303001112) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559225) (lf 1080987063388209196) (lf 12953559225) (lf 12953559225)) (node (lf 7449927727) (lf 122608163913788) (lf 7449927727) (lf 7449927727)) (node (lf 3457359) (lf 7969840210036866383914) (lf 3457359) (lf 3457359))) (node (node (lf 88858040197222780681601030) (lf 900805692213264412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714439) (lf 7379562420672666271798) (lf 16040714439) (lf 16040714439)) (node (lf 136905708208312) (lf 103358119706632) (lf 136905708208312) (lf 136905708208312)) (node (lf 3391869) (lf 945859282820808764) (lf 3391869) (lf 3391869))) (node (node (lf 1491123) (lf 136347495268392) (lf 1491123) (lf 1491123)) (node (lf 66526963769369) (lf 9298239987019668127816) (lf 66526963769369) (lf 66526963769369)) (node (lf 8657969249) (lf 103358119706636) (lf 8657969249) (lf 8657969249)) (lf 7600761199080276983824)))) (node (node (node (node (lf 40134926016521) (lf 864770297587662864) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855638) (lf 138546787024936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930329) (lf 9298276025712291807322) (lf 136904298930329) (lf 136904298930329)) (node (lf 3285391) (lf 846777889042399244) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 783709901133512728) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 119852807651372) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 122606687125542) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195187) (lf 120953527566356) (lf 3195187) (lf 3195187))) (node (node (lf 778255) (lf 7600959361861928157208) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 900819985864507444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986896947) (lf 122608834904134) (lf 7986896947) (lf 7986896947)) (node (lf 3318163) (lf 846774593728774194) (lf 3318163) (lf 3318163))) (node (node (lf 32438613270539) (lf 7379517370382741323804) (lf 32438613270539) (lf 32438613270539)) (node (lf 1080987069697294480) (lf 8855337977568157040698) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 68727329235005) (lf 828760191729549320) (lf 68727329235005) (lf 68727329235005)) (node (lf 85766403620892) (lf 7785480260) (lf 85766403620892) (lf 85766403620892)))) (node (node (node (lf 24740957921293) (lf 1008885487811067920) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772813353) (lf 1116994970222805032) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 122608163454984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 120952453627916) (lf 3408145) (lf 3408145))) (node (node (lf 84628054252200188107194376) (lf 864774695634173976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311901) (lf 1135009369000722476) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642343) (lf 122606955954218) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 8117396146029278461990) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 9298122867041077215256) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 1135012667535654964) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986896951) (lf 122609640308818) (lf 7986896951) (lf 7986896951)) (node (lf 3178861) (lf 972878680487919672) (lf 3178861) (lf 3178861))) (node (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8855401031261475225664) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 909830483788398600) (lf 1056879) (lf 1056879)) (lf 138546787147828))) (node (node (node (lf 9346855575561) (lf 7896107262643771342864) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023593) (lf 963883575726948392) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 6375899148) (lf 139103322218715) (lf 139103322218715)) (node (lf 3391773) (lf 828755793682972692) (lf 3391773) (lf 3391773))) (node (node (lf 14698127515) (lf 8855220865286147522584) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1080977167783411756) (lf 516151) (lf 516151)) (node (lf 62129722712109) (lf 122607895380024) (lf 62129722712109) (lf 62129722712109)) (node (lf 3342663) (lf 6789203553321033809962) (lf 3342663) (lf 3342663))) (node (node (lf 12953329817) (lf 927827290380107804) (lf 12953329817) (lf 12953329817)) (node (lf 14631420107) (lf 1117010363385823284) (lf 14631420107) (lf 14631420107)) (node (lf 66527500640313) (lf 93461307031560) (lf 66527500640313) (lf 66527500640313)) (node (lf 3252619) (lf 101162318364728) (lf 3252619) (lf 3252619))) (node (node (lf 16174817425) (lf 9298275991627431346204) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061571222) (lf 8265105225299742343240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023663) (lf 108858899480584) (lf 2023663) (lf 2023663)) (lf 8043465042451602014224))) (node (node (node (lf 29139004465171) (lf 702645107438092312) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665770) (lf 1135030259721961512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353181) (lf 6375899156) (lf 16980353181) (lf 16980353181)) (node (lf 3424553) (lf 101162854842388) (lf 3424553) (lf 3424553))) (node (node (lf 121508719763613) (lf 7600878297068635340824) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526433) (lf 1135039055815114796) (lf 12953526433) (lf 12953526433)) (node (lf 16175194287) (lf 122609103093828) (lf 16175194287) (lf 16175194287)) (node (lf 3227987) (lf 93465468239914) (lf 3227987) (lf 3227987))) (node (node (lf 12215238823) (lf 1008892084880769052) (lf 12215238823) (lf 12215238823)) (node (lf 1974479) (lf 8855301946572114755638) (lf 1974479) (lf 1974479)) (node (lf 8389615731) (lf 120952453234696) (lf 8389615731) (lf 8389615731)) (node (lf 3506557) (lf 990895279094595644) (lf 3506557) (lf 3506557))) (node (node (lf 64325255864371) (lf 900815587817930792) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272279) (lf 8265123242996786741326) (lf 15101272279) (lf 15101272279)) (node (lf 17249050865) (lf 765703198936973324) (lf 17249050865) (lf 17249050865)) (lf 9150287701274697891856))))) (node (node (node (node (node (lf 1006706695) (lf 900799095143464976) (lf 1006706695) (lf 1006706695)) (node (lf 64325524332597) (lf 1135002771930857512) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709622509721) (lf 9298276019115222040654) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249018049) (lf 91266713174028) (lf 17249018049) (lf 17249018049))) (node (node (lf 1243022086335823893) (lf 6862891440528599253016) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 138001394393267) (lf 900815587817930796) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 122610311200788) (lf 778327) (lf 778327)) (node (lf 3309867) (lf 103361878130708) (lf 3309867) (lf 3309867))) (node (node (lf 120958896808090) (lf 7600896311467144855576) (lf 120958896808090) (lf 120958896808090)) (node (lf 614467) (lf 1008901980485484590) (lf 614467) (lf 614467)) (node (lf 70926084186217) (lf 14966128708) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490135) (lf 93465736970282) (lf 3490135) (lf 3490135))) (node (node (lf 31338833174537) (lf 9297942725255005323292) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079631) (lf 9150485880549023481910) (lf 16175079631) (lf 16175079631)) (node (lf 16980599003) (lf 846767993437601800) (lf 16980599003) (lf 16980599003)) (node (lf 3441023) (lf 990900775847247940) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1006739467) (lf 1116971880478507024) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 1008906378532012072) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 14965792776) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178761) (lf 101162049536012) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 900803493189976088) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064504365) (lf 864791188308672556) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397716005191840) (lf 122606687420454) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424565) (lf 6936741474914936373286) (lf 3424565) (lf 3424565))) (node (node (lf 1564833) (lf 9150485864056349065240) (lf 1564833) (lf 1564833)) (node (lf 117661570236615) (lf 900822184887795764) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727597867061) (lf 945866978798223434) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 945853785531105330) (lf 3490145) (lf 3490145))) (node (node (lf 12483674283) (lf 7896071240443822080028) (lf 12483674283) (lf 12483674283)) (node (lf 12470512453668972421186) (lf 7600959383852160712768) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 114852675792886373586534460) (lf 846777889042399240) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 4496654376) (lf 108859436630086) (lf 4496654376) (lf 4496654376)))) (node (node (node (lf 1140973579) (lf 7379517363785671557136) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023607) (lf 1008911876090232872) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 122609640030216) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 118754235842572) (lf 3178773) (lf 3178773))) (node (node (lf 972878685320454294) (lf 1008889885857513496) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 106115557187741) (lf 1080969471201902636) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129453998121) (lf 1004418177570586674) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 7969840207837843128358) (lf 3522881) (lf 3522881))) (node (node (lf 2214797329) (lf 9150593950447406153752) (lf 2214797329) (lf 2214797329)) (node (lf 12101532535098123534344) (lf 1080973869248479284) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16712130775) (lf 120953259155548) (lf 16712130775) (lf 16712130775)) (node (lf 3285391) (lf 8117459206319666413624) (lf 3285391) (lf 3285391))) (node (node (lf 11745452199) (lf 8265105201110486532124) (lf 11745452199) (lf 11745452199)) (node (lf 103366625961301253300994070) (lf 9150593972437638709312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 909407) (lf 103361341259784) (lf 909407) (lf 909407)) (lf 1117002666804314147))) (node (node (node (lf 1224996691971784716) (lf 9298059812248247402512) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136901614297241) (lf 1135020364117164072) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353243) (lf 14966128652) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 828760191729549332) (lf 3359007) (lf 3359007))) (node (node (lf 51129237069837) (lf 900803493190074392) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 1080981565829988396) (lf 1564847) (lf 1564847)) (node (lf 1639378441600868396) (lf 122608163520572) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3162443) (lf 828755794488393770) (lf 3162443) (lf 3162443))) (node (node (lf 8265006124671490523280) (lf 1116978477548240924) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 43435743043599) (lf 1135026961187029044) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445145505848) (lf 118753161478152) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3449251) (lf 972880879511175228) (lf 3449251) (lf 3449251))) (node (node (lf 16107700368) (lf 105557411594280) (lf 16107700368) (lf 16107700368)) (node (lf 66526963769431) (lf 8855419050058031251528) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658067577) (lf 120953259130888) (lf 8658067577) (lf 8658067577)) (lf 702640709391581200)))) (node (node (node (node (lf 4764917767) (lf 1008885487810969616) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950966136882) (lf 109955995041832) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101272265) (lf 9150593984532266614870) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 93465468026892) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 7895909108658213191704) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 1135002771930857516) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 14966226964) (lf 1827031) (lf 1827031)) (node (lf 3522861) (lf 7785185300) (lf 3522861) (lf 3522861))) (node (node (lf 270351) (lf 7379562404179991855128) (lf 270351) (lf 270351)) (node (lf 178125716103234) (lf 8855337970971087274030) (lf 178125716103234) (lf 178125716103234)) (node (lf 1657395039200723052) (lf 7785406532) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391835) (lf 828760194950823986) (lf 3391835) (lf 3391835))) (node (node (lf 1333096278779019272) (lf 927827290380206108) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1974473) (lf 9150666024534118629430) (lf 1974473) (lf 1974473)) (node (lf 2072701) (lf 828755793682972680) (lf 2072701) (lf 2072701)) (node (lf 1008885487810928656) (lf 111057922768964) (lf 1008885487810928656) (lf 1008885487810928656)))) (node (node (node (lf 2885804043) (lf 819734300642934800) (lf 2885804043) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 864793387331960872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 122608834625599) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 972880879511109644) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846101) (lf 1008889885857480728) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860077) (lf 1116992771199516716) (lf 68723570860077) (lf 68723570860077)) (node (lf 13060808272824844697634) (lf 828755794152849450) (lf 13060808272824844697634) (lf 13060808272824844697634)) (node (lf 3506487) (lf 6936777503711955402790) (lf 3506487) (lf 3506487))) (node (node (lf 1564827) (lf 8855364980474223640600) (lf 1564827) (lf 1564827)) (node (lf 14362984647) (lf 1116994970222805044) (lf 14362984647) (lf 14362984647)) (node (lf 1675407239156768820) (lf 122609103339594) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3195235) (lf 97864320385074) (lf 3195235) (lf 3195235))) (node (node (lf 33538124898317) (lf 9298023790048298139676) (lf 33538124898317) (lf 33538124898317)) (node (lf 14631485651) (lf 8855337980866691924032) (lf 14631485651) (lf 14631485651)) (node (lf 140754468946108) (lf 972878680487821320) (lf 140754468946108) (lf 140754468946108)) (node (lf 113254932578339) (lf 120953527664732) (lf 113254932578339) (lf 113254932578339)))) (node (node (node (lf 5301723147) (lf 8855274904083629555728) (lf 5301723147) (lf 5301723147)) (node (lf 35737953542185) (lf 927851479636181032) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 14966128648) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375385) (lf 7785512972) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 783709901536215064) (lf 1269787) (lf 1269787)) (node (lf 105565801365660) (lf 963880277192015916) (lf 105565801365660) (lf 105565801365660)) (node (lf 13282196222757367775272) (lf 101161445654584) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3227973) (lf 891803990382641190) (lf 3227973) (lf 3227973))) (node (node (lf 6509830161) (lf 9298275989428408090648) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1008919572671742004) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 14966161512) (lf 2039929) (lf 2039929)) (node (lf 3457393) (lf 909828286778523704) (lf 3457393) (lf 3457393))) (node (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 7896134315027861192776) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105591) (lf 120952453627912) (lf 2105591) (lf 2105591)) (lf 684626311687372816))) (node (node (node (lf 1319057) (lf 9150548910053085855760) (lf 1319057) (lf 1319057)) (node (lf 1116998273120780440) (lf 1135024762163740712) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980386013) (lf 14966226956) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 97863783038996) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569877) (lf 1008889885857579032) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 1080983764853276716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211023) (lf 103361072848956) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 828755797172748330) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 1117024657037197364) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140754200477912) (lf 7784726536) (lf 140754200477912) (lf 140754200477912)) (node (lf 3187075) (lf 891816087292264508) (lf 3187075) (lf 3187075))) (node (node (lf 92487031319405306755432466) (lf 119852807585832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882073) (lf 9150593976835685220424) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658034801) (lf 7785512968) (lf 8658034801) (lf 8658034801)) (lf 6862891436130552741904)))) (node (node (node (node (lf 22541666164743) (lf 79168327221264) (lf 22541666164743) (lf 22541666164743)) (node (lf 65424633258007) (lf 123151745187880) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564270233) (lf 9150593986731289870426) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 97863514603532) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 9150287705672744402968) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 109955995041836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695256) (lf 860288695038050342) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3506479) (lf 118754235842580) (lf 3506479) (lf 3506479))) (node (node (lf 221199) (lf 8855301930079440338968) (lf 221199) (lf 221199)) (node (lf 56630687899719) (lf 9150512897748741242926) (lf 56630687899719) (lf 56630687899719)) (node (lf 2105585) (lf 1004421477447696454) (lf 2105585) (lf 2105585)) (node (lf 3244381) (lf 7969840214434912895026) (lf 3244381) (lf 3244381))) (node (node (lf 1333122668064743432) (lf 1116978477548339228) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1974417) (lf 9298023806540972556346) (lf 1974417) (lf 1974417)) (node (lf 70926889558125) (lf 990885382684229640) (lf 70926889558125) (lf 70926889558125)) (node (lf 1116976278525206552) (lf 120953259130948) (lf 1116976278525206552) (lf 1116976278525206552)))) (node (node (node (lf 15944059559947) (lf 927820693310439440) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653868811560468630) (lf 981886979388424232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 101159298072584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 103361878130700) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107210772) (lf 783709901133545496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311925) (lf 1008908577555300396) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 122606955561002) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 828753595465138214) (lf 3506491) (lf 3506491))) (node (node (lf 1826967) (lf 8265105198911463276568) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 1008911876090232884) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 122609640210514) (lf 8121147479) (lf 8121147479)) (node (lf 3178857) (lf 846777892263657528) (lf 3178857) (lf 3178857))) (node (node (lf 1351112876580225036) (lf 8265042150715703230492) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1769682) (lf 9150512907644345892928) (lf 1769682) (lf 1769682)) (node (lf 140754468700348) (lf 101162854842376) (lf 140754468700348) (lf 140754468700348)) (lf 136347495333923))) (node (node (node (lf 13892968591) (lf 8265006115321614434320) (lf 13892968591) (lf 13892968591)) (node (lf 66524279119913) (lf 1080973869248479272) (lf 66524279119913) (lf 66524279119913)) (node (lf 1567320846489067548) (lf 14965440524) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3490073) (lf 91266713174036) (lf 3490073) (lf 3490073))) (node (node (lf 3959644179) (lf 7600842268271616311320) (lf 3959644179) (lf 3959644179)) (node (lf 138551351550108) (lf 1135017065582231596) (lf 138551351550108) (lf 138551351550108)) (node (lf 7449960523) (lf 1004418177973239864) (lf 7449960523) (lf 7449960523)) (node (lf 3162439) (lf 972868785957175334) (lf 3162439) (lf 3162439))) (node (node (lf 12953329821) (lf 837755296490520604) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 981902372551442484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528306077785) (lf 14966227052) (lf 66528306077785) (lf 66528306077785)) (node (lf 3178869) (lf 990893080071340088) (lf 3178869) (lf 3178869))) (node (node (lf 8781505959233624260750) (lf 9298167905236374257692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 9150512912042392404040) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 972886377069330440) (lf 2056439) (lf 2056439)) (lf 7379382255796850196496))) (node (node (node (lf 5570207763) (lf 9150666003643397701648) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1135026961187029032) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 122607492284436) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227943) (lf 990893079265738772) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663781805736280084) (lf 6863008534118911098904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197728441) (lf 1117015860944044076) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449731119) (lf 108858027065412) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 846770195413827626) (lf 3490127) (lf 3490127))) (node (node (lf 88859811084653856798556166) (lf 927827290380140572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 7600923349557583544374) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315055288) (lf 4563566600) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 3416479) (lf 972880880585080892) (lf 3416479) (lf 3416479))) (node (node (lf 1523891) (lf 138546786959400) (lf 1523891) (lf 1523891)) (node (lf 66526426767385) (lf 9298276015816687157320) (lf 66526426767385) (lf 66526426767385)) (node (lf 8657969217) (lf 118753161543692) (lf 8657969217) (lf 8657969217)) (lf 7895909104260166680592)))) (node (node (node (node (lf 40134926082057) (lf 900799095143497744) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407757334) (lf 864791188308672552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903761928345) (lf 9150666047623862812768) (lf 136903761928345) (lf 136903761928345)) (node (lf 3293443) (lf 101159633616908) (lf 3293443) (lf 3293443))) (node (node (lf 117659959230615) (lf 83566373699608) (lf 117659959230615) (lf 117659959230615)) (node (lf 35738222026805) (lf 123151745187884) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450662432) (lf 1004411579695415334) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3277107) (lf 7248609300) (lf 3277107) (lf 3277107))) (node (node (lf 86441664369572614215221262) (lf 7896107267041817853976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 1008906378532012084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7718199347) (lf 108858899685446) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 846774594265645106) (lf 3375457) (lf 3375457))) (node (node (lf 58827831877675) (lf 7084387479601361141788) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 9150485882748046737466) (lf 1728595) (lf 1728595)) (node (lf 68726792364093) (lf 846774590507466760) (lf 68726792364093) (lf 68726792364093)) (node (lf 900805692213190684) (lf 7785513028) (lf 900805692213190684) (lf 900805692213190684)))) (node (node (node (lf 1206980094371930122) (lf 1080943082922737680) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772813337) (lf 900825483422728232) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 6375899144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440913) (lf 6979878924) (lf 3440913) (lf 3440913))) (node (node (lf 119309428007063) (lf 900803493190008856) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661785629) (lf 900825483422728236) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454243881) (lf 1004403883919212594) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408193) (lf 828753597881057318) (lf 3408193) (lf 3408193))) (node (node (lf 2214830105) (lf 8265123213309972791320) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745221) (lf 927851479636181044) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798679) (lf 990910671653404760) (lf 7986798679) (lf 7986798679)) (node (lf 3244397) (lf 990893079265837112) (lf 3244397) (lf 3244397))) (node (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254343) (lf 9150548936441364922432) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056863) (lf 945859281344233480) (lf 1056863) (lf 1056863)) (lf 1008916274136809507))) (node (node (node (lf 18143082815497) (lf 8043681215233716191248) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023577) (lf 981897974504865832) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 14965833740) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440925) (lf 846770192460890132) (lf 3440925) (lf 3440925))) (node (node (lf 14698373275) (lf 9150368770466037219352) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 1117005965339246636) (lf 516143) (lf 516143)) (node (lf 68727060930605) (lf 101162318028856) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375433) (lf 6936777505910978658346) (lf 3375433) (lf 3375433))) (node (node (lf 15100813465) (lf 963856087935942684) (lf 15100813465) (lf 15100813465)) (node (lf 1810635) (lf 1135024762163740724) (lf 1810635) (lf 1810635)) (node (lf 113643749955258445950943320) (lf 101158827950088) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3277175) (lf 101162855235640) (lf 3277175) (lf 3277175))) (node (node (lf 12886327440) (lf 95660598984744) (lf 12886327440) (lf 12886327440)) (node (lf 9076798002144061472918) (lf 8855401035659521736776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023647) (lf 108859436351496) (lf 2023647) (lf 2023647)) (lf 8264825971336519286800))) (node (node (node (lf 29139004497941) (lf 702645107706527768) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 1117024657037197352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 14965833748) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 103358656905236) (lf 3457321) (lf 3457321))) (node (node (lf 103364831715482) (lf 8264961083723387158552) (lf 103364831715482) (lf 103364831715482)) (node (lf 17248559289) (lf 1135043453861691436) (lf 17248559289) (lf 17248559289)) (node (lf 16040714415) (lf 115455096930372) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 93465736675370) (lf 3277139) (lf 3277139))) (node (node (lf 12215238823) (lf 1080949679992438812) (lf 12215238823) (lf 12215238823)) (node (lf 1695889) (lf 9150449851752004452406) (lf 1695889) (lf 1695889)) (node (lf 8389615723) (lf 6979485704) (lf 8389615723) (lf 8389615723)) (node (lf 3539325) (lf 103361341620284) (lf 3539325) (lf 3539325))) (node (node (lf 33538661834773) (lf 927837185984806952) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384969) (lf 8855446074954330406990) (lf 14564384969) (lf 14564384969)) (node (lf 17249050849) (lf 828753594659684364) (lf 17249050849) (lf 17249050849)) (lf 9297861653864642740240))))))
set_option maxRecDepth 524288 in
private def p31607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1230bc6170009184e30980048c1f183c002465d828a120c24e87210eee197406980f70eea160c2d1871f0f061ac4101827ea1070dcc1ae427f85b609fa140c2db050110ae242842a8793121c1e443c7890e0f1a1e5c48707950db6244836c86d712241b5437189120dc21aac30706a90d66183835886a70c1c1a943ab86120eaa24dc4830935125e24184968933120c24c506582a2419214ac2e305293f6e2468fda9faf0b847eb503b891e40ea840c14f20453aee2fc8eba8d070564341473985b61ce230cc3050c313efe2358fbe83af0b9c0eb437789220dda21ec48d087908c61728230846b0b9411a423785ca08da14dc2e305350a4e171829287c3123c1f043df891e0f7a1eec48f07b908ce172823287b3123c1ec43db891e0f6a180c2e10601129e24584a6888b12342224441891a110221fc48d087d110e2468442a0cf099c8334fe7891e3f9a7f9c2e51fe541fe03a81ed20fb191c042507b8e46194e3b3865280c3050401e8061022e03ca83cc099018941de6ff90759d8206cc75246698cd2047a33ec7670cf941ce35787078e521c1a356c7670d5941c620b80c8a0df036c07f506d8a560c2c3adc6d30eb541ae03a830ea0d3192c3ad41d58bc6075409d506785ca152404c8232a0cb120c2fc849aa0c7103c23784a6a0c3034c07b505f828a1cac07b86658d92199207ac0f7036a03d282ac15120a941760ad80c2852b162414a449f8906127a117c2e5013208ba82dc7230ecb1d9c3b24d7da0b635f407780f11ab135f66be80eb1ad1416e6ba8d6101da370a82cc5cf0bae16b2187c303010640c41875057924e00644325055890617e424d8f3d1f750a5e1718296a0a7048409580c2a0a3135401584af03421cd4344c6bb0d11413e0948137018507b60b681eca09b054c0614fd78c020c02315c71d0c551a467eb8690a097012c0e2504982aa0b2c23f904485330b8c14c504785c6162414c504581b604127d0c5e70a4e168a317c62f1f253e3e26a84db1f1d3e4e0b5802b03453e167d08f93067a3e127fac1b31fe9410e7db834c9f430d0c19b8fa0a0830fdc5ee503f87de0fa41f68bee9c47225c3f1803d119537de6fb80b1015a37ca6fbce23015637da81ec343061d18be7e7862e9dd3363c72e80ad1dd13ee67dc903d207e2c6c12f8b22a07f09141268b3aa07b3ee447988e1048e239281dc09b07b940e6090812b01893fd626a830302d600ac7fa46d38e3a1b4a81bc121206b04ac065464b8e3a192a819c30301da0c4431490318daa193635d864ca05f0b843068165060140b630085b2a05713c416f804b038540a63ba87770e950bc62f582d902a20aec178502789e2137c28750258bda0bba811c4830bea1272323c0cd0c8d4086248848f065d1a6e0568082819b1dbc34d40c98192048c066421d85ba0872186c30d0042185630a86cc9d770b6475d501f839e060280ec2210305406e3c18690a0331c8480bc7770cb9405604d80ca9b5f14e46d750118bea120c277837120131444803cfd70de1400e08b80669fdf161c23585b2951720840ec8a8a9eab03542164f5389e214427a8c4f102e207127a6c48302a23aec24e8f3d8d8a1c9e39487269e1b0b741218ebb82a20bca6d7c2dd02e213c40e28119043d1cfe04c815d04c6032a39cc58501b209fa341c48b08e2129a084c48d05c6162c2f14107820e04840844673895e401c2724629840601d404246198976004419146158ee218a2308cf511b5e3cf41a190111e9a0c1c7a9830d0d9e186439f86cd0c2a18a436586110d0619cc269873909c23ff42818f0d1d7605a425b818b001605dc01181bd00b6078a786cf531e1a402471147399eaa36bc8088f4d1ea63cf41a18307061a1b2c308872d0d9a185439c8fef1d76166c79986831e193fbe0b484b70316400c29084ce9e1b3d4c2698181037a071c7868e231dd200b47f781a08af316242f145758af2173c2ba50138bfa16b2808c35f0775403e2c385aca01b1664272500b8dae1b2a804c1b51e653c360b5816d1dd23fc478650078e7a1dbc3965005837a0602801c30709a612ba800c30306213ffe26a81b309c53ff618684e51ff71b3c7fcc75d0e7d3fde2cd852c9fdb3fb4341461d8c3a1d642964ff583461a0c30886cb06213fce2a5809d04653fc614181f69fdf06cc7a946e78dce3fb63b786ca9fd7162c0fb4fe980ee02127f3c54b013a0f727f2c145023e126c33387830e3d19263a386489fc71b9c3b7862e9fc3024429b80bb1fbf159c7eec6570e521daa7edc58708813f4611381828cf73f4433945b7892213fc1bb45b58b6a17342db46258c4a19ea36dc71d0db53f662e585110f023f5e3c187489fab1dbc37346d78c221b5a7e9c6d71fa31dbc39b4fcf8ede1a0a7e6c2f504e93f2e04d813a8dff187437f4fc9896a0c827e3c6150e711a7e30e869e8db3185436c46ed8dce1dbc39e46758ee219d2310c6210dd91a3634687510cc13f163b786728d0b1d743424fc380d63f0639286418ea219027dfc58701ba11027dec04b00d11dce35887830ee53eee16c82f080c300f40304b7f96fe094c11d824f14552dfe7dd8b7f047a292a7ddc24104ae287a7dccfb91f76096412088f89f773ee45bf823f12313ee6129823b04a2240a7dbc32d06f20cba6ebc33506860cfc6eb430b86060c2a7dac15105dd) (ReplayFast.packedGroup 6 0xd1c1a4819320020044867c60f0d951dbe00c813f0ede059459d8f4d0d8a190c864445b91e6265c1788a1b08b62d2400f8395108211bc866cd69217300f45515051a02e194222dc8f305e2286c22d884100321dbc0b28b3b04ea096c2378db09e9b096c175445b82c61dba178ca1b16e63d3422d82f1088e41445b5844916ca037485c88f32197054c08050b98bd60a740a583f3093e1cac36390b91676055c08050af82aa0402847d0bf093d4146178844708b63d345b98159094e104c50d88f3003e0e54420814715460e4c828839306f62dbc5a984c709be013485e85128d1f195c36242f196e61a3c59d85ed154642bc5b58151211e0bc2861c315068d1a3e22d8f4d16e6286c14e82c715462cbc2c190af16d617ac3478841003a053c24e871f0e421c9435887470c821694034806b036642ce08b8280a15f42bc209868308b542be22d8f4d053a23cc857815902ae2dac59d83f320a942be4798f4d16e6286c14e90af16d617ac0a583f309361cac36390b3167642e612d86c8a1672dcc8578b6b0bd623cc0a58f4d07e6126c39286410e421d1c50d801f08b60a741638aa3165e160c2d284df16de430c0ed88411f7a2c22857c45b21720b4406d84710201116e5b98997215e42cc22d82d6a19301a4026837b16a5431e5a984c7218b13bc288445b932e3d345b98a1b08b62dac2f581452186210400e849d15461c9401e864100d5430e2f581dd03b22dbc5518b090eea430624e90bf8e4e1d4a22dd0af02ba286c4cb8f4d053a0e54420801d1546104c01e8141094e01ac31e901701f2035422d50bd9f9201a2857c9971e9a2dcc50d88f3027e007c16b90af088e113c5b58165094e0dec1ca83fd07262d4c4208b5d16de0134277831500d20dc485dc6f10c7542be7a68a1b11e6265c5b990b916d617ac09f83f309361c943a78641154604fc842884103ba0764857438b95460cc450d8dcd1ace37846eb803d098e0cac420838b16dd42e67a68165216a286c479801f09420cc46e78de7066a376485bc3fd065942d623684a6a167111c2278b6b2163057c85550af96de2c24856c4c71ea542ae20984a6a15313dc0e246818d021d52853c069214b3f2428850a380d6428632086608dff1bfc368509f8b0210aa84ed0290b49426e28181e6a133126c84bc5a5212b1d1c390508ba1023ff67e080689e9b2d247a68ffd2115424e8478fba9ffb3ff459d8b4914360a745b985ed0292096c17786c50c8605241c8884100320de46d7509185de423e362872709394226369866e9ffb3d345a48b73053a3ff41638aa3165e4224845d07111e542260ab8b732116103c5b59089211b111c224810101ba2d92845cb73071a2dac7da9089829617ac2c1849d0e421d1c2d284df071e2dba7fecb491ffa265a843c6230e3d3ff650d8aa3071a2dac2f5844f028a421c1f1849b0e421c9480b86410e9e3ff2843c145089e17ac06488f3093a1c94320874f210a21040ec81dd16121dd45b75085803200f40355079803200f46ac50638c3e19ba347c1dd0d1e41462f48b6e8d1f160c0ec81dd16122dbc0cd84df03721694347877e9ffb051414e8ffd1082412e551803d204f400c07c502586fa2d4a7fec1d903ba2c245b7877515453f0e7e190809fcb047c39a4fe180ce143c7e4c6450ea9116e22d8b649f6b111c1dd4f55882e03127a6cb4905ea09d413682d702a6105c83c4f0d864a0f7a6d7cb530f1b0134034478b889e126a35cc6b90e551e260cc828083ab0b9c0ea478782d641423c2c4831fc91e0e1818ffc861b0c0c1864781849636ba3bbc3ef1fc11dd62f490268ee30b647a6476f8916418a3b3c2df20951d7616c90248ea312147aa4729860a3f2238ec5f91e191c4e2fd85b085e70b6417941c385be070a0d1c16b034506960b581a4834305ac0d0449d8906127218ec30506390c8e1828322843f0b7410f417982d205e20bbc16902ed05d60b4817482f705a40bd41c585be07121abc30706ad086e16e821a84330b7410c427d85b609f20f7c16d03dd1b2616c8fb485df0b6417742ed85b20bb2175c2d905d50ea618483a8863f0c1418f4321860a0c821d3c309074d10b6242842c86df12241b7466b8d9219aa363c6c90d8d1ae636486b88d331b2434c468f8d921a3a340c6c90d01196636486588c8b1b24322411f8e52047a331c7290cc51bde39486f68dcb1ca438946438e52190a35dc7290dc9195e3948656800b1aec00246398d7618e2316c6bb0c59187e38e861e8e371c7438d46378e3a18da3a7c7510e9d1bd63a886f48dc71d44371467f8ea219fa353c7670d4d1c0e3b387028dc31d9c37047478eee1dd2387c7770e1d1ace3bb86b28d4b1ddc352468b8eee1a2a398c7830e61188e3c186228e1b1e0c38647018f061c02378c7830de11ac63c186b08d531e0c35445458e8e15123acc7470eb11c663a387188e171d1c38547178eba1c5a374c75d0dd118ce3ae863289f31dc427c47098ee21c22396c76f0e59183e3b7860e8df71dbc37d45cb8f12172a3afc78d0b951d163c285ca8e6b1e2c2e547338f0e172a398c7810b9515163af854489f31d1427c44af8e6212ba397c72f095d1cb639684ae8ce31cd4257466f8e6612ba08fc66f023d19b6336811e8cd719c408f46678cd6047a311c667023d001631180048c3f187c002461b8c36)) (q (ReplayFast.packedGroup 6 0x18ec320804d0de21c9424e84990b7a17e41f183f307ca0dc459d88f316ba0c4c23c809b07be175c816514396d6079c5b78841143645045b9860116ca17d40a0849d0e4a1904551803d1f86019c00e804d21c343845a451418282113c89f87250c8240945b78aa3058a436a89fc44f0bd6127289ec7250e9e190438f901b009613c47a98767031601a26d7c39316de05042fb8daf21be44ee15c8aa2a2730af48844b6583ba111c22585b30b0e2d9289bc58305013f2e2478fcaa26b17b4899cfbb0b4a44c63a386be8dc71b8c392512f83360a02896c7030795440600d80688c633f1c3184daf8d861d3c36286f70c860dec8808daea257161c879c0dd21e544a60a89092a24f423c2875125829e006c1f99123893e41ec05d511b807a446a890c6530c7d447e00d83f300d644767e0849ea237012c0cd80672056446680d863aa22f04cc061511582be129a889c2ef22231a3c05d510f80a60dc2886c4df1fc1442e22790daa213050c2279092888b162c22240d181a203da86dc145007a420486d8725022e1904033510787ca0c542a0c543012e0f2a27ac58301a60b6c22785eb028a120c38f87210d62405c3a3828104fe03dc07c85a50b4600ac26a851b00ea138c39e8fcf019a1cb40d081ed0a8213d43985105813208ca86ec4ef21b944061c6837b16922d4c27790cd809a0dc419e8510a1733eec34680668cd3405c33446658b4a0bc6332877e83bb0a7450d82f1219a2dac0ee90b9059a2cec0a890e30d8a190c1cb9104a1d703642c28280a1730bc48668b6b14360a744cb8145071e2d241cb8841003a43ac59d90e30d8a190c85c806aa1d70bc40ee8997219a2dac1c78b4914360e5c420801d028a0a7416481db15462cbc584803d01a6012c0cd806b0c76406c35890eb0385428607c90a100cd07768668b6b05e2286c14e81dd1676054487186c50c864404882d0251081440688090cd16d62dcc14e81dd16760544849844916ca037422390aea04b0e3c812510381b210b2880c1dd05ad423604c8234a0970d6c21f41dda19a2dac5b985eb05e2286c0ee8841029e412c4cb8157071e0df45a48b53003a013403486410e4a423424e50ff81ba040284bd0970939412e8668b6b029e17ac14e844f093a1c8439290170c82412a0eec1dd05e143f604880baa1cb17b47dd42f185e2079c17890cd21ca2daa221c0dd088543ee277836e85e30bec17850f9803a01a2866c2f10bca286c14e860d16760e345a4839506f621045a9814d003a433287bc0db05a143d62c0842ca1e70d6c22150db828a436a878d0d706dd0e2e2f4838b210142ce2c1877509e2066c3a4901b0d6242cc0e150c9872a21040a0801d219143be0a0837b21922d4c32184ef0ea61442876c35b0a27037c2c584428a1b144c2de850ca1d3051424e50e78286437a1c5c7210e4a1d1c3a7838aa1bf17dc7dd438b8b4a170c28742f194360a74178838b059a2cec86f8b6b0bf205447dd86c50c86439c42090e921da40965a4801d204943b61c790e8a1d7170c14050e985e20e2c16681e721cf0bc41c582cd16760a7450d90df16d60e5c872cb3b053a054450d85f91f761b0c3a78b6f218f0e441bf90c71691437e1c6839507260dec5a4884116de2d4c00e814d0bee43360268fbb00d21a3632186c488b7123c1d68fbe87170bc450d899708b62dac0a2838b0d1a111c2258b65219a210486f838f16920074872902580d2013481250e5828a0a7431e86410d161b0c8718b3b0592076c5518b2f161200f40cd81b6a1c717e47dd50df943621042c38b6b028a120c5b790df16920074263839d0bea0d6c221843d025a0eb45ae83e5093e1c8c39286e10e9e0d1c288831309d20dda86fc41721be43861bc8b52a1bf21040268aa303ce00f4164815d05ea019c597864105b6034c3368089018d435e1a78360a19b0e5c178868d088e265c22d8b6b08962d941c5814514362dbc1c88b49098e17d42c3837f21ae2d4c1f183e509de2d74288809b075a1d4c21e83db0dee0d3c189836a8d1b265c22d8b6b028a0bc414e90cd1082424c59d82c90d1a2a8c5978b6f007a034c86dd08121a3406407c468d853a0b240ed8aa3165e2c2401e80d3033603e434681b6a19b265c22d8b6b028a286c14e83911692424c59d81dd03b22dbc58484c70bea43047a950938bf2424a1c5c99708b62dac0a282f1143623cc868884100324334223844b16ca161c86d833107e62a8c1c59085084218ec32083ad0de21c9421e849f069e0d6c2de8b5321bb01341b750db85e2265c22d8b6b219a112c5b28587088e286c868884111e600640a28b49071e0de45b78b530bea013427780690c761904378872506de127c1a783e9087a0eb45ae50cd94360bc4868884111e600644cb8479219943663208068a1a323cc4cb845b16d6051450d90d107e6435e1cb837f16de2d4c26385f509de423c28850d58e9e1442869c0d301f143461c88b488f6f406424e445b8f6e116a7a6c37b07262d4c5b7804d0f7313bc18a83708f6f057c855846f05e11dbe363875488b7265c1788a1b053a23cc22d8447072a210400c876f16921edc0b28b3b04ea096c85c8d5e8f6f006409f829d0f721edc25383e3219218fc31e86410dc219f480b868b0d863d3459d82c915462cbc01e81b701a606740cd80f3161201ec0ed8b6f098e) (ReplayFast.packedGroup 6 0x80c638520b85c60b940f951db87de476a904c2b70eb9481e9038b33054a2c9a903c2ab056e2e42902c2a5012e150c0f5823b043a1d7435486bca173053485c5203931a2d2c1588b26a31b160c2d2514980a645228bfc09b018944fe08b80688e0b11242c085eb028a44fc161917e8deb053c026918d093d04160aa81048b7b013438287010dea1c7c1b885bd23c1480619f84cea3ff002c8fec0250c2a0c2a8fdc0910be247e60a591f7816e194c391849ea3eb037c2c58440a3e717ec2b951818bd646028f8c14b003645428f7c4710c0a4792346c68d05e547b6200915ea3d7034c8f4c58304fd479e2f58449093947960ac84a6a16b181485a51e38bf2478234fc14f0d3d47860a7849ea3bf150c04b821ea3bb113c07c51db812214dc1e451d98d5a1ad28ebc6b30e8919961588664a3ab1c8c39287650e9e159c2e28508a3a713bc28751d19b6a02b473d50d1828a035422590d1093545ae0a2916aa37b09348de5041849a023c29c821ea07f40fc7ae855b1f6540fe2ab855d1ec1303e607894712460fac49b4c0fa07e410460751c195ee2b441fb88c697c347045f051cf87e60fc444b4af3a39e2bcc2258982a39f1124227897aa39b130c54150c5898a43128e0c3f32381472e26f85a6a39302741f051238296448a8e3c449113147162c09096a387052c05d4be1a3862f841fa891ea3870f9c1f48926a3830fc41f2893aa37f14dc2b151bd811e46d28ddc94f07ce24f28dcc4c7068d46de82281aca36b17c40a583f5224546ce17180db0275458600d91609eab054c8bd8f54a36311ec08051af8eb614a28bbc09722ed46b689d830aa1c7054487151ab8d620a02881c585220544ae233912aa2d7034c2c2844b050245ac07c4b658e622d92813c1410c86198c81351a986ba0d828d3c04d0282469689f91a39f82019a30dc5f5029e186a8d0c0970a86047c357821ca33f19b403340a5829e120c034863b0c82188c39280a5093d46761d683dca147428c079519b89060fa40489087093d46660058178a32f006c05d519580fe04fc07b5193828a44fa8c8c5810b49463e8b580f6a31b0dbc8c5c6f50e4946260f58738a30f07ac13f5185813a0f7a8c1c09b07bd460624d917fa12a168a8bec3af0771425e2f590969e3307c40f58f18a2f711ec09590caa2f3046403451778a8608728aec4ef0c76190c378875322b9414682880f29fc317a40a084df007a3f82896d12d0de545d633586f8a24344840595173a17601a28b8c40307bd45be17880f8a2db1184876516b8cc61ada332c0d30b06199407c438b89be0e2a32ec44f0cb945a604d8f0ca2cf0b6c358862304fe02240f48232a2cb3f1c3975163826608d28afc3ad1fcd456e33e8194a2a701048a5c6390da91a1e30f868681a301f4068513b899e44de7e386cca1cb425424d50c78572265a5b7d01701f12dae04c80c696bb11c48224b5381ba117c0824b4987d2024424f83c716771c0c3914b2f83320a62591cfc11b5d2c2638787209547051c50dc01900d1265e7dd80f91083198c362469f809a019a30dc4ef009a3f82088c7010e3e127a046c841072e21041ca81108117023404581ed0d3e186a479c0d3132d07762788f510d22143a088cb6b16de0774087811102a2052c59d88f310820dfc5a984ef07222d242fa81d91612286c26390c720221d2418a901b16ba3d440e2809b164605bc131915283bb07745b54997856244da0eec84106fe2d4c5b785f503ba43940298b092276265c0aa81d914362cec55190c722961d5482286c7165e0a84871513b90820dfc5a990e500a62c245b785f503b2286c59d8aa3218e0ae43aa86c721c54396420837f16a60e445a48b6f03ba457c89d815522b62cec8718aa3229643928b0c08f017544ee5b7884107222d241bf8b5322be265c8ad8b3b2276438a8afc4ef0bea1b1436187270dee1d3c24f915d86e20ce4288515b90820e445a485f503b2286c58490c705be1d4c3a487272036127c7a883e307e62c8c39f88f2a2b30374082422b827608ac0eb466d8c8219b2870c16f04692d963a4850e90832d9442081dd08ea041a812c4c7003a429a5b9d12100d12106870884116d6053c5b2838f16922dcc58481db1676286c2fc90250c821c94361849f0e3a0bcc1f183f3164608e4479809922ab054c0634b73908243841be8b53009a0e3c5a48aa30a2e2dac0a78b6503ba45548ad85eb16e611fc2d9858914362cbc8ac9024a2b7053c0ee849d088e041a8acc63b0336455e80d9146a2ab13dc026871f0e4a406c3788641228e0dc4033806903660cf40d78f7ea2a7152c11a50e196d643845b2844703ba041a8a8c49f20f602f20ddc68b0375453e373830aa1c32a8c5b7884121021c943a785f516ca077450d90e109be2dcc8a6c47f0b694386287850d09de131c870514389e2012c38f8725203619043a7902b2286019a3a1c6390e85452e223847f21260aec5b9514989ee0dba8a3c4f7038545160ab9044a28706cc28751418d8a43be393849ea1cb41141508b2ea1930eb422085d707b93d3615e90e489eb0ac427a4daf8096019a5b2c841132e286c5b28393071a36bc5b78b491676131c00e860d02ca4324877863b0bd21bc45b98f4d08e62d741fe84a696cb265c50d8841028207745b5914116e6450c1c7837d0a2e40945a48b5316ca))) (q (q (ReplayFast.packedGroup 6 0x124423c847b13ae27143d1814b0be2126c027908686d3111c028851920021b2c37d807707520fbc29b80910da21d6436a864d1faa30c42408fe90a5a04fc2c085e706d2159c0558c4e86d303543b587610dca047c398875100620da426b83568dcf1b9c3e3c9cd1a6d1b9e6a990010d961bec28c83ab00ee3222213c2610eed01462ed8d2f1a9e134c68380511a92273469b84252492354c28c83ab00060d641e2c6e7200101462ed8d2f00a200b4633405192861b543268c89084e176c6978d4f09a61b2c7ea8359139a34dc1d1808108520d5c223830700a230c424583b707c6105c20c8c4f19ba34741e28315001a0d9c00287bf0f8e17c43c24cdd891e12441944943a002341a30ec61d0da124d60d9900c8e2b492c36a47118b3e03c44c145db891a12441ae4051884e122c2ed84471286163c8ab8d41076201446448d071a6e354c03b851920021b2c36a86fb0c9a0eac04185810412080c66e91af0ea21c4438a870d1a9e319c35686c70e3e165c07491772412126c47f891504ca24d28d7c5db22ae350402883b11a6e354c28c8c8900ee341c80086cb0df60eac06a89430b023f542138c31091e12042488c671a9e03a42cb925306ca34741e1c34b06510d961e283c306ce0d947f2515787c626164e683b680a30ec46448d071a6e400403b91d6809f013c028860e9287122c2ed8479129211ec44c8145091a250c64484270ba6177c6a989850a9e15bc1d88d071a6e40041d091ae930b122c4a485db088e109c247894f237614dc2f88d410936261439182090eca159a4c2c3b11a6e01dc28c8984a0d31d1c2d045db82523524245848d0bb6224409881008bb7176c2e985ac939b123c24683ae934f0a0c1674985810624f6834852c926b25244778527128d22464488935127e113c4a14935889611344a448eb84ae21f2213c48b091e12342138cdd24de24d449b89851a92112c224888f127a176c2e9848f0bbe15c42d8893b059a23ac1298912930b49bc2138cdd0ba6122c24785df1a0e26141d88c891a6e354c2b8807704121084198830e930b123c937842719ba174c2ef8d410aee24ec2ad8d5290ab273402184df139120b6269830306221b2c7ea802d06b2494c3678ff90daa18e42478503072e483c27081b3036a49c4894882d007e269c0a7804d03b6479c4c291570e3d20b60a2803d23ce215438f81db203620b48a3c053228d49c6245848f138e00f4436526f884e413a678c14515561272213c4270a06353c678926d891a12448d44cf186be11e423d8d2f1a0e319c90781b519e249ae17a82d6a3af40c404047098e121b3265dc5f709de0534571d0d505e52b662fa9081155742fc2884a8b8b0a475c8c4491f821a127a213c91f047230c4245848f090212342488cbb15ce2b945718ad90bea13bc288874d0ea61d243aa86ad0e4e1bdc80d86c71d762b0c131826913da2aac57485390f021cc4545804d2102109c1b74cbb9a9e319c2478491036a06cc6788cbb05ea079c0f0805b0722071c6838c4f194e0ca40058d1d066e0c32495c5f705d9247e11c848b091e124449589371186247c49c84ef0bea14443aa86c71d76244c17a8cf11a9e06d4633491f891e22ac1c78397123e1f6c00e8c4ea1ab4354361526980b60e72898c1510bf2160422482b7241244c42d1526787d60fc4534473b8e761b4c1855265891e123403b83af18c5169e2f585a6a4c714dc04885f304be0bcc36086530e061d9405d83cb067a159a930c58b01be0a62899c5ed0b0244ca907c4d32459471e82d8562912322448e38892a26f180c2bb45798bfa15e2323c0750a36080c041864703dd21be89b84cc8c93483c43746358c9218d292fc20b01d63fa292ec5870879496e2c784e6a4b300b40205257818202fc09d5253805a494a92ac4b5067a0034190525389a60d5a928c4d503663e4a927c5890b5d19c625b91988c4b1894338524d896a0cf426746138cea184a925c64d010547262a591c8a4931bfc800524787ee2752922cf4d2487188c35e49978286265a920c2a5152948fe363876ca47b17cc2b1923b8eda1b1c17952398be60bca91bc085246b19243689000a467189436a523181560d0c187522f89aa138a916d0011ff6138a7fbc5191fed403626a900ca43b12d426645d5a43a175230ac30b0c2a008a915c6db0cdd48a6365830aa44f063436a86cd0c5a3f1c012824d099d489604891bf24473f7405b45e18bc22822910c41904d5487e2ac808ca43b0b94173817ca43700340558024a43300ac0205165a2ca133a90bc4d50e59485626d8356a1df43bc3574c97992e41a434d521380ee14641d44c978406325a907c3ef07ea21b2437c86f0fc60fa443a4c978a36325a420c84101ed482e0588024863b12d418e4cab805a010a64bc5570a551a6634c875e992700ac0214c7184f213547c94757867a12d400683228d43147c03c83a88c972c744738245166517569058c930baa0b941708cab18e2483c9098b1b0a3607b435080cd0c961d5c041852b0142097c1358c96a427482c1018c92a423146c295520f85c60b9403a81f1192541ce83983caa41b10642b945e18bc2090c12488e48bc3227c1228a0c8bab48342ea82e50bc20b84907826b083215ba907d20d0baa17842b8520da41a0b94170808d04da325c123824b141948369058c931956) (ReplayFast.packedGroup 6 0x48c62f8814b07ea127a913c25113cd489646383e71185485e12c89e0a4030fd41f78ae4a3ef232c57b83e915d11b6e1f991228c3319e436d8618a1fb0fbc87e51af82a246ba8f8c375065547be20391828dbf0c5486183cb0e021b7a371c6e3093d0a2614481aca37705248dd51eb88261a0a8eec3f1117d472e03f91f6a38b0c541e551bb87ea46ba7c5c33d06863e2a832d0651e7a1b228d7c5f922821b22294c4110a5146862ac8faca337149c7b0518587e2250e4a1849ea2eb14e42b35161a0b6127a8abc5090ace45463b2874ca2971c9488fc74f0a112af688f82b7053e2af288fcab305562b2a88ec34300160d9c3138022a217055407f50f38122448a866c1bd06cd07be28d807503dd21be437830aa18f109485ad23306cd42ce52682c512b1424e03a81eca10f104485a508587de4892839c487234140f60a59150a043052c8cd500d828e447a7fbc14121091e1e0d98786994b0fcc6524fc387d6498a7dfc20b1fed3d4622491c49e9b0fcc8f84ed58bd2472a6a9c14523b9353e0a391609a930abc859465d8556197262cc44b18b104461f381108af30b8c2bc4c71836231c26a2c4790b593506162910a9a6f053c8494d2f85be3d420d0c1b30341348615c90e68ce3062c3384d1d856247aa68bc1431e992d4e0ac8b529a2b11a487946c98bf21b22683c41123dd329e2468fbe895312a465341a1805613540d04cc58a964612656c4651959087629c821c997312748c58370995b0eb406e84409953054c0624ca5803e09248e14ca38256048c080436d809a0db2650c4b702ed327e1a183371da932660a480b6992b050c0a681490f911cce1f387328dfb1c5c37e4c9189de013436286c30c861bdc3a790cd00d132360a285f9218d1dc62fc8770990b137c2f4850e9907013427783709903059430684a698ff17442ec85ac98eb17ec2b74c7382ae0c0256cc4ef15b1316606a87a09887051407b4c2f829e479a3d0c14501f11cce2f891be8dd3176c69941ed8a3607b2088c5f1029604448ed4617866a0c2a2aac7010ec1147e2f890d08953003c65489cd19460c8c64e833506161b2c3748ca5195a14642ed8ca10daa1934182821b09a630a43968c9102da325423c847b18b2497c64c828305a90f0e22383c289030c4c1a643c387c60eea191c491091e0cbc2aa8303188640f43658343001e0f0c10d8c9f0c2e273463a83b70a320f8c28f848109520c3c1048c57044205f41918c29038e32e2254cc9f18860d0c00780a10156315c110827104d6153c836820b05ea12a228fc303207a1b2c37d80cd0686080c918830f0146147a374c48f091a111c8be4323891e124419146e7859616c22aac48f09221ba228fc51f03da0ea48ef854320e512a6247849119050f0e247848d1901086e00784b5096e185c1e1821b04061204810901d193d1206247849118fd0f0e25a8c570c2e086c104800e84371e8425a8617096a086c1a18c428437003c25a84b7190a1b9c63984b3096212a4247849120da1554260821b0786327a10dc30b0da21d64296906d047230bc247848109220cbc64687330d5a33a4662821b04422822674c30b0d96033403a81ed20820c3a646c48d0b022852617c48f09220cbc6174c85896a185c3d0855709520cfc8364c83865e33a2640c077075e31d263fc32f198931ce25a8c57139a310c0078c7500ee31ca63ac48f09220cbc68a4c73a4621e82621c48f09220cbc6214c57891e12441978cd28c4f3f143134c358c5a1b72618c14f1f8530a60b59216926b02dc34782ee801f315c2ed800e90ab0ebc1db482d867e1cec9004311860624d47fd83108a571464295479f8daa18e490c466da00210a68a58042884b0d0c1854367896e002c0c5817686470cbc69040f58686489a020d14b0615003e2128c83190231fc223847908f627346428031066a0c2c3658fd5005a323426983590852341c36b86d50c5a18e4929836701ea1b3c7fc8307185201040078c3102d205ac6398c75038e078c281838f09c600f43cf400f80620cd418586cb1faa494c1b386d50c721b5c016848f09020c8c416800d001e21540a0866d00d1010636b8c290902010207acc290902016c020c041007e035461a800d00420c8c09f80910cd203d2643c2f503cd0e9630783a50e593206248848f190110966418c8718fe40043658fd5005a10941ac84d319191096247848d084a0ebc6424d07891e124425a8c81865e320266ec9bb08962fba644cc890ab2155c66d4c899a8a15746714c67a2ea0dba618c3a30636183a4e0c04d029e1f1e88e80688f47006401f47a1891e124425a86e9865e33e2373c48f09220cbc68b4617891e12441978d248a5310541ce43698366324c8a59000806300c468340518c2e1ba492940319aa6014480086d10eb21b9c3e3839f0a32322403b83690a5214ac104807f07721e8401883e3076d1e862cb8d4e8063400436586fb07521b542238581060611ec3d185db1a5e319c6a08051012218e4618848b09021244018802d0f4227544e0860f082a0c6c66e8d1c8f4710a42ed8d2e8063052c24d87230e3e194c3868623017610b4018805d007d0da60288d530f8e146480086cb0df6322403b83a901220e7c373830318620fbc1dc83690a4e01fc2ed8d2f08521e8a627c14b0be2126c4a1d05b0acd1e8e223848b0902)) (q (ReplayFast.packedGroup 6 0x17dc179535d85720baa9add2ad217f42fc2865359a2823aea722c3371c894d5e2fa9126a6ab0fd41fb8baca6a705442fc849f1e7a438a739c0ad1ce54d4646583f315a94d3e2fb850ea69b26dc1fa888aa3bb47041fa91dca6974c640a4814311254d262c080d5089a10aa35cd1930d7223ca1bac5dd06e9377e2f88ddea2c317c41f391610e65087610e811504fd4d1e06e90caa68b111c1b05249a47e49226a7c3f71a9d216e42d82c310654d0e00881789fbb02447ee91be8f17179c1fa878aa68309641fa92f4a67f103c64047738ee623ca99ec3ff1e194cee1fe8cc4a673149c2f3814d04a6482499bd23f237d4a660af9298a66b052409f87f0a667054424f516987fe3f9a4a1c5f10a6e0f9c4a1440b881645a222ec45d0b594cc66db83371e894cbe997933110b209643ea533184a2094c3f1532f811a20cc12f87cea65b1cc42c8855ea65714e412382eea65317ac65c5327829e49f2992d325056e0af43f653258ffe0ad44215323a5d62fd21bac37523dd215623088548c93028432453218556268298fc0d30f41439622790e48dc71b8c1a34219811e0862944d28926424c7c4a2532187ea0fbc606531f87ce24e298ec07f251d4c6e2f885f317890bbe2f982eea63305440a2814b11114c5e5a58b4508922d0a98ad315067e0d146dc53159ed20d046e24f679eee3d9c1a18dc0a627149c5a24c1b998a2f82607c44b18352f865f08c0ea623245409f89a8a61f17cc2fb8bf2a61b0f944e54fa387e20f9c5d44f979f460cdc7cb491f862a0dc437986f10e061c7c48f91c4a08314dc18a904107954c2e0f5917694db29ec1f28a6ca613102c8c15307a60e30441f28bf2a60f0fc41f38bde8f0b0f9c04b8784a60b0d0c6b347738ee64632961c0d5023d158e29385f10ac51e1622580d50f09354e22792c31aa545468a885648e0f1c1c36252238a6e02449118566a607103c341530188c6038297fc5d10bba10542b752fd862a127c8c5910ea5cb057c1cc84fb0bba101c97291eea5a3023c29c92d0a5f7094404652f9a5f225b41518a92a5f30ad414f8970a5ef17642e88d44a5eb17ac03f844f251d4bae2f392ea9fb704ac7ed52eb828a4baa979c40519894bc61cf91daa5df11ec08352eda0b61592975c2c325d54a3e09f849b0e461c843299017251e02da975c44f0a4e158e2b1849aa31f347415880d3231d4ba64bf82bd15f941ee83d80b4926b094449a52e7858625ca49ac1491269472e047814b047e472a49ac07f056a24d2574d2e715ee0f9457452e787e20fac5724569898613244f945658ad216ec2b252e5a2fe0c9a96ec5270be24b72971c1450fe14b8629c917503d646143b0810d0d5208728b8c09b22e14b7e04d840323394b7624b85638e461c843b287470ac617047d047a18f421262652c08f194944b6029809722590bc62c080d50b460bc407b51138122444a13ec58304f94396872918ca377097c8dd52bd8a4e4af2896c3150a8644b2969d2d308413b4664f8ed0a5b7023c1f992d98bd6448a96bd2d704be094c45c52d7917a096454a52d5857a25f2969c3ad239111ae1ff83b6888711ac22152d1a446158a545c48515154b3e32186b6a59b17c424f4237813a08da965c07f0586464c22787230e42194c80b80b5022a310a2d3c13f0bce113c1fa90e50b4d4b2604b83c89dab0afc2938ed495170b74545505fa0be1272963c2650ae14b160a58147101d4b0e80c849aa58317c453f47a1a0321e828a5c4c522954afe1f48a6c986b30d401152bd8b4217042b15271859207da090c121088144b68968370a0cb49c45f683f7183d1aee22782bd20c914262f784c307d6142435d90c2a297052c8a551578bde455a95dc08f22454ace1fb809125654ae6047821ca56f0514869c2ad21a54ad615991aea12317e48484f858be23e12959c315256314dc1e547638e8e1d8a7c2c14b1f094abe2fa849ea55b17d424b5051827e414405b50ef882611bc253504182320dc27c2d04107ea43ba6e6cf851b994aae15f89aaa5530fcc1fa8bb0a54f14e41268566a29717d48a5849ea53b1abc047929c9fbb3f7405d52a58bea1b6a951c251048a2a42950c5910e614a7e1d68420875301dc1d4529d8cae02ea94dc09d04691aee35d87529e073c1c77f83351e054a6623690aa86d70d3c1b5529787e647827d2cdeb1f360cdc7d25201a40247da94ac6a9043d43c639386f7092e127c223810f21e11d760a182bd0eb91c3e38786bea52711ec865516f81aa45bc8c8529180fe02ca3dbc14508961edc62c40bd87fa1a0a05cc0bd021a02e2947c11501ed4a36209909588da320276ac44f2326425476a528b87fa320232ec5eb0cb94a2660f894b07d230421f0c42107620f82943c261122d4a167ae8db506863d0a941c939062a24ba889c14922254a060fb8236a4ff229c03f895aa4fb17c48c2527b88ce16b214dc0df053549e61fa87e09fbf14e47ef8d4e8cf712dc1b384cd8cf6133293bc52717e50bbe177923f0acd471e59c91af16d1377e29391c7093d375e29391be9b9b37846eb8dcc9bab377c6f683351ba949d606f80dd05a949ce14281f6a4e30fcc1fa8bf2a497052c1fa8539011e17c4925526f88c2498e1d683b2a497127c39186530d5a1d9410e80b70406158a924c5e70a4e158a919c3f515e93f9629c808f1fc9) (ReplayFast.packedGroup 6 0xf401b84e50dda0d629ccc53707d64e62a0ac0d3056203e29f4c60727d107b60fb8ff282e703340b4851b00ea1cb4307817303d9504e13a8ff280d707340c0406580ca043c03553b18bde1b0436187650e9e4ec42b352e187e217d4970517385ba023c3354b09829a01348b98c82885b1274584842ca823013480847858be21e12a07c1870316159aa06c2c1071542fe85f90809de306cc778540b9f0606cc77c420f8556083a14bc607052d44660b8804b09e21d9c88c80688aef09942a48576a243095400c814700fe44847fb540987e6127aa03c4f1280b17d4555923aa80717d48a1923aa237050488d5401898a0652943c25d250d4ffe4a5825b17954ff60c0929aa7f7152411946138c2605da9fcc2e105ce077e0f0839703bd4a560758042a30b05240a687de85230a440fb512d89ee44b23b0c3f10be21324125817122ea46143b0810d25294fde26a84e4a7eb05ac015860e8c6b18d4041536b82d24daa9f9d15306154da6800875b26d11f463e887d303d61f3a351c51907550876458896500fe2862107c24103d6160c293821d0d46083a10ec6a90d6208729f8c18100ae0caa285c5a10b86142a9f7d23b1e7a4d7a9f6c09b19514fae4db892300fe2d1214bc26518e5037e06f858b052d4fa6134815d06011dfe3bf86c71f753c362a384091e1948fe91f85609fbf09347ef444581be11129f3c1c70301352e1d88d4aa29f453c06b53e589121214243848318120c945fe53e38c06151c2b752298c0a4ef237fc31d0dae48a206bc489090a035a37ec1bd03c50e9e24284870a32114437e83a688a31214241845086ab1214243851906aa4002228c59908a10d5637f83a686a7122424284d306a50c7624484870639035e016835480673f3c01981a301ae183a1acc4d306b103d625b800b0d9603d47e2919896774abc59d83caa71f014c9c7509182a242429f0c2e50a92178a7efc3f71fbd109e0a38019084d3bf61fb92a69df7151c2b84d939df63bf419e8d9280c7046403153df88b2104c64053dd9006006c44f53db91ce006441a53d9803e00743e753d795ae2a5c9eac52715a94f4e14581aca7a3256c00c888a920b28c400c89048ec71d8c7d05337829a17cc99b82f2a79f0504162803d01f14f360a693cb85763eea87cc14d21f14f260a682a11f7542a620c91f299b7014c8544cd999b6336409d53c789ee05c43b353598bf24d629e2c6c50e4e47829e1c5c50acd4d660a89358a7830bcc08c86c10ca6465a346c14d0d194efe29b83ef0acd4ef62a384010add4eee0a680190d1b1a3403452b181220fbc95853b9a11e3d4a8cbc147232d1a3e347935ea76f175c2048c74a54b007c952523b8bea4782399c5f104a648ec39953b58bf616b29d9c5ef23c21c8c39287650e9e157c9d8c5c50a214ebe12f8eba87af0f5c19643df8a8e0f7a9d6d0010e2e115249ec6290a3624f29d0d20727414cc681c81009e974cc47a5504187d6410220ec605083a129a9d5c4c314314ea60d681d6a74f130c8a89360a74b0e540f353a3829a3eea9d0cbb3053e2e829cfc14d0bee32447dd469189e2071434893618bde4d829c7c4f722924e3c0e2469989120b7c27b86990389410627785ef098614443a687530e0641029cec68d00cd4e6e04c80c2a0831bdc82053998986159a9cbca97157e0adc56b5395a72a2ccc15d8b4aa72b0acc1608bb2997708e465d450989de14229c9c53707d64712920ca9324822a928b7c141058a00f48b753638bde4d8a9c8c09d03024a02945c46f251545062f981511d760fc48a0538f8dee1a5a678c5f519e14e362fa85eb17994cd6263850ca637051c99a53198bde4c6a95cc24d257143be0af90eea21f13dc88744438b0e110a94dc54b25350e9618483a486cb12241b24c678912319a8fdc3e723f5077616f81dc84570b9c115408b811e022a933d319255d29b65369266a44b1314264920197da2f9c22589b8a3ef47dc9009224a71717c424d479f8f3e0c2a83dc14b20f54e2653d8a6907de22ba9c3c32519894e162fc8a4aa70702ec9a5c68f05d5110609584408e2f1c5c367531fa63e4d2a5c6c4c522ad2dee5bd824304ba2e32860c5f52182143a9c0ca3f14b2097c45352bfa57e22cc1f388aaa57f0fd495f5215a42a4d7a9bfcabf0ee22b4276cca3f0ee229526c4cdd1031236226c2cd99031236126adcd6b0312356a6c6ced91bd606246c64ed9831a061c76c537d93c627c444d91bd13e94dee6d38eb503163cd27b3d3151ecd4de64b282b913e54dde5238963057227c29baca3f13d20ae44ad50dfa42a437a9b9cd5f0686387a5bdcbc704962dea9b8c151028a25629b7c01f01754db60a2814b10f935966b283351ad53e9e1a183371f4d4d3e26484c712953f0e0a48fc2a42b1dbc9a74035806a48529b5c01120c544760c5911ca6d3146429647a1828a1e82933ca5914aa0f9c5284a6da4ce29b29b3ca3f235e29529a5ca5914aa0fd4453531fa63e0fc41f988b2a63f22bc1fb8a7a91fb091c47e41d383a606aa5c8d12911790a8e15189a3157e0ab45c85311a6964c4298cc5f51555439e0a2931ea1ab17dc86a90e685474c6415c82a315694c664ba82a113412dde1268b76a5a3093496851278bea052c8935311a6324c429b2c19b228d4d8e95784c315554d862618510988703542258c42a6bf)))) (q (q (q (ReplayFast.packedGroup 6 0x4162218c431086948362e685d7241944962f59124a593150c96454a78c0e529c9fd4dd98eae06346ec54d1932611345b041e586fa0792a67c1c30b8644ba8d2c03d234952ae3218066a5c30354a55511387de444a865c24125c140d60a99035219553362fa85108e1f113438743db875a0f6a30cc08f01221862a65d017279d45be226916ea1d317d487454c98bf649eaa63c03d2171524606d9490a98b054c82980fea9871cac36393aea9831ad435682189fdf18041668feea97f046405d54bd857244a2a5dc4790b6952e62248a529fb71194081c0dd02051d761d6919d08c63f6a387c0d5213e1c3c3ae522b81aa0514216508b829e422a190d22b06410eae03b83aaa96f161c2d754b58bba17442b8524988b20ff42538123233942f60a3801b217a4d8230cc61926854826129924924111aae15591888d4b1aac352820ca967023c0594c8d889632329c1c1492705518e2a38409226d04be0979462a7db0ffc9f651dd8a9e4772872c14521c9354e0a28d52a8a70abca2953278a724c9a118c607046150260a59408a73317bc9cc53b982964ee207ac18701e949ee2c3927aa7df05449f750f9809a43e2a58c3e522594cce2fc9332a83b098ca0e518582a246129c6c5f927193f9616e8fe490ab21541dd52bd8bce4af282fc14520bd43962f590e485e3113417852cb828a4b2a045c16d01154bf61f292fca5eb0b0c97a507385ba41ca3c5c13f0f15353e1268d4ea497096492554af8a9231d23a8c44b0ea152b62c3902ca95711348ca54a981ba1194865410382a6040aa53c123060145660ab9158a94b05747eb5487829e0064a4350a58bea13bc852869ea79b17b49e654a3809a1a3290ac4ef24292b8e0a4825b15c532460a685f7192152860a6935ea93f09742628ae2a777096c9dd549d89de054486f549b80fe006405c54998bd2137c2d040b3828e006405954538bd2514a9c5c3f50ac547160a2844f27151c0618a86f10e020dc42e291c4a2eb17c48ba5497882a175c63a43df88020f7a2aad3bf0aaa4ac20f0c1c703c1525647884df11e9524e5f889b7089a2f92a48c2cb0205523e2ee85d10add475e03b91d7061552362278770a6d712ec9b5548b828a050c0a088569e770eb4a1243e1813a152c1f08cc495c717dc5714c99993236e419e8f6899330cdc19a8dc4992332449af468f82921a3c64c4ed18bea47e2767c33d1e75327e7688c9f067a3b3a6d5cdab066a36ca7a4c33706863d225b9d19700362dcaa44c5492151521e02687c69e030d0c780524585b20354922548588f21c4a11ac5490469520e2f5849a8cd3012c33493cea0c70b1c639457f8afe15f43974fdf8bde130c7ef4fd382924d7a6eccfd32499373e6e78dd9066a379a18cc3190746418aa40c07f18854c9e264824b264d51fe23e83b88e670544399547d88f20ee2a3dc2c70525500e0a79402a8f30954130808ca8ef053c7fe53c58bd64f149e652fd89ee4bf2a3ac247228151ce12e86baa0c30ac4830547188f60ee2810c04d204151be30284a6a8db0af489447098e120c2aa35c5ed0d1951a618a910ea8cf17d427787350e4e508a420c841274503de0a180d501ed51962c085ed0b45265e01e8996a8c704c42f1429381b60a4a9b1d363247551867f5843c8d4301e418586cb1faa1bec307835706361a826a9c5eb1aa5138e0d984e31ff60c2a9a1c4bb2685517e1c881e6a8bb053c03351a3829e468c24e545b898a0232853c5ef009a13bc26290a6a8b3053c860545781220fa489154558bea035403f943ea8a7137c8c6514b89de452aa28c157059a3f5aa27c03d234d109e2f784c5084d5136277935689eb464c32e84f4a79301342778fe0a6c71c94320869ea3c70fc49b1441d82be1072883c2b1231943be2ff90ee8b7b0c5488383e50b79407e7ab83431b613cf62fc91e31e7a4f227c3c33d1f0d16de02b85b6846309942a482e5046608c409b901f0bc5512e10191be878f0ff4237436b862a47141e3849f0b8a0e7c38f843f0de20daa5b5c26716d551260a991b2a88f03ec070544591720fcc54b5443a8860fdc1f888eea8872d141fa88e68ee70ac43b946479ca63b0c3238eaca8830fc412991ae9d7f05c475f47618a721d82371c5f509860fc4371495792b61974518495592ae25a41078954a87f0514225905ea87b0fc426486e2a077100c81d543b889e051484b54398bf615c221ac435077150de128823f143d50d61fa808f049a470aa19c6bb0fcd50c612c8a0ca6830b0c9a0542f8a9247caa15d42d11610bde9e982f70bc54e26a159389048a08fc59c51a1a3423ea22bbc6070aed50b653f8259143148ce91988c8a71323c411d8916a57f4afc9c4524f8c02493aa15cb21120209445be5153a2a6400293cd27910e550a61fa88b0a84f12dc43754258136151c20683dca8470514225849ca843092c58d51b9a55e1c8c37091b8a773131c2fa83f327714b360a792cca83f507ca108801003e1f32a10c01d0036226aa0fc9e9103e006445f42378a9608da89dc34322761092a0ec15d27354b8626192e09de33d847788e2aa8370aac8ecc1eb231247648bb446f88de17fc253520b8016061c905541986e60ca2a0bc1bd03414b0e1b9832a8ddb01340a182d909124d7c36292c30d861d3c36286f70c8617dc0a691d309de01341b7806709a6) (ReplayFast.packedGroup 6 0x35fc19b8e9098f731ec1a183351af131ee6bb833d1d1119263248c8e98ef41eca044c6f8bde17c45f643d587aa10822b6c87b10ea4bd43fe403180622eb22b5c56b0ada04e2628c37d065530b67198c2d1c59156e6288c6f1f02156c7bb4c6f8ab215747bd4c6b82a603fa631cfa51f16374c19a8ddc98bf364c62f8f011b29317e19a83371b31316e01e89a2986732646198f6298af391c9828e3a98ab4dcc7134c519e723cd42ab8f32989302c40558e98988f369c7398f32988b175c2e685709857311461589a2988b0aec15c89bc98830ffc8be4c3d93720ae45d74c39a1660ae415d896898673dbc1a18dba985b0d0c6b04c2b858a2eca613c3d30651247e2f883f10a6e247a317c62f24312e2e0aa8aeb81b60402423c84710ca091c42948b7917622dc45f88c1225a230a570c4f70de92ac6a21808c951f2edc1228b8a8e1727c44f189e913d627b4a5889de87f31c2c1fc443b88760d723d7c7af102d27365758ad715c22a3c57c94b11561272e0fb8513075d18d631a9258936b2a944b68a95153e51cc4f049a7859e08ac16b498595d22b5456783e715a11ec6227844913691ebe54f8a91264e2a5a3d1c3f326b11e6615093528f0f049488b46e985ca026409b46a3a98648c230bc2672911178ea1a833d1df9177e0a5801f2371176e2f8814f003a50f22e9c15b00aa04da2d8c019028e096c88894a08af30eb423091f48953100c8af44918406424a247c62920620c2a246c589059216c217bc2e104520bda245c549258d0f2626282610ac90eae0a1825125210ea602684ef20490e960ab80db058e03fa1b2cb7f141202341238a0c8007000ca2442f780060bda191c00324ad0c3e00193e08457000c2bc421b800646ca0eac003045504ee00181d48273000c2f14137800604ea098c3a10a760f22094c171271d02164e583f5111d020e06a943e80632ea41f4890e801f0f9c0464003939a000c0078cd70006003c018831318ad00c693686170006003c671851919a2020c61c812906620c2c36887590a5a31ec03b86d50c9a021436586fb0756160483685e701aa0ea418780a90dae30ac669803124aa0d7c1b28cd48253174c245848f0bbe04a42b88420825304e409b85d30916123c09481310bbe15cc66c400f8006174c2ef8571074a0c8c10d80830916123c21083310062003c0c691f9116618b42ac86d5084a34421d2c21b0156003a191c21b0106000c2ef85d30ae600c4007818d191202ac459421b8106000c2e9848b091e177c62a80310ae2156410d8c4917c24afc0c4834d06260c8a10dcc55010649b4245848f0762108462383310a321ba2041d04f0007000c68680310006086c007848f091a124462f8d1106ba33f401684d31a021244247832f19f20c2403b851926d632740c081bd038e1e1c65b40038062003c4c2861724da0ec40018c3324ca31bc6358c630686109418786d101421d647df84a918b5000e80086d50c9a176c0078031130a49b41d88003074a01dc181821b0c2e123c2488085010604fc07286a318aa309c6288c450a32400426993690d961cb42cb859102d21ec461e87ae8d47109403b830329aa1b2c9fa86170106028404280e3095234cc65e802d05ea183c4d3816d199512a61a186170a321e6483643a5a4da26141d88031001e185c69e8c47084a1b2c7e280cd05ea48841098671212612a480e8cc68007185c3d194d50686109436586d50c9a18e41d280eb010a000c03b9295036a34ea1d2c6fb1faa086c30b8c2d19e633ac67a8ced24a600b4269851900ee4da47f486a307520e9483680830bce164409f80e502d230f61b283228f4730f462a8c47246a497a3ccc54f1f991ba630b8c4120da3152350c8c924962ab230bc6a10c2e49b423c82f508f60b5a350c9cd18ee1a84094813101fe00c400786e918de315407594d5005a34f403b83091a2210941a186cb0daa475c30786390f461e6263bccf50d43003c1058c5b091a123c1d7800f041633b403b8519061200c410d86a1196605ac0158c770cde187ca6a8c3c98ef135467946a1801e082c673800f0416176c675802d200230f401894d50d96123424786170d420ebc007820b19da01dc184860f02d212a411081c702f91a863508cc3041631da30bc61719c632c4666820b18f532c630b8ce30d4232fc67080310436123424783af19ae14641848cd120021b2c6148ff119611a86007820318aa00c410181e902da123c24684911a2231bc664830306860d741d7832f1a6634f4692802d09a61a82647c7df0fb60f9c3f146178062003c10494ed0646344419a86170daa18b411c8c8f23f23152a76c00f041200c468880f518a933665f08cd8a0d7080c83551f9831a009490d91f8991f338ca768c8ea9a353442278449132153b60558c54a9d724844918449125153a6a748255049e243aa74c8a704a228faa73c2cd03cd539610981f4a9c733745f454e1953a2a7c2248aa4a9bf0fc41f38be2927b080c49e54dd8986131c4b35221a44209b2a6dc3e907e62f8a38ac715200103d607a842487831c9c08f83c1093d536627785f521ba401c287510d809a13bc886524385b201349e6814d248548260a883e70a6e4822a6bc7250c8251728fcc00b0645355e04891f8999333241018d569a030ebc68054d58016003419154d394fa149c53d443588f2)) (q (ReplayFast.packedGroup 6 0x374a8342f1942e22bc53c8a7d12c629c42f4813f05e153c613094f2a7ff53c49ff550788ca42baa82ca0f04b2229aa81c9e915aa1314569543784aa50daa80c83d0f9e0fa441c54ff96d223c41f48b5aa9fb28349ac8a16a9f72a5445c825b13c14eae04693ab141e13145a353ab89924eaaa74c23d120528aea3c823f145553563c68fc923a552de12a824f117923e612a824f047a23e290bc9f5242e226a963c601258d50c603f80b88c5f135431752fb8eca1d1c95e5227a44e226a6ddd4b729d253545994b7f96fe36eca18825f25f550c6a188a4aa9f30c3c0c154f7858a0ae459e54f5861e09aaa79c24b11c10bc603f82f0a9e31324a788bcaa7ff53c452451358b8644d292bd257157d4e065358a6314f24bf4501528784b627ca932d26511624e045245265a50e4ffa51ad265117928ce2eb85cd0add27ee51a8a3325fa27ea893c4f1224d5376a6e89d9099225929c0c25f14fd3cce7999380a9e3131c2618a4aa22717cc88954c787760edc22c83aea46748cc57d52f98bda528a921c4892485355e1f48d56a48b0ae4a63522b889648aa889c25f222548d60a192449f4b3e9497c4d779aee48d27d2c2b31f49177e1f985de9a2317bc68845d385ce174a246c6010919529e13294a686d70f941b54669828219a2420c1411081184e0b48612a8cf1214a335245890a49128eac5ef23a953be26a84e2806705ac01950c58bde43124cbc2b9132d50b6a3c942c8f0b0b743c253918a964e42998c153266119ee0c5867aa34346844fa519581a64652a76d4ed122a2cdc12a8a46a9db53b4128824f115d53b6477825b142d535612d88e6a987243c03f89a2a96f53a45074f479e7e3d1c19b8db0a927192c11d825111f551ce4ad8a5b057a28faa24c6030ae14cae4d6824b13350bbe0a1932b05de14dc5115443944e29f450b8a7b041e28e2a10d421137550fe50b8a7d0586258a5ddc91507da2eeaa1ec89307da271a69ed2a91a7a243aa1ad4b701c150864d089bd041e267234cc0530d31395e72b82031d614f8e5888171170d4f864af82bd14dd4e2e2a59170a60b0adc4fb52d7a5ae232c97d8ac8a3af48d48eb52e7954a4c1454a5241957a490291ad23525ce2b2a872c2b121c9475e8eb8a9e8d7725d456b8ad10d762afa9b9cad515a24bac4ba525fa4be2b129b5cad126b22afa92cc25726a22b228fcd25911792b961f18cc5159d1a662c18698959f2b3c8fc8ae5118d4da62fc9408a6ab0c4c8875351849e09740465305857a25b296ac5891af14b1e2c38138a523096c9ac526da6b22bda572d1f907da2b92932d359118d497e96a8af8a4b3233415e887ea4af2b5c15e8974a46b0adc15a8982a3f32b3c1f283f3118547768ee8dc5030e3b228eec18d0312361a176c5f305d926d64da808c959f22fc56883e9159d475e54a8aa50d7625b28e0c3e3202a26128d9c6e924e608ba8d0c3f513e1445e8ee93512381003e54f800f1535444654f9359152942ce55f91af15a1426645e801f13cd2e2e5c582d0a12704e4218858c9e673ccc487825d124d41ee7b48db903163b1275bceb7031636a2827d4930f6226f42258beaa063296c52a844f12b53fa66bb898b057626627dfc2ad13153ea620b82749f4b0a8415c89888e7717ac84c44cb8e76132a47fc8db02e223fa7c5c5eb25753e0e1f1901514d92dfea3c8b7f049e095c48c4b7f811a098412e88e486cb2dfc1b244cd896e13343384ea783163a9a7b1c1b31ded0c36006830c9c17382c0d88e1c989f0fd46274f3384c2096c5d84f019e86387c0d98ee69ddf28fc9a98a549dab28fc9ac8a549d332d1482a8b329d2328fc52a879914613a2e5078a3f04762882744ca13141227e450b94b1142139ce53e93531499309e61381369c8f3bec1934e07a7c60c9a6fece471f0535b67268d6d0316381a6aec1b50362383c6ae818b1bf9391e7b58e8520d63c72722c403064d390e7b58dc706863dfa707c1b50362383a71dcecb1b8e062c7bf4e399c7206d40d78eee9c733cdc0d98ee49bef335462f81b318c5377666a8c63036a30ca6ecc32b198936ee44f88a504a622ca6caca1d116a0964541436586ca023412e94209b27100c8bf4d798bfa16ba6bbc2b3057e0b044d74d658a8e027a6acc91526aa2f1a69ec3f1123132ce0a387f8991f32cc6474d3b9026006c52c4ccb999621823dbcd0116d104d649085f10f6d049e0938135018534ce51c858314f934962f785669a2317c42f38c209a1b137c7a843d587aa04e2680c94500fe274a14dc58b0535189e313842099fb3fcc1964cf9851606a267ac14b271533ce5d98b330a4e2ec2676c03d1329122e303848a99d70fcc97a4ce7970a083c5f945ab8b5216aa119c5d7050e08ca671ca5714b62964507895b1daa295266accd51aca0d0c7224ce1859206b266ccde31f2a0d0c7d44c1b87c6306a66bc1450282203a66ace391c7e0cf46b14cd3845204e2668cb4b125208fc5c44ccb999620d2666c5390482377a423c853108e46bc4304627879e0ee2012c6270049332e3f988670fae4d044324cc985ba01343c24cc782961f52661c5591bb132fe20a8574997b276401e8876989331246c080af1bc532de81f91a0996737dc6ac80af1acd32c672185591c7d16ae2d58138993b11e41b04c8f9bee357a644c0fd0946059a63dcc7b1d16) (ReplayFast.packedGroup 6 0x1f844a6944f112902166478cbd07ea49e4680907913a500ee108857500aa00ec5bf947904ae08f44a38903069a04f43f180851516253a09ec1d9070a4ff4197408585823ed41c5403b842215d402a83310c2200ec0688085072204f4a2881e6827b225c71182bf1c3a37cc71581e7040649c470940d1898a40fc7a08e271ebe39e483581b503663c3c2ad8ff11dd9021602a85750662251c3cb8795129e0b0426f8f5d1b6a3cdc73d8f431ec212fc0c5842520d6149476086cb1e2206040c181c7039e07341dd872d24e6111c27581d5027a430201dca8b042241d402a945f0076323c1d281ad1dd206cc8e8403b8b4e08442ba80550662323c1f4814b0bea0eec1db8447093a1c8c39086a7202e00ec04289dd075a0b0426f8f5113a100ee15f807f007603446b98e75041a005c181830b02da433a2d3c5750d4a308a108c57504222284a1588ab142e2a2c44f942b16fe365404685a712a6137c5058fad011a15642ce935a9417052c046855b058e282c2c18fb50e75169e26f814b0be2113c3c582c50b4e1cec39285590b86447a455c57511422dfc10888ab11663124a28887d057e2dfc4598e97041207ec7bd92711e513a5e74d85591d2d31266ca84df0a4e3eb2455c575114222ac545c479077522ae6248d949143084430842f1a3f629aa108c57500aa4afc832821116fe28ac98a938727fa33148af8fab0626076445588b311521f2c2ae9410842315d483292bf00aa0bc49c393fd1fe633148af81e906262a2c450839104212a2e95f8ff303d207641088fab0bea22ac45488ad0f9613bc0a7804d1972112422588b528a221f2455c5f502960fd45328a75102613bc0268cb90892112c541945112cd084653d88af14f2298427785ef101e4b14641804d0de61be437886a70c8a1d243c6806723a6144405681b50aae0842450cfab114222cc45282b305da1b1437b8391069a1f2c1bc8313190622a2450c3f514963aec36286f707220d3440983790626320c53242f1915615d483292bf05e23eac2fa8ed70c0251449d783f5114221f429c82bf0ab60b24451903f24f622b42258a8b08f214147ab53afa57e22cc4b382bf00fe17d4937808314e93b5e7d58ed711662a0c352c4df23a10bc653d88af144e0bc4a288963057e01fc2ad82c9147207ac35292b885e329eca698a7d28860b042bc855b058e0bc298aca7b04b222ba515ca2b116609044504a2b84b228aa832c08d142e0fd444f4faba85229fa76bc3f5116222d429384df1ec13afe1c78054963750dca8348f9839606aa470c8f91636239412188e09637096c1248b1a9af722e400c88169a7b0de454c49f983e605c40f58eac9157517c02ac0550aea549a02ac3bb088e15d402a931f1156023450b8a0f113e17c40a5849b0e4a1cac32086c7275e28344fc83972a2d27e644f8a170296283c046931f14324eac6f091e3003613c440181d913f122ae2ba8055263e34f45bf95051af63afc1cb951b116622bc3e58241029e22ac4504ebf8aea34f4a828055263e3afc45988b109863eac1048e969d7f15d402a931f1a7a35eca828b7f04b2546c51581d91b9a4ff41964d3d8aea547c02ac57500aa2ac4308808d2a0a13245bf8ab11bc23b5c9ec40558aea0154a8c861080ab15d402a952316fe51e49f894e903b6095c4a59315098e081c1028ea080ab15d45f083bb2a0a015449390651a7a076c0d588d51de2155c9fe81831d7e23ea69ec9232a0a111c69e5065924e541449284c51ebe149ca9540558aea54141dd8055072e41946db8db31ae6155c03f847b1375419682b801907ea218202ac5752a0a419402a8bef20eb1314623cdb3015a39e202ac5752a0a0eec5f093f9191e111c02a8c471836152c94d91f127ce04e469e82fb1c71311e1fa9505170e07d4623808f20ea34f63b88d3c80ab15d4a828be1191e015494d809d1fe64f9c0fb82331c7101561fa8575191e54145c381f50306023c02a8c4720eb07644329057224236dc6d48d73091e3672623c18303564f8c83a40558bb234f40f381df056601540eb93d3188d545e40181db00363ef44fc54fba9f6545c11e825511f554ae23c8928aa5311e416b5527a22e485c3085505aa0a51e4493825711cd549626f850ca0530b0426f949920521432a91d523068a0d047a055239b660cfc6d4551fa63e1842a8cd5192a3d54862789356aa3f51e412b8d7b124e00743f1551d807a3162455c5f103b60df49fe889d11524bf4455551b84b234ea6bdcde5041235ea90bd21728f2232c12b88b8aa3351e41cb8b7f04ae249c4a584c71bc23b5e0c381d903023b5aa82d50514b13126a1684df18914fc65bf8be1263e2ac4a749479047a095c4818c1b1fe64a6c9f88ff123e249cc17c81d4aa2f229c11f8a20aa2b489c303830f2a22544ea898255047a22eaa89c89b047e278aa88c8b913c2092454854fb963a239c1248a0ea96f182c6395227a9f652dc913550f8c0e31ca6acc1610c0e0c0269ecd3d1ab153a65f0931f15624ff4a1fd47904ae53a2178d43f05e154361cd839903cd542e1c781e6a7432ec42628baea40f481c9d08b4aa80317ac4e0467fa802131433f87691a4954265e484df158903f614582d081f703f407d8136a9e330ac35d4a09811a53c40468a09049a227a76dc5d71959395e72b8edaaa0f228411d88a4a9e7))) (q (q (ReplayFast.packedGroup 6 0x115439ec54928911496a5a822a88ab00ec9fc873d053a180c48983970a0615d477d809f08aa14947d681ab03920a2480f8e73037a04dc1c78fb71eb632249b38f470cf5149601d86031df60e5c281901f071e3edc7108ece88ab1cf401d86031df6027c2ba93f9072e140c83c88ab08d648bc80086d10d9e1c647fc8fff0a4a3eb40d581c9051206f409b8c8902ce038c281837d1f6e0d841ae867b0846166422a473d8076327c01d89130a061cf4774917d1e153ba601d873d12260e5c9778ee88e7b180c28181db18e606ac1fc81f50e7a254478589f705863af28bec397071e3b54a7e917d26b2287c4528805149a47de0479124a2fb291c15b8a7c9af33d3c4f0930513cd327e6228d78830f061c64f50cf98b646bc5054c5b98b6214a80fc6031e9710d42b84f478b323d2a33dcf470cf538866fb8e209ccf006c0a78ffd281131c643f824512dd1d06565935915f11cf683c937b08d614940158fff0e7a1d047e7863718e24a547334f8b918e4d4c45e4f41a50a06d462a4f0b9e6a3cc46d3834323f53ba69bd927123f2497c40e935900322a9c7c58aca9d9f278ca0f889b13d227c496d89f69bff053ca41485b880245f23f8c805101e50cc40a428ba64a216c3f8403b871e00ec210828b1b2b4a6c504486f90de389a40ec81d26b2208a591cf411d9e36a2423c2031e151e5683c88ab0a4a139e26a922c8517211c62a838f1e1e108494d8d9505163a945918ee8851736540ef81bd27f2211c62a85150a2e0e3c787842125360e5c0e484e71bfe3d6c0da828b1b4e1e541a18f3489cf211c2819079115640043678ff9219e4dec938920f09ce36b42cf835f203d433e1c78f0f1b2a077c0e493f90a2a145c145c39706fa42cc8fb8167051542ce64e83d5a4f60d72145c28905a604dc14583d49b2b211c62a838f072e076c7d68ea516463652752cc551e023a940d98f5d068636d2752ceed0686363a591d07924661492423c38f1e1e108494d8913072e140c59181df1daa06f4235837d1d4a0a748598847007a433c8fbc47b06c20ee494f835ca19f222c4d189b70d4626ea752c8ab06161b3c7fc907924e2496c8fb4b23871e244c1cb850303b63eb486792891d4a2c8a867cfad03b60e3c1cb8503219e36528fbd1f724e24e5a919c3970a0606cc26a941f245a36a28b7c01b29452c8e4538a55100e29644fe92c516464b326ffd41f26f936166c2818d030e3aa2437c86f1bfd3d5e092810090df12dc4374ebd93c245bc50e486f9c4e21bc70f467b9eae36c433d8ebca3a329f49ac8a4c9e9f474452682b314393cfe79f8f57284e3af2773c963058a29f25e3d233178e3b9c48a4bc784b209445e34ae193ea277c4f8880115c227aa75cc589059d36b67a78eb9031636b2917cf5f1d86062c6db4e219e020c2c3668fc71c424c54752d22f03663a9298ad07903661492710c46b1c4e48747105289a0f214940d9846aa4f338b4779cef303663daa938d37b20f249660da846aa467023459b825f11dd3b9e12989469d4b3bb477394271d4948be7ae8f43284e3b028fdcf351e62509c75a51f79e6a369c33d8eb4a3a30b0415d8a0ca34305043ef4a2b829e05143e44a09945650fc5044c17889a305a8b7c2c512a52b862f88ae097770fd45f4491387c63c3a018c03117760fcc1f28912a19f22ac292830b0d9e3fe491790799b6a3b040c58f5c945728ac50450759c7228fc507825314b12c6ea1e89b68bc3238458d85e0a0cb131c57d5007900e00f44ad4fad83b606aa7d5ca5709be296a787ce231e1e4e9484a8e229eb73d0c7ae8ec1218e36d2787c3931c453c1672f8df503663a126e5c3451b953bd60ae860b06013ba64f889f513ce278ca3a89e89daf4dd47774ebf93e2278c4f6880113d216f44f54eb793ea278c12089e099f30bec67c81389d2f29645108241141d39265cf8bb10f322fba71cd3511762095c5994e2fa6a2496454a4e23819200ea557c257047a2aba706c9f126b2279a705c4ff00ae4ea26cad41f13e2226c40092c513ea277c9188d5b80963ff2680c37913d532f601e887c989313fc624424d849a229a65bc24904c22e1a647cc8f196e3c140d78f78996f06d40d98ef4991f383472481b11c5d312602b81d6988f256c4038a5514b6469c527424d9442093452c4a0b90c200f44db446b88d623166ad818d030e3812455ceb71e81228647d824b124d1c262a6813887f71c241fd479786fe0caa3cace1f1e6206d47a146a7924a131449346a59cf23d047af906b1e1d184673d8e5d036637ca2d3c4df129d14967768d8f03163a92235ce271abe062c6ff43f99c72382c7144325924a137c494421189be2fc2106c019028e429a09ec6d10aae0fe2068d1d3200e320a02ac4df0bd245ba01dcebf0aea015401d92170c220d348fb923306260c9423583bb075a111c1c88479027a22e446280d1119904f68d0813d07ea131441180191b6504f657b8adf104e2bfc0a584ef009a4ca2068c8cb118e149c22487051eb611ec43f403b8aea015419882110076023409e88f101a232dc545949481a30344308413d8aea00ec046821128f204f45b483f50c2104f6108857528f200ec04684c5188e1842042c379169d00ee108857500760214a3c82571295021601d82110aea0154308928907760d34192839108f211ec0428945125e) (ReplayFast.packedGroup 6 0x3c5e78b89509e2b3db478a82031cfd3efe8c28cc712293aae2f5849e9b3727bc4f8844913ed35b66ae8d9b035e35b26cdcf071d56062c6cd4fb79f1a38ca7d6ceff005639027d3d4f71fd1331e0a78cc6983b35dc60e4eaf9caa080c7574f9d8402082c7284f8d9ac2062c7004f839e2e0b044b44c95807a27725fccc95111123f647e8910905b120c243848917f115762ae882c98d740e46354b1b963602325bbd261075d2a3e5bb8a8e9ef717a48864cf584b233d25cbc5f521592af65cb8abc9ee30b1c8a24a21892628827adc2e1258d3d262f693ca9e8f0b24927431986120c621e0c483078105ce10181729e7f470488b432182824282182c305064119a616f866898ef0fcc63b45e38be2178a794c3ef1fb9305e53a844b14f514be3ac852e93a3305c4ea89dd089227425bbc25f16ed3c5e16182bf13ed3c2e24681f69dd300f44c9499f857e3e94153899e9d9f2a944b6844f153d30768eb8ecf1fd123e647c8138972f0acc15382c1172d305e60b844f08963072767d4f723ad3afe75f82bf056a2b1275fc97d056626a275bd2ab158d3a964b9897d12fe4fbc3f44187830e04e2515c14b14553a067d28b251f7e2a52739cc1f26b22f2a735c14f25c52c6e4c5825f11052b865708b1b13660fa4445470f873e1c3a20dc15f08360312722c4b7235938e603f83f3251d38be1d783b29c4714dc8ab4e2187ce2d6a4aac95512cd255e52d895714a9375620a834c81e303b40788e829b5b33247bd8e9b03fe3ca22b6c56d0fc536ae1ff915e982f305c6114d8b8222257a6c4c145093d36165418a7b089e259a688d4d7092d3326664820b04063c5a664ce6b04023a0262dc5ef0a1d1e16025878498ab11b41dd4291825a049407f412f84460894148812f026d311e52d886712522f641068bf49873480c61c9321137930e616182a917412dee5d78bf5057a26e2570d43d07e60f944474aaf929e113c44b48ad916a22b422488ae944334442f585f5184927fe27884ef13fd0a461488136915703ac725486fa7623f4a383c707256121668e68a808edf1dbc9af4845898a14323cac14b289910fe06e843e8f0f13148ea476f8ede1432388c5e929a91c2607594dc8d77060c624458b80325002270ce2f1b550f5610481f99baa3e9c7c6833d1f39061e14781f88077061c01d83cf88323c3a0c3c03b1856061c01d84e1079e416484643cf879e0d941ea44e188f2061a1eac3d508aa0cc462843cf87aa00eca0e84e116ea0df41e744e18076061ca0e83d50f2a145422a8c551e1e076c77a82e106620e5c1c9837d19920f3c2d583d11d7d0f5627083d5071e41d2270c3d5030e00ec77a8f0f09c2507420b8e9689c33384644941d155d0f562c58187115617f42c7850320f20c2c1be86cf1ff2138426983d51b59162e1cb85030b160e3c52842b98572497a33dc01d1ba1162e235886e879f0cc43c38f0e85a7104c78741878cf60b4c1b0838f07260df41a786bb108a0f3c1958c6319aa061c3888c46830f36140c38de70312362a1e7c67b05a6145c1c7839306fa0d841a786bb108a145401d8f0f27f230e42358d8d191206d40d6835d23ba47d4141858b021208bc1e78708908b00ec1cb815d03b6388c3c388591f062b8235dc37d07260e3c33d803b072e211435d42d387260b4c223838f06fa28845bd8c5b1b0b25444fb89e728da27c262dc44714422dec61c42b985722f2416289a885730aec15c89d6987330e41958c4785ae30ca5bdc03b072e05740ed8e231f061e1c4fa880112a227dc4ef89f113d6179c0a091c505be012c24192fd09ee2704391871f265227b43b28313067a4a6c631932d0a72278a3c3c15d05c23eb46fb90530f0e309a510c3970d75282e0a791a4936b316c8948a0a8d77294462342d387263c3c1f1867b088e00ec1cb838f06fa211442c82d3065631ec0c38dd5041226d2169cd8d08d632240da91dd05a60a0c11786bb16f5216601d88451e1e36349fc850302ba3eb46448d8520a61e1c26a8c27245a061c6c448459c723eb4644941d15aa092c55446bba0aa4cac01e88450496216233dca210cf63c3c1f18393071e0df476b832b08a919ee83c8a2103be13f40de8f0f00760e4c71083610a2e0e3c1be867b0f0e391a33dc46b07c60e5c28181ad06ba47d408483cf064e115433d922f29e21aec62d8599235e2fc2710c393088e11ac5108f0f07c600ec1cb838f06fa388472284549c434dfca7890ce99933c3c1f1839706c20e3c1c9837d069e06ac5288ea515c1294680389e890df31544374a21944200ec0ae82e10f0e414c7e5850306c20e3c1c994190f2a3882510c39300760574170878720a63f2ca0e8795072e0e3c1be832908c211545298a5514a2293c52c895b100e332451047958a063eb494487949c8f077c28a81d69c7f28fc52d8a55100e4f144f44e2188aa40c479f455f8be2157a6d5c9e713ea094c4f04d639b8e0cdc7b84c5792e64d644be4c2b82a6030a5baceb7155f2abc046824b1521030e8bd80c29647315c5918d6b067e358a591c341068a38fa2f0cc2b24ad11565918f491b5500ee1c984550e7a00ea22ac45516ea178264fca27142e08fc4574b7583b6115428a803b188a2dd4a8a4c899b1a11ac0d98d8496eb00ec301838f06fa53ec72381ab1bed192e3259493121e08fc5ba44558076)) (q (ReplayFast.packedGroup 6 0x423c862403387d200ca205c375028e25dc27f896b09f625fc2f78aab24610dd64bb84ff12d6012c43f8375081625f265cc3e725990dd627f896b09f625fc27485dd07020dd44ba897926c21a443a6816f0eca4e6411c908d12de09044b6440b90fe25dc27f896b09f625fc2f784e90bba053c8f18975081625e41f392cd155744f44a84631829e013431883f5155621fa318c14f0c621e3402684e9259a1c7c3788371062632e48e2887ea0771d9c4b54cb9882e0d32555c5f10bb2174427485dd07ce25e481d9309075a0c4c8e08cb88c63013427485dd0c761904378872506e24b34918831307ce21fc9848978899f1fa44bb897507e6006c4e085eb25ee260a049c951072e25fc2fa84e912ea50242638aaa8067052c2fa84e90f3a1e6c91d93570e3e1c94395901b0de219043a7851123ae00cc4b584ff12ee270437a8c830d3e00b49268631008500ce0a5848305be012c3b3902b28ba01a400584b709aa00ac00d84cf0e6e3f1430780332332024c33551d78e4a190400c913d0f1a47564b584ff12ed47361cb87e90be227048e2c01912a1470622385ad15e546ce4b5804b235f01a400e8f0f082e25d28d2c97f072e1fa28d0c391263d45f68be85f5258145f653c85ef14f53b461f98ed0a2eb0fcc466514581c20e5c8a248f9a7a623e2020c0410085455e0ef90ad28a1451645c89e1152e2a1455093b9153d44b672e8e7b1be63fd473a510d84aa470a861cb6904a22512849c3ed218541962f685a4a0bb3f04032505b8832523a090c459075a492425385d702410f4e432803d137507be10181ee813f0f4c04f433386820cca80fc1411ef50cce1998dda9ff7296c52b8807149e2944453895b027e3dea7e1cbd300a62c327d9d34d13753d8e7b18f7e9f4f38ec7db81b31f0730f477b4f6f9f8629aa7acc4c718493c165e9914716193bce2f88ef29dab3b544778149166d3be627893a69de717d457d4eeb8b8a49f276ac14b02a22392744c97d26a625ca111c2231d113a2e11b809d1d130a3409b4e81952e22e454d83ed221938869368ac89bdf4ba45634ab3952a2a7ca229358933f3e944cf8ab31d01360654b8ad71552083c55a4d7781d63902671ce8b1da9334e2e0856085df0bbc5074c17982e259a644d05b1a49317e9ac8b6c86b300b41ac4c57a9ba256c4dd84c513712fa62618564944716d414a9300940f06d46c649fb975e4d4c5f64185a73606124aac24f047a2a9a384cc3318be06bc66a46e99e8e50d2352c1cf19a50a3614681f682b7080c7c040e181c253cc0ad8d93075e51c2323c263211a173c8d983008bcb37bc1058d8089cb3a341058f9e86cb13947fd9000853335dc14c430d8b125212177c9e9057e256a169ce21011904ce2019014824f0514a9040e181c2049c099905c824f049c0708f0e85333e9c973412782b603849cd815b024e038416983010b9a179420c84171fae0764209840301420dfc829832902fa0bbc14c8955187211ac22a8c63036a2dd214cc1ab05310bbe1cb805b061a30cc2b48ce323ba06ac1fc42d382b63bcc37484190826105c20183e3024e03841cb836505de2fa479a8e791c4e3d7407581b518ad049e07082d3024d18be77581b31eb10bb652a8a2317dd049e1bf80e11e1e106420b840307c6056c0508397024e4e6c194862f06be0ee40fa83af0a9a10c417681d905f614042d6810921250bb61b282ed08aa1a92317c0e11e1e105c1bf84030652056c9cd839708320f8c050805b193a0b5416b827703b205f40d5862f03ea191c5ba8c891d2d191e3528647275615a43848ce3098a4f8a4abc209243d15a62b4901e92ab510c4ab8e8912aa05144fd865d14ce28b450394b114dd15a6a81856920c910d621a91f29de703848294ea79f063af2559cab3055225ca6b6c43518e930f67538d9081c3056c070917f10a9307661e8ad2861b30cc186470997e626e49918bec8ba73dfc74f820b1f650bb65f482ed1daa33543848c7a81c3100c20b84130832174c60e8263072e07640d5832d297607d40c182e107c608e4050805b06fe01b4191912d08c2038413b862f1ada2b5c9b98a969adb338c6b68dfd1e0a3edc0d98ef31df241ac76f4c1d8ba6100c20b832d0832104c1f1823901420e5c02d94bb183a30cc1768be9061b3da46e2830d1edd255e4ab8a0e8ba7174c935462f9bee317c66a862f18c5174e17a80bf06fe11e42e9912d8772433c1b0499f933e3a02886ca9915362a448968a84a19f10dc1ae50ad85ea077a76bd3f9026d2fa65f493591ce50bb69b38ed714f6291c53c82ed2143130c9d84ed7a6e246bc85042ef85de3b5c9bb937126b242865218a4b27fe250a739d3ff27412fa65118be91ce5288e26484c517d90bbe76b8a2305de4c649c24a239dae0bbc9b891af27fe288c52542ef94f6258c5238a7909860bba744ce89141d41567bb8dc103163b1a81cc7711765407e4fa856913d13fa6076845699bb0b5c16784790b124ed2607d04f13a2489442c8fe929b9174e2e981de981b2fb460683eb183d2fa62638bee97b72fa41f883e717b5302e60789d897d32fa466e844b26192fa65f483e518152f6e4d9844b17b53efe28292a0998f46146634a23893e250c3918a230eca45d242bd1851f7e051c42b500793ee113c4f84fe9889a113c5384fdd827e46827b6c2f52975) (q (ReplayFast.packedGroup 6 0xdd44c083c90fd200640ca837186f225da0cac09312fa06544bf8131130617ac0a5804d09de27043c6908b07c60fa431d8af312f21bc41d6854706e20c4c1ec43c983b225ac4a8837513020f243f4820d072225d21e4c20d12ea06544bf809312fa052c00c911912de10542bb437592a206544bf809312fa052c1fa84c506ea25ac1c4c4f124cd0dd60988983032a25fc4a8809312fa0fd41ba87230eca0f24293896c86eb06544bf809312fa48ec205420d832a25fc049897d0262260c2f5814b28121cac363838912a24ee4106837512d50e263f4801b012625f409889830bd606544bf94090e4a190439186e107e625442638aa3201a0d248008047085106561cb87e912a200640ca809312fa04c44c182e7023717ac892811b1e990b9e1c78974832b024c4be8131130617ac1738981071225e411c946312ea50243928641072e1fa400d83f3029606544a8438981260e5c3f4897d0262260c2f5814b07d2127c392864112a200640cad29112e6076c0ca438187ea006413092d885cf0e5c3f48951012625f409889830bd60fd40a5849f0e4a190400c826122f24b62098c09312fa052c4a8838112ea007c09883970fd20b9c4c085f104c248c436d83178e4a046486c42e7826217f4847809312fa0b9c1c08951252225cc245896f062e25d40a584fb0c9e194c35487230932111c2468971261625b218bc95104aa25b2098c951070225d4049897d05ce163c0a580330f3a1e6c4bf85f50bbe131c95787230e4a1cac32987030e9e1b1c652820d12de25cc1c4898104ca1524a178f5b080225ec4bc933524ce024418b84eb026219ca1c4c09312fa052c4a885f505ce0e04957872b0d8e08344b989750e46194c652896f098e007c38f86b10eca177c189858f0142153c130838924fa2fa4952903d12f2170408a893d07c23d1c2da8971053a09fa1c0c38113022544130809312fa17c4173814b093e1c8c3b284e912fe131469285c524cd13a6049897d070226042f882e70296127c392864112a209841cb87e9003245e4891438992a20984049897d0be20b9c0a5894321e6131400c91a48703525c20a80330bf60b9c9fc81390a8e25e4187896f276a111c1c087230e064b241cf83b687030b9c049897d02961262173c951012625f401983f507d20fcc4c0897912ea17eca4b8547061e04e44b782e70baa05c44b542e5a36a40f408dc119022a046c052420d84b60bca049c09307121fa2049c09304720b944c084111e1d024e049838112e9024e106896b0096051c049897901220fb45b9439982920fbc29b825f24790e261cd897512a208344b5839712fe13c4049897907da007c26383890c6225da1c0c39900b6078c106c67f0fd208344b9809312f202444a8825b070225d41f691970b6219544bf864121f213a21c0c67f041a426c1c0467f841a25cc0a4809312f20e5c4bf895104b63f4c360865309f60e6c4ba44fb81220fb49b7420d841a0dec4bb420d92a2076c4bf820d081707643f4420d812625e40a38019009a01a431d86f10f720832049c093041b0e344ba409381260e543f440938142024c4c08393028e006c1bd897f080a25dc106897302ca11bc4c185e907522542106cb0919220c4c9798c708127024c4ba820d07030e644bf420d812625d41cd87e9070225dc106895085cb09844a8409381260b943f4831512e60594205897f03b625ac27b84e9870e25da205c2e10fd2006c2e283f71fbe13c4277896f12d625dc02b895104c219fc0b78e8b18910b961fb839712fe130c278896b05ca0dd60ec897285cb097c437409381261fa41cb897f26c21d3433e839712fe130c84340938036051c18a8973012625bc7ef8d4f12fe19540ed8641032b3ef44b54093862a25cc3068165012625dc01982e5032a05bc94d8237025e011485e838712fd065618a897300360cc42a78375009625ac0ed897f12a215a49b082610d0206521bac31512e6051c00d90bd00d225fc31d81db203640ea18ac14700360fdc2f9825f27821a32049c147003601343c6863f0c76194c3788d4f06e213a44b74033812625d4205898106ea25fc1cb84fb09fa1fa44bb896b062a21fc019801b028e1e3431f863b0ca61c0c3788d4f2566443c4b7897909d30c4c99d4315881626040498975062a0fc41f5897d212625e218ac37512fe13f44b584fb12ee0e5c3f4840b1302024c4ba84e912fa424c4bc8537062a51a437986f90e0619141e5810d0dbe1e32849c37525ca25fa274c37512fe13ec4bb83970fd2102c4c0809312ea17c436f89c086eb102c4c0809312ea13a42ee93610ea61c9c37b90930fd244f443f83752082320c4bc8313230647bc1f1923b12f944f684987e908162604274809312ea4d843a986430036051c85e878d00964752849c40b130213a4049897526c21d3426180e110fe19f4843c95120b7007c13081968e0325d436fc01d12a118c604890930dbe1b842dd874d0a211746026878d0e0218ea267c165210d102e205897d0822523a205c4930066416c43f409381260e344be4093881626041c6803310fe107ca47403392fa18c4267897f012600cc3f440938722024a019c9810ba200cc847d3bd12f1133e4be863113020e5c27d92ff099d18c64be83f50c6225fc27d91cd12ed18c60a584e923c625d4205c3910fd218c42054aab8bea) (ReplayFast.packedGroup 6 0x3a6c6c183411bf606cc01580430f060104743858f01c649aa271c4e30a764f9c72c453b9b060f8c751853b1d1d138e6c183e31d1e3a8c73284e31cb214ee750800b084a0d0c0c584b70d96509c30a91fd22763f14283814725a219c2271cd831d1e3a8421286cb1faa05bc2718e9312e61bca271ce8f1d460cdc18586cf1ff21b2c36b8fcf09aa0c0c25a92550eae30a429d8dfb09c606cc0d08f930a0e1a649fb4971868625c24b9c36306e600d474a49718c2a00049f9496f997a1f2a271c4d509c637ea37ec35f0b6d05de3658fc5096e002c0c594270a061bf40bb473b8b02112439d412d825a3d5a4b6c107006525ae026832092a3360456a49439c8e079a49ecbf717e6137c56a432581c20e5c19288be85432af449e8b3d154a0a84598493d8b1e490415782bb1649236620f80c890ff036c949486f88321c7242ec2f51e1d1fa607082748f8f18043e3479b81c20e5c3cd88a4869b0ffc1a647c782c20c023cecd771d191e6e5248a470f2a29022eec0e123d6183430481e6826317742eb85cf0261089611281f48e8717c41f8801d0f8d1c768bd8ca88e2f219442e83e710c114be80082090a5e1b42380c0eb00651be610487148de70d2c19546df8682482a36dc34b25851aa67f681a08cff1524a1c46739e4619cc7898f2d1b4a06341a1867f084a39c436a862d24363c940c186819e1e3fcc1a5832c8cff19cc7898f2301ea3aca021c30b00861b3a043c0ed010d19ce79686731b4a0d0c79146739e5a3cbc3398f1f1c36369479190ad061606f43658fcf1f8a06841b38ee327ce3aca339ce711b4a3cbc70d81b501d63c8c020830b000200ac3658ee31f8a4f9c0d58eb31e5a18ce0de818b1941010e01586850c663fe4928804305624fda327c64f05860af4506464f92a60adc4ac463195222a5c5528a9f102e47dc45c45dfa7aa2b5a2eac583056250ea2d8c5190a363c9a291ca2f26b228e227dd23107ea4bb2274d18505e50f7e1c983de88ef0cb42db4445a9ce16d2214c4ef274d106e46f88d911ba410446b43df88ee0f7c083440b887604021efc39529cd0f661bd835c87931c5c80043b3988a16b21c3cc930e864fda1c1c817152e00744f04375828200f4851437189de13c458b42e7856a0acc01942e381c209aa123c4f10eea316c611412f825e07d211ec5b527a64ed2106c21b250104c61878d64812703840f34033812621fc070813103ce254411e813112e600cc049887f01c21fa4106897d0bf2528c1be8976847b04c44b9824f12d9083609889730066024c43f80e10fd243bc1c3898325f225da098c09310fe04c44c0820d032b09a47874131812621fc0988975032a4a344be4131871e2544049887f006603843f4897f071a25f40a790a706e100ce049887f006608f44be40c58c0a4a62019c09310fe0834064803312f2038409880c5130209a4a85423d81c21fa41c68700826325d41f28130841b024c43f83e3082604c44be40c587ce04c2019c20d12ea00cc1c7897e806708344ba8033130203142a5896f047a024c6c9887e847b024c43f840301c21fa40ae8973048e528436286f706e2024c43f80e10fd208ce2408c82818b08344ba809310fe100c04d80e10fd24cf48c189770626320c37c86c7018a03240ae8239294225ca019c20d12ea024c43f8403013603843f483df0066151c7868313130646744bb897b046625fc64186f10e3e30bc20d897c84670b9c106c09310fe038436f87e8832b0fc409840338a8e00cc2fd93b7061e04e44b681f512de0b84171897312e23e9416781eb198104c6049887f01c21fa40a7819512fe04c44c18eab0e3e1c9480d8641041a08cc049887f01c21fa44b5804b12de25449e3806912ee00741c18974846706544bf823303b625ca119c20d12de024c43f80e10fd2053c09889831d561cac363871d12a108360988493041a0a64744420d812621fc07087e9029e04c44c18eab0e4a19040ca897f04c6076c8d98950826306544bf809310fe03843f4814f12a20834098897304c6076c4b5804b0916260496687250c8246ba098c20d12a24d6412e8131130108364b78951032a25fc049887f01c21fa44b6823d26b225cc1068981264e0b9a106c09310fe25444b7896d047a09a49f481db059225ac0bf89f912e10656106858f032a2604049887f01c21fa40a792af0e4a1d3c3ce879b12a221142629267276613ac27686730a4625b2106c1951302024c43f80e10fd2260c4b6852712a213149d94195812621fc07087e9029e4abc39586c70a06124c0ca896f041a25cc752823b12d90836049887f01c21fa40a792af0e3e1ac439586c7032a25bc39186ad00664fa414e820d059225b44b8918912f63d6c2a38979261608f44a8420d812621fc07087e9029e4abc38f872b0d8e06544b782dd0e461c0c4c182330a62151c4bc92c90a820e7c189820d012621fc07086f10fd20dd42c0897b088a0d3c1ad90dd12ed0dd62fa8483012621fc39884f109de25ac4bb84190b6e0d7c1d94233812621fc303826905c200cc9068138841b024c43f82d527d106562fa809310fe00cc04c8267026206549f48607061e08cc16a4195812621fc07087e912e60a649d141318a92024c43f82672151024e049897d026225440ca897304b64d643b883e307d2111c579926312f106564a8820d12ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc1f08c57026e0a146be41c5a4621c8c3b285f11dfa1c7c378901b07ee50b42b385330a6a071453187ab0f5a336c8a3910f22924d0c26d8624838b48c4391867d003e065a0e1c0b9048e0dfc036816101c20e5c17088c911622514497876109060fc42f884f700a6240448f89390a96027409b80cf038622540a28d8912f61c7c17a86f111e2443c15f8c98838701b41708161026e03841bf80b9072e24bc464821b01ba242c4a0819b228e1a4c359897d11e102e6123837f00da07640b080e1052a143c05c83f1064a13bc82090c515561d343a98749021e052c0a2867d0e4e1bdc80d90fb255a0d3c223841b0ec207140e1816f0aca22ec46180330a9602741064565888e03840cd8565110e22144478513046e3c2c448456581c23dc448488f703ee08da20dc4c303b203841cb841b11023dc446988cf03ee095c865819111a205bc11b432587e2130c2b28a8911ae007c91882611ad60c943c3456587e24ee45cb84f111821d4c3a491e30e4e406c0878145255a070c446844703363dc448340b98a1e091c14a84c30bde0dfc0ec80e10aca2c544968f5307ee007c130874d1df236cc32982f5017237141058b4e8acb143c123829503b20384862874d0aca186446d4565a18a1d2480d87530dee1d3482080530d22443c8a3816f0626066430c88c711fe159449b46198cfa130c82d450f848e0a5426185ef06fe076407089ff26c21d343a987490e061d9437b901b0a1e29844f888af14024acc77e80530d22443c8a38a69144e05bc18981990acb4a6c17a87088a1f07641bf89ff26c21d2480d80e100b6478c0a5936d06ee227445483a526ca228a14ac24706fe07640708397052a22cc8be8a7b14ca27d450294090e3e406c3789147221e06641898df6852b131c14a894715ee0e2600f83719ad637ac192c1b30356366214ac4c706e217d4a6687530e921c9c37b901b2812232c46f893100a6443c8a38d2f0f720c4c0cd89031276306c48683e11b123dc444b424786fe07640708325052a0e241238b1117ae2fbc493837100a617d40a5850f03ba54843a98aa5170d0e2652788a7263e1e5452a4247872e31bc14a832503b20e24123837f01c221143a687530e921ab43b286f7203615942628bd312462c347828261277e1e04887819b17ba2e0c1898b9b07c212322b2c325052a21143a98727098a0e5c63781d9048e0dfc07088e724624d6c6c48447111614061668106852b07641c482470c020dfc036816101c20e5c170892517aa2fb45878bf324621c7c80d91470332066c5ce82c9052a3f5c280812e864b07641c4837f01c20e5c1928a57124a2f545f68b0f17e648c438f901b162d0e26070911707110c96123837f03b20384192856516222f5c52c8619271e24f61a78c9c8c33249c0a58b1102de4f8c58491470d2e1c9c37b8a2f255d15962418565149e27f445382df00a6052c918871f20361bc466d9147221e06640cd86191462188c16480cf208d1596262856516162474278814b07ea499a2b2c5f509de43143a687530e921ab439386f7203648c446a8781221e23ec1898c1b21e10c961bf81d901c20e5c5e982ed14aa2fbc4918b0d218a0984637874d0e921ab43b2901b0f024efc7828cdb17062f740d881b302de2af494d4247872e091c1928ad104222fb2192c397048e24f4192837f03b248c41fa871f0e4a0e2480d874f1f5615945ea8b0f162f336c8a3816f161306c40d9846b157b0bd47db456589be43145ec424786fe07640708397048e2fcc5888bef124e2fdc56a83711a92052c5cf90c1088e113c7b889ba848f0dfc0ec80e1072e31bc2b2931f222e239c5e98bed161a3f0c12381dd0ea62e0c552c6f7145f4d5460d48e7872e31bc07083f511aa247449286a700a640440ee8313183623ea2b2c37f01c20e5c2b28a5b17b22fd45f8914b125115960ec8a2f0aca0384a828abd15e61d343a9874b0eca1c9c3a38aa52462239a55ec0e1072e295c4928abd246115960ec8a2f072e03841768a5512462fb4586824704c21d343b293130ac92bce422877513f92af639187210f0e1d943a38bf5168e2a9616092bc871303841cb8ad1117e2b4c543856902960e22517c0e1072e2b4445f8ad3224e2a1a4fcd1170a8e2b3a323c5b919a517fe0ae864688bb17fc22e412187fa048242bc8570926331a4c1c1451fb926060a8849326220384735431b90b60eea18cc31b063125fe1708cf88f2f0e443cb45d984aa526a1bbc89b01c22002092c0dd08ca44ac68a835b06f60df45fa85d9087e2fb42f5837f073e0eb4092886317be0ddc0a783132362054c5a48924824b04948d8497d854e43aa4bdc71f20361cac16f866b038a02248704979882251ba22ec58708b925de0af84592155172e16e85e70a72172a18bc317236925d600c9179236925ce09f814102861f524b8cbcd089e26aa36fcc331ddd049e52a8a5713fa049c4ad464f8c9e293450e82b512d11a66a268b348c2b066c156916a8757052415a934b075514ee0348fc92999138e27185f10be62eb2271cbef0bf22ec20bbc08d04962c7a021c0431cb23a3c2718e9b1b060d047518dfb06161b2c36a8fc50c5a1b7c73e8177036a3a1c85690cd1d4105de6fd8ea11d1e138c74d8d8306820c2c0218e59031605dc02d897080874f9c73284e31e1e3a8c26a8e8f09c6) (ReplayFast.packedGroup 6 0x7ec339442f811a2a5c5508a9920822a6a20dd41f0ad2485c6d943c387862b4a1e3cab5007a26821e1c03d13710e260a39100860f0c1c9f482670a920384a2481e6860f50741338549060e21fc85482d6860f185c16842f790fe0b4214ac59b03f10a4e1488673041639a46b883431cd90a460ff8201008509e673993ff147d087e8f184c31dd5078e20085472339058e0b183c683bb082c2cd81dc83a739fc6ba81d303c50796202839c83c73a146fa830b0d963f3c0f18e5527ce397c80281a083c7078c1e18e8283c7140c18586cb1f8a002c0f28e830c66078a0f2ce851cfe0e5c02d8d751bea074c18586cb1f9e03e40de8e830342447472f93e71ca9074e1a18e8283a3094455f41c386fe079207cc1df024e078a027c04f1e1206bc72740638036195c3218063232d03de226858101aa050c36286bf0cc61b943a380f701f243d421590651f4201dc26f86348383259401e89f28363191c2d041a584c22e320c8c2591bad05e67d991cf248e224a043c0ab010d0146183802d00a105ce54788fd126101ce4b9931b17f1017e2ab89dc804705cc03980db0046017c1498291074a442c80e894280e701cc0fb8f2080e701cc02f8eff00463dac13c8a93035e39020b9c05f1dfe008c7b58e410f3a070a02fcdd300463dac7cd879d00e606b49f38ed30316017c4a98107074a11fc7a74073804613947b5405f80463dac27289e08047008c6e993f91f3606ac7468f9f1fe206f414481ad1e424f4c13b820303de0e2434e8f950cea0d9c76981d3030607442b582f7064609d2011cdd31c82017c7cd8073007a05cc8568ed3037a3124005818b06ce19e4315802306620cac631407380e63b4c0b9ce4100be038c9fc926b215a060c74681cf045203b42d58f9880e73eb402f8f9b001612dc0c590ad13c21e9c74681bd00fa184a02fce8d00be3c8403a80731f3e06b4101827720fa07ba039cdd31f5a017c79080751f363e7c85682030a3606f40398ed30306084c83f4073801612dc0c587a90c25017e720829d1a1634247cd8dd31fe2407477f8fad1da607d40fb816b001612dc0c5821304ee05e433c86770c6e1c6c34290ad05ea06f462481a5095a13647c784db0c3e0d74038807700e6108c7c8803f085e017402f8f99023e319c22986c521c629020b6c39701c222c20b0c3430321013e0d881b51c21001e28d8191061641b42cb85910d961b54366864d000d00be181851b00ea05848008715246e165c2c886cb0da204fc07280cd0eb212440f79211011e23cc29c86b50d6e1acc356811f0e8a087c01384d102e5001e247906b027e03340f780d30922146c03a816d06061a6c027828109aa1cb4003829509623f92003c007005e183a027c53905ba023c03a816d06061ad435b86b30d5a1d9408f874519d24a9c02784b10a0a13440e084f887c3034c8c686650ee61df49fa8007023d0f0e1a1818b284d0e2603a8c9686e3131452d4365806e004c002433d90b2296a077c33d01de03b4719433d91563df2192cdc11bca166c6f142e186c20df41ae4295a2e61db4953424786c208661bc835c841b453451141dd82c212ac1b241918c3a0c2a0c7d3d10fe505c6482884a82c314b43ad9000826f0b0c0194131a4621c8c3b283f50be23e1429c940f237904a678381af1c99049e1c880b881f7321426f85e9213902e605c848b024e076417081610172181c1bf806d03ea05c40948f0f08020f8c6ac80e1035615c4098813724ea0c6c07d944704ee063c74088b70066544c03f912c831f060410694fb1e023bc4896830b0d9603340f78edd16123c42093c1d901720dfc0b88129024e53cc23d831a824f3c3c20884010e160f8c1cb820d1f56049a0b8c0b90252181c7a541298252076405c837f04ca0bd4123820d01c23a04914914482530a540ec80b9072e0dfc13281f505ea08e40d58181072a0cf40c7819103ba04a45698171168d07765668171167d064655481711639063e5438b0302e305c40c78b091aba3e0a0c7c5d31c76062c2f24171864a395a094c08f00a605c40948d2f060e1a5434b867d0d5a1bdc0c8818f043e08648ef910f097e16ec28e816d0eae077436c84d30e5d0cf61bf81d901c20e5c49188d5123a249445f88fb0bea014c0b881dd064b2c246ae8c3d1d510a561ca81d9072e0dfc17a829514ae27fc07089e9064a52ec7d54325914e29540a593570786430214ac1d906fe0bd4123820d13c1091e1958237986607e41058c7a841b06ac1958df681730e5405c41c58c1a02f20e1c1af006502e60ec80e1072e091c05c81c314062a3446e820d1631070e05c824706fe076407083970386300c4a58c1f14fe0fcc0a581c5228e1a5434b86530e4e1bdc65294090932443ca348b8f14420c4c6088cc525a6302c10dd15725dd07161bf82470172070c1cb8c03183e03844a583f3038a052c57d819903362e8c10d92610e120c4c88786f10e3e0e94605849884370b1c1648c57285a023497a8c24838b0e5c070894b14fe007c57d81d906e1070e05c824703b20e5c0e181c514f22bd4106c4c90711071612381c301720e5c91887230cfa07142b4905b13e507160e192310e3e1bc480d87230eca194c0a585f10172091c1bf806d03b20584070839705c207142648a632702336c8a3910f02de066c189833d0bc628ec51483a5013a)) (q (ReplayFast.packedGroup 6 0xc466b98e7b1be639d473c863306161b2c7e28e7700860c4472e93e70c6f394c01d86358c560d9a319c3431ae518ae0de80f88c4b0bdc16b46238a36080c83645d18ba211fc11c83b38bf60eca2e8c23928a22dfa0cdc0d30336533a285c091028e006c2e840618ca2195480b864100c106c62f4850b0eca06c42b0877b0b8a447a285c5e90e9a1de4285461d92ca25743f38963029e513230cc2db01a611722e5c8c1007a22322e4c71f0e4a1ac4320913f0501171e37e839c8ae32a5c5a584df168d0d1682e92cc83a32a5c0e888be868315c42a4817e867f0d141a0833f1bd50d167cd83451ba516fe8ba8af88b2f205c54f8a85029e0fc46ad92cc814b053c2f8801907ea098493391b5207a172408c8115014902e61cd80b88a0f0e5c07c41c39892070a270c8971112094c44144a99f8248ea06bc0d70a0d122606b85ca800f035c00343e181ae0f82017c0d7005d121e06b8fbe890b035c5b2448381ae19a222fc0d71fb1117606b919e88a7035c8b3445181ae199a08fc0d7023d110606b862287b3035c33543d381ae1d7a1e6c0d70e690f2606b8730878f16243734243a44e1384121830712aa279c11d89e2827704ec0c0424393c22a5491384e104860c1c54843a7988a53e21aac4211e1d0d4ea4589b5297a2ecc429919314161c8408b8b6e82f317841cb817917e221844db8bad15a200f42f690b9009a0cd61be8bd282f317841cb8179089e2b5c4338bb3007a17e485c804d04fb0df45ec41798bc2413c01989a3137a26047a486c50c860cd435e86b126a60e5c16b898d02f209f418391ed15c109f64c68033072e1fcc0fa899d01be0f1c0f5827d03663c720bcc9bd209e0f4c0bc85270e6626cc254857928410cd61cb87f30d3e0c7e1be89b0863b2fc443089b7175a2b442f69245022e265a11ac15d22fd04f68e486f31fcd048609085cf0b9a110208ec45f01ba056408041139fc632aa06bc11301ae317418f80d718d231941e484508227035c1af8c6918ba31841e2835281af0c7c19a83a706aa400406b86d10e3211440898d2706be34d2089c31f066a0e9c80086d10e32114436586d701ae0c740898d2b046a04f2089c31d08c2044c2508c548227171c2448485022604742df848317ca2ff41be837f182a21c48128a70827b34fc09e8d46846b0f341af8d19046a312a1d3c453063e0cd467d83a708a633ec19a831d063e122424385971a06166430c83d908ba0d6c1d68bfa8c3318741ad86188c3b1214243848306ba420c5f28c0918320dfc82c887122e224fc00d8c3e8b2f114c1af8cfa874f33fc1d3835f1a05114e18f83350912494c375871908a2340c1a784850906327423d846108da30644e78bfd06fa0dfc57684df007a21ca19acd0b063e0cd46a1813d1a990f361e69418866b0c7c19a83551a710cd66a5848509064004368871908a603b4645431d86620c7c19a861d0696342c67b8d05187e0c7436e86890b2e062c64d93e70302505c65a4597890e330c667831d18fa1b5c39b84890b2e487402d8503190e33940da820b13c10cd6315862506620c7c31983351a3d18ce8a7830b0d961b4436b8719063a344c1af84511a3118ae31283311a363134185900b04691876244848509060e341bc861d17f91896198831f229e0d2c18586250da23534696871908a20d7c6a34625863e453c185813d0da2350c694871908a20d7c69f4619875a20b209ec487090604f206bc3c501ad0cd619a86fe827b0cfc09e830a866f0eb421f431f9aaa0c7c30c8d3106e60cdc1a5838d27ca1876937882c866f0c7c30c8d3106e60cdc244848509062f445e9845d07262f645ea84df1599186619b8d0f229e31b219bcd5118a60d0c687431f9a460c7c6a883351a1d0c7e6298489090e003418f86d70d960c2c68742358912121c0068337063d08be141822e83c30784070812711c10786093823504723c3c070839706fe0e4437981e1244e37dc6dd423581c208e494d8f0f07220e54210847b194608d2283c507231e418428d865b0e5a12cc7df4185830a00ea309c14d27390cee99f81e686733734199c339067e0cca19cc61306760ce46e846139b963e222f2c01b028e1c8c39286530c8202ec08c83888bc70e7c9a445bb8a4e3d7a2d5c2a92329168626f90c08b2f49540068c348ad715ac2da459187260e5423781e68ad73ae42d6456581a609fa29ac2bf0a6701fc0e9452d94964d6453d450fa7f223e2111d3f9044504be9fc812e89f34fe474544f7a7f21a920c3d3f9030d13969fc8c2689b74fe42b54323a7f20c8a26cd3f91f9504e69fc813889a3035464644b186b616da220d19d075a1102176c2ed14b6295c25884d1100e13642728a3109b627a4a068a0e89b70b1c26d44e589b20bb42688807029e296c51084e51d56479c24e931f14a6111c9a344e58b06296452b87210e8e15a415794990a4e283a26dc4470892456452944d989a2201c52b8a5b05da315c6a089e889a30bb407088a702964c7c2588a5914ae296c51085691f56127c392874f03b22bca258c2ed147e12c4070931f1e664d62258ca3f14b2296c176880722721a8c62b88a7096228c41528d37088e11249a38a52896312c483a8ed88963296c2248a530af229b471f44ad81ba46c2255c9ed13e627ac82089f488df0594237847307fa0ee422e83ae8923) (ReplayFast.packedGroup 6 0x56e0ad8f1b041619ca0adc1ff02b51ba682c822a8dbb06d438046d9829e1d0a348c2a90d211a6e16192e0814b1314052450b87da142a33bc2cb25a904861fe81208bcb1804374438783660e1a284c49317b50eae12883aa89574c1c606422d83ea08b429d44a782020b5210dc67710c907be17a8e24830b05740ed8184820b0594306806303de294494c839306f611b425383e307fa12ac082896f0436137c2f2803d00362574284895e8bcb2024820880a820b041445a41efa51a07bc3e588b510fa226c0a0839306f622c47bd88a883df02840b2860d00c60e4c1bd846d03de129c1fb83fd0956041410d84c309be393210dc81114c6142c5354105902a299c2858a6e80c7086c4fa806314f604142378a830bca259c2ee8393072a0dec4598a7f102629940a38d3b09be1c422f2c06314f617941c98a7e8bcb018c53d810508de2a0c4fa839506f6204c9e48a648437018c1c68a7a833744d486f4105820a018c9d28a7a820b086c031c9f500c6124c0828d851506259c0cd8a7f072e204c119ca0b2326045ca65872083370414541806312ce121c4fa410593ea08cc249810522fa29fc0318967028a066c2238c170a2615e4876834f14ca16cc40980e1257e127c395848d0d8e348452545b3807a4374296d0bb0d3d066e0828a7f00c6259c29688130336436a296c10514fe018c4b3852d0e5643a2296c6c71a42049c525423380c6259c51e89f5055a14b452590e304661b14409872701c222cc9b4839114b114b63008063147a124c36e806312ce27d4156810514fe436c36c88128467124c08280631a6e4d4c8718447182e0f8c36285870dee08cc1ad83790dd610f2119ca7f00b6124c5328233073904161cb881300c6259c4fa803d06fa299434f863d202e041453a951d03370afc0464105872e204c031896713ea00f41be8a650d3e1904361863b009a17f42c384670b660a748718a4b091a28f40cd85e480c71a6c53f8063020a292c4fa852d15060aec379c91326a51a6e08285030d36079a375c3ad14d91a6e0828a4b13ea124c070869b15060aec8d093528d37038408282750a5904160828a7f00c65144a5b829d0c16418c51e815703b6281423d83971026053c54181010b0627d406780dd225e29d434d86b6820b041454186cd859a4532082c105140a076440989f50d9a0e2c14e92ee8d9b055c223844921fe29d2082c9f509be35243ba8a3d0ea6036c16387270d9a204c07081051166111c0a590228d9b13c4a2c84471ee114b6a288a4b092627d429681e712261e649a98a3d053a4b52296d45101c21744489852c80c70e5c409838f0d9a018a2f2c1db1409018e11c88b3043629641f9806284370e4c53d406394b20e5c409814713ea086c4b3803d00c61b142f2935d1495179610d83971a76296440981470c160e4c53d85e50236126454186dda4f6305a10dc3971a762964409839314f61e8c525811b1506076c10d46cd8e3a054c23d89f507c61b3452593531e7a0a748228a3c8d9b45ec82686a785ea4bba347c8b11166130c4534671a69e1a9a319c8b11022006c52b4611803e1f8228bc63327b6283a243c2c5028a113c26f85a10b8650ea1d0c5e9090d0c661d08318890f121c298856e89f7151c3ae448f9e8e06b2212d3e90119050e0a1814d0fd90f8644b825113590cbe3478ac48337406c358819a83df3fec4f441d58656102419740cd908e3d12035c0cd1c3e03346af86111de203340ea83431c520fe414e830b0d963f14003806b1c25001e101800683ab389c066cef11e02075406692851eba36d418586cb1f8a01ae03583f883ab0fe406681b31b1e3bb421286cb1f8a01ae93981f5042619c483b818100d608b40e781d50a760be403781618a2e079a066c0cd0c2206cc76e820309f503367888cdf1b6a0fe414e8f5d250a184428d8303040640cc03a81610616123c311906b0d9603a42f380a3019a0f840f744fb836632bc0178edc840b17ac31b820507e64bd401986cd024e1afc40086dd04ca209c29384c909f51b760508331283e17ac35f88010dba4a6c0b786e7104a5024263915b0e451b9e305906303d91b760508331283e17aca2b88208d9b18dc09386cc8db3076407c46cd840a17ac35f8819040a0284198941f25b5081631b8255040a141e366850710011b360ec8800840b095431b85eb07e6006c94b92cb0e3e1c9401986b10c820e2408b811918ee07ec10283a523d2279231bc5eb0c6e090c35f463784860fcc249881d07e64bd4019858f08f618da35fc3f30bca4a5a352cedb25bd1a8656b8ad1291a2afa34ecaf515f61a84550469b8e4e479a34bc5ed0efe51920bec1ab02fa3e9a34ac58303d60aac13f469181a6461a344ca0f05de49fc0e946858d0a22b400d8a552972296a342c019003a53aa076c44701da25b233bcbf717de26ec6a08bf28ceb2d3c90a8b688cd72604a4589a8840f081c1028042896312c41ce4669a5165432090c4590241199e0a98d928ccb026c20190c88caf153ca3c813f003e1dda32aca85153e205ca038aa08ca3328c82646379716041a319d3d927b914ee09c828703ed0c46026845c8347053c29d40d79cea39ec6f98e7906060c442238c791ae60d0c21286cb0daa1b3c0218fcf1f8a18e47fc863727ce3974308816b09aa00aca7781a3192648649fb814101ad))) (q (q (ReplayFast.packedGroup 6 0x52c6ef8aa084bf02dc04988c904c227ca122c479016e024c46481c515ea03ac5738111073e0ee205bcafb04be0c5457e80b7157208c6164830c816f2a8457d8245006603ac57380931192071457a83e90296024403f82310ca60fac05b423195f6091401982a90126232403f83b70b720c5457e825f038a2bd432f86b518861a442b28aef155a07a42c38230876f0c5457e8afb048a00cc0758ae7012623240e28af507d22a841d1844b29922bba1d1c14b093640642d5431595f6091401981c515ea2a840758ae7012623241f483eb25e9091612f82451542071457a831515fa0e8c04988c9040a32fc56943a3862a2bf412f8aa101d62b9c11c8265155a506c17a847b22b22bba18ac31504be2a84303809301d62b9c2e8847f28a23fbc1e3826515de2ae48ec8aac862b097c550829d062a453457e43158556091212fc0eb15ce024c46481c515ea0fa4563928726b107160e2838d15a5071604988c901d62b9c1ca837b104a142c56e409381c2209404985dd21de00cc57e8141038a2bec2f3825f158e37bc9d186c50c860c5408c838d00d22b4c00e89f2862b0384412809321de2bf40e28afb0bce177412f8def158e4e8c360870301d62b9c1c6837b15a64e4c56e425fa51a024a0e2c0c501272a840498af501c220940758ae7038a2bec77983e704be098c4f98aad264e2b4c20b831507461aba18acaf501d62b9c1f38825062a1dac1d1c72725990c5611c917703d246fc17a8cc884bf2bd40758ae7038a2bec1f38ef30126038441291e10e461ab43b2825f283a2ab212fc24101ae512c8bb41c58126065620c819481d703ac46481c515ea101c62a41c581d623242018a8b01d6232457e81c5088e113c22480330dfe2bba0e2cafd038a097c5638def2251097e01980eb1192100c0ae825f15f609a480a425f81d62324201873f155a2bf45508527041e2ae42bc870515dd071607588c9038a08e43b88ac704d2098c57d8aa1155a083c122c3a51571071607588c902a604ca075c245104a03ac57d81c515ea052c91887250c8227cc1308974848b09140938ac6848b071407583a315f503ae0e28af501d62b4c1f989f325220eac56340eb8a8e10242b78547081231d457e81c515ea03ac2e68607195a2b1c5778449250e1dc20e2c0eb038a03ac5638d0715f60e345698315072a2092075c03301d62bf42168ac704be2ab4122948d15ea135c68b86c50dca11349a48771073e2bd41fe83b684bf03ac57e8033085a2b1c68b86c50dca027412f8afb0802078c25c425f81d62bf4019842d158e345c36287270f16097c57a83fd02423f9c3878aee89af048457744b99fce178c577442d885a0ff484a442d95ea00cc0758afd15424d0457d83ab8c0e4ef2075c0eb15410e8e3518af481d70eac09383eb07460eac300803301d60aa455c85891a890fae12a89f281d7209457a807f01d62bbc04194811de6197c200854723e6194c13289f329662ab2075caf5014203ac1d68ef30d3a1afc8b48ad287570e8c57a8033158e0944173877108962bbc07591bb15f50e8e019813f2516058c3348ac7104a2b4c12882e705d6006c36283ab0c8645e21bbc1ef1c610d5e4a585a711950d460c0803a84bb0974262949f05e6171491f431984b2018a0ecc2f522b1057e1cb816d1ede2922075c40109f5014e070844707c610748778c810bba4454031860907d6014422391150c1217740af8c81083a0384029844d0fce25644b2895f202a0dec11c8c9112b9014e0af80e1102a293442c8a8114de0dec80a8cbb14cd0146028805301d62914539880d057a0dec9cf8a5e81d70484521880b14d64f849cf837b14b9014e4af812112c1014653b812114dd0056230847913de00cc4f889f70bd61604915803313ee00540ec89f100a2469c6804051888e27c40a285eb093a1c7c38693490de200540ec805313da1e9401b838f06f227cc4f58c8306a20c6200ac1d900a627b42c089f10bd603540a287a5088e27a41f2849d085a1c8c38f872b069e1c0c38686c72692345c1d189e701d6226c1bb8d11006e27a44f8849d0e4a19041f2834f0e461c0c1bb8069002a344402d805106c64bf41ce81db13bd01463d287a7000a1bbc4f5805106ae0df426b945913e50dde08c804b009a277c4f585b706260f2c2a0853713c60c1c03140eb828a17ac24e871f0e1a4d241d187250c821c843a387230ca603542c0842d07ca4034048850b0712006c02480b500a203ac8c841d980a627b44f88145088e20041bb83e929061cac3638d17024e279a029c9f10bd60514223835f093a1c94320805309720dfc1bc880103b201a225cc1450bd6127439586c71a2e279c38f870d26920e7c39286410de203542c0842d0f4a1e9c4f583510a0e016c03481d9066245a41c789e313e60b74641946715b212e429e853922c9076639586c71a2e279ca0f815d1b25014e0a285eb093a1cac3638d1713ce1b8c4f5804d00a620040ec89de8dc705142f5849d0e3e1c349a4839f06fe0df41bc880113e627a402589df0b6e0c4c38880630ad20fc437190bf276601742cd90d08e2327a44008401284a3c3c44d82390d7d1c2e7ac8bf68e0323bc441844f11e91ba616786e905ad09bea09826e8dff03743324117808a045c3c481d68dfb1e2462446eb8522080c0e9420182b6010c0e982011cd9) (ReplayFast.packedGroup 6 0xf4c087926687a713bc80490fa879717bc28843c786d2363a0b3c4a302cd0ede00c910c873707aca6086aa87330d3ca6c4337869e0c4c1b6400d8ca61c0c3b283c721fa003419b435382c613d219dc5b90b86144219bc5ed05b24efc95883990a6e487425a85210e6e3f1c36b872d0afe1ca427983d2863b2a1c56888bf103e2b5c025814b1ffa3aaa0b3c2fd02cd0bc64cf858905310a964778249163d09ce47882491641094e16185328483260c5158cb2846711f4222821d88fa404c519858710b5083e29f84bb079505e62f08179063a4dfc1a987711345070623d810121ee4bba0b6c08d0f5e2782027c16d009e38da05fcee1035e386202cc15d1b26016420994c680b33db4131826902ba364c2a6838f065a076c0d582f50c1608e407092ef10aa0f8c05f81c10e1214541be813900b23b5c067843b06c2111c230821d041e2d0441a898d163a2c0c04b8482843b2e245fb8beb17e2219c5898be30f0a26f2107c239058205f403192dd14a907060e08033046e2b5456892eb15ad070604683830b2e2a5a0d1c2c113ad05b6027940a82bf0bf40974105809a13bc0d140a79d7a3a9c78b405383b60d42028c9f1113627844fb820513d101160288a7902be20440298a81008a058c049404592ca01140318a19014e055c082823904b20904458939b14510416049805315022864160804500c6149c0288a790bd6057c408814f020a22c41fa8cf50d7e112452b8a73199a45845148dab14d50416053809300a62a0450c82c112ca0114031815f1022014453c814f020a29cc224856307c611ec39f8f711452083c51d4105808a018c0298a811432149c4b2815f1022014453c814f01ba1194332916114d5029e0298a8114320114031852712ca014453c8a49014e094c90488b1226229ac3528a72814f01140318a4900a229e40298a8114320adc8dd40458126014c540805114f2057c408816312ca0114067816d00d3055c8d8404580a6024c0af881100a229e4540816312ca04140a7804500d2298c0e08a49279a4f1489492430d8a11243218a7329521e3405388b08383057c408805114f2014c540809302c625940228069073a2864294847b029e3d5478788b104ca28a416e808f023e1adc7b88695147501a60af881100a229e40298a810126058c4b2837908f6014c540815f1022014453c814f14ae070403486410e4a479c7558a7307ca29ac1ad83368383057c4378632808b014c049815f1022014453c8a8102c6259423d804b009a280c5318045089229cc1ad8379096210fc1d6832c808b057c408804d14c6012c501804500a6024c0288a791502058c4b2810508f644a45248157038229cc06e835b1dae0de425883d7087d07060288a7900a62a042f5815f1022053c24e871f0e1a058c4b2847b21ae43d20b1c44f0465041654082c11431014e0af81e708f214040298479091a28ec4b28a1900a229e4082844b299229ca082c15f102207044b28093054e053c95b902721ce405c35b83e30e4215dc24e8a290b721a42029c0531162058c20b8a19020a11e442e85b4820b057c5248053116204144b282b500a229e41db86c90d8a190c0af8163020a014453c881103821a7c1bc8a6282c7014c458805122fa018c53c815f1022295c1f891e10e3e1ac423c8a1902c6054ca488a3b043a29241db9140843b51447f78263012629cc51482a72311058e0af805100c629e452b83f1143220448be91e10e42405c4b281631492180410e80932a3a49ec539421d857e27ca0b1c2b52881014e0af80a100a6041440881c1012625940288a791432087415f827302c63c3a139c05114f2057c050810512ca018c10e83f522fa20440a782751e8e28ec06980f320324782082c6cd03cd014e0288a7922fa295c050815f10221afc80685d1038101462c88105088e057c408838d06f6295c531805114924a3464088b107fa142c535405182be2044082838d14ae2a0422382e90bda09cc4b2844d00a20a9420e805300c64ce450c42a58bda09cc4b2838d14ae22c404883ed126a2862139c2e906f6298c1c6815f10221774683863324ca528a082c15f054a09cc082833b0c6509ce2388272854b1774139c27312c904160b6815f102218340828c812162259420883fd11620f7c0318a6b028e2a042f382a5205e370c11c8f290b3637a2152c2f5285a36c2139c10502db057c0f3410581c6057c267846f071a04120b1c41507fe018ca1682f082bf057c0938a4882bf0a944b282e902da03841f584010736018c9328a5704e6057c0b1812107fa2a04539870f1fcd0fae53c8409054a4de49a942a5880e2a040aa847b07220fac14e82a5208a28ea203c0e107be174453c840926b10fae216806307d610041f18406885b05b452b83f7072a101a204c3e307d5101e9a98a78880310441f5c3eb1e1d09ce050827300c6295c0af83fd1e1d0fae1c8839514ae05b453c83f304724d6453c43c782921c1c91c43b78472094c11d8063291228a218acbb1057a26ea030c019057e176403f806084fb09f4433812717e21a8c5d9427d97e209f418a8bf484fb2fc41fa8a5b003217c44e0827c862b029452d425fa59e01a2122c4ef0bea1bd20e2c6071df503ae71581b51e7102de0708397122e26ac03f8b388127097c1228afd038a2bd405b80eb15ce14dc04988c907d2)) (q (ReplayFast.packedGroup 6 0x20e66e94ba80db01bc1cb812700da2ce42fa839106fe32745998b35069e0fcc08784c7141901b6037808300d902d60da80be80db01b4037847900de17ec093856a810711f4036831b00da5324037406d82e601bc093839501c20e5c05a926517964c6491887230e06020c5e0806d016e355c5de83ad06fe04f2036c127072e055465380dd00da0e7c76b91db013a2ef2041c127072e02d45e58395263205cc0378083032e2ef4088839f28fd065e0378395024e0e5c5e593190106049c070904904ea07b2041c127072e3adc4d580b7010502d609381d102e6065c0a5806f024e0e5407092af0e461c84329901703aa0cc40e081e10ba209641f0837f057e01fca40832b016a2f0c04892d31bb22efa0f0c1d50382052c957871f0d621c8c32985f502e601bc09380e1043e470ca2b9431023204545df89ad0a96055423e845b2922041c5e18b95053a43ac39c827b03d209bc22941d582964abc392874f024e0e5c1c8837f17622e9c13c83ca83830dfc198814b255e1c8480b8173032e01bc093839501c207042e8825906560f8415f948117864b4c19c41c1803e052c10f806282e7052c0938397038207540f0839106fe05cc277827924cd07865e5924b16f9075609381d187224aa20e0c12705c6065c03794c90382049c07083970ba208fc200938916f20afca2a41c180de01ac23c823c832f01bc0938397012617d40cb8aa724962b240e091cb00660b8ca64847d10b63c3a0e0c06f024e03841f183e91586151c13591f2832f049c03781c103a2090c0cb41d18a920f8c63a4197824e0e4455f83970126052c95787230cfa03844f39099098e065a0e0c3970126052c09380e125ae2b2410f83f5157e0e145608aab13cd01be093839501c201bc0e081d103aa53b41bf821103c2049c1cb8a490722049c07084df114a049c1ca80e104760f8c01883f31bb2192a11dc127072a1e6a108c1e1024e29320eac1d100de0e541cb821104a205240ea8b6d16e20e441bf832b16962d541f9944d26a606d466a41d580de049c1ca80e129da074415d81d500dd08460e8839501c20e5c1bf821111ea525447788f111d20aeca4e421183a20acc03782391226049c1ca80e126a653b20e8c06f024e03840e88211117208ec45d84e1119a0adc26b421181c20e5403781d107d607040aa812725461384150935283a3049c1ca80e103a107060378127072a03840e0821103a32a5456288bd15960e4431b81d084230704070839500de08441f5ca9f04a2231a0e0c12701c20e5403781c129d90dae1ca80e1072e430a0e0c1c1042301bc093829903ab08e437941c18722049c14c82d7072a0e5c0e08bad17922f141bf84df0656358c7b541c1824e0a64070839526220e5c9c681c103aa245c5e68971175e02dc1bf940909f6417c0418bb50e462e4c0678bc10e0615e41b541d58382049c03780e1090e0fac59e825514990706093839709e901be09383970a0201bc1c881c1088e075425c82110a5213d64d584f5135d14a60938397271a0a640708529122e2f346758bae8a53121c1f58e39176508460938395072e08445e244b98382111c1c8812700de0a641ca8397212212e410889d28973049c070839500de4c4414c82eb0d8a198c0e0844721220e442808211072a03841cb894518421a6c2308c1483ab07042238391024e01bc14c8501072a03841cb80930a520754848821083ab2b1425c8aca83830dfc1c8812700de0a6416b8501072a03840e081d5006614a45628acb089e12e20eac12701c20e5c07c853304ea074c1dd94c303aa30ca299c1bd00d6369c79881c71d6a431c79a41c1872201bc28081c1072e049c14c82d7072a03840e983bb07c64ad410887b68383049c070839500de0a641c88397012600cc294821126a652342df406f80de049c0e042a1853a41bc15045298d4200ca280c391072e14a42b88501024e0e543cb8ddd06660a748e384df18be2cf2294c501024e0e540708ed5072e0e441bf85290a6619d459b453386fe049c1ca80e11daa0e5c19f93590d322ce2294d395168a2ccc5a3949d167d1406093839501c20e4455944b98c6e2e4215cc55900c508461ca80e1072e0ae41bf8501097213bc1088507098e542457190d51125141e4f884df14f912e625c8ada8a030dfc1ca82b901c24c4428085f71f76437c36184ef0e9e298499a8bd28a030e545d68a4701c2245400f84c71bd50dae1cb8baf177a0244230836a89eb137c27a44fb8baa464c3909017089e4adc0d986b889eb03841f5839526220e441bf84fb0a02121c5d984f51771140655f84f5158113ee4d289a309eb0fcca2644f388c2144a108c21115a113861ca80e107220dfc1958ae489af0e540708f8a878f36d46d483c71abd12ee22a806b26d505ce070839702e62ed45db821f174d12e65ff84df180112d609387e8865f130c2638062821b0e5c049812701c20e441ca832f021a10fa144c28900d50cbe1cb809326d628d4768832e830f0bfc17e8187094707241114221844205fa241c02b0d0e0682017c203005d11fe86e918b210111164d4807f166d10fe710936b043e2b149af90a11c4110b678a82910ce6082c73444099af62782203c61100891006128823f13350f8658d84e104b20f821f6c01900890fae48d88bd090e22221e9c74f079713bc1e5410f89de) (q (ReplayFast.packedGroup 6 0xd3c1318ff308ed01f60068be700ba26e414e802917da316480b8721028a479a038c92500da218c14e800d17ce01744dc80d50052480401f802d17da0f0c3d08377016235a202ec03f00ba1b345fa405d80522fb40368863029e2b4c01f8157005a01748bd8f71173a0abc5a3802917da00345f384490b0200fc03880c707c6106493b918080e309a41318ce680bb2d1c01f802d00ba3dc45ce405d807e00a45f68925001a2f9c22482c119ea2fcc431802d00ba0bd4022801904aa36c202ec277007e00b414b8f191709016e16585b4807f01b40f3402d80da00a45f68863029e00345f3847917ea111c8f3847b0e4226e480b80d5279e024a014c39510c600a401f89b9005a2ebc987837b17aa01349228092807f08ec0148bf3005a2ebc2ee8925029241d491c86c50c8600fc3c681d4807f17741f68924805b00a45f9800d17ce183401685dd08e202f48f2892501722f7c1f188630122051c1bd8bd5009a00fc7b88b9d05b60364228403f87be2fd42f385dd124a1d940c88b46805b00345f389b9042211bc5fa402988da1044683800d17ce10746408925175e16445fa803f005a2f52006c05b04760dec5ea804d001a01c45fa8029175e2dec02e40718b22016a02ec5ed078642e2014c05b27be0174492400d8476016c1bd8bd5009a04845ef845907be17740ac8d0717ea24945f981470bce0fbc5a9829d001a0b1c5a38b9d0a4e064412c82db210a3ca43b58029295500365f985e7124a051c3e187c5175e41d49d191130d821b1c00c800c80b708ec02d839d08c201c45fa823b17da1f0c3e2812521da26e41a98b9c80e301c45d780778c0249ea038c07100ee2fd415d809280ef01c414e82e917da118c2c3871317e61a8c4928fdb183901c65f693532252111c038807717ea0d6c92e83ad17be12ac1f480e1124901de038823b17da053c2fc8fbb0d8a1c9c8c98125137101c6934823a80bb26e409f860d02ca08445f3812117be02e4048886307860784033863f0e06074430c8b9c807f26e409f844d01aa17b415e8d1700da1b144318643009a21043c680a3246900b60a485ed0b1e0ba45bd8fbb0d8a26e4393919306f62fb2014c0a30201004e1268cb71141001e0878298800300fc7be800700023d9a003c0071d923714005816900523cd47198f69060601b418586cb0026183c0168f630356074c0e58075035a3c6c1478225030e058409c402d9c6637147b480290616001c7648013060605a4365800b0c1e33bc0e9804127e601c407280e900ba01f403a807b023e3c6c36281f505d622e4a0e8a94802738cc01f8f7d005a004a003cdc51c664f9c77b802b00523cd47b1901d1e363da47bf8f8103a601d400386eb22a6006c38a403f83a63e047bf8f6920021b4438c844706c203bc08385990b6a4eb422b8423092626648418247046e413a014c1d300523ddc7b480af0472156c42a83bd1ece0fea014cf6903a638cc0008f7d20021b543268029010e3712014c1d304123e02000c1d307623e040008f74804f0e74010c4a106c1004e1af8f72800337147b48077061240043658fc504f23cd47bf8021015a02a40518e330002006400d8013000e4fd478d8ef7203a06ac76481bd29ca05d2000cf351efe400436586fb24261b443ac86d50c7219347e2806d19de02043148369007e3c6c77b80010052009c80e907308a23b240d58703037a083c0bd408180fe03c4077852b08da14dc627883c804301dc7b482791e6a400436586fb24260ef436a862d0c9a0c2438a808102b6407476481690016183c13d8021066230cc1948e33005a0dcc7b9427b806e38ca13cc0ab0df109be05681d284a3295451f903128e644a211ec397047905ce5d8817317dd08fe7318df903663a7a11ec23305ed01c600480710c1d078e06e81e30247048c8d840e181c20ba44318bed029e2d1c11e89b910fe08cc0a98b9d240e2fd44fd912907c611245b58be7170a3cec9028bde847b2fb407182b52252111c227920117ea161c9da4211842208ee03688628423024c22680d501c605049e783c30cc2190403381e1809a07561bd8bd483a3048422c897717be25e48fa892525e22fca080c05d0202033c08f41c1937626cc4db83e72665065e1be8ba682e70c5488489ba82ab05040a689a2827b373c7cb83431f0d04461fe8be2821b20fc6768092816f210c41e8449107501be5d6886117de2d1499c8bdc80db02dc036810d04721dc4223935907c601bc09387e920b231d2086c0b700da01bc09380e1021a17445bf8f0f07c64d4c087c29d05e25212086c06d016e244c9ac40b786fe0e44036806f072a0e5c05b809317da0dac23c810d08aa0444194410d80de11e425a85fb00de0dfc093856b0b5a05542058360816f0dfc03780b7096a17ec85940b780de11e41bf8391024e0e5407094ed016e0434988810f06aa044603591a90af206b2087d117087d043605b80e1072a049c03794ed0722038c82481ad00d60f1c88b843f118e02a408640b780de11e41d9406d824e0e5403680e1122a02dc2228b371d7e074c66e8bc70fd2035a05bc06f08fa03842e88155072a049c0368ac506fe41241b081ad00d6040421d93b504e901b6093839701c201b448b837f122213bc1c8890f117a01bc1ca8479016e17449778c9d215e0a2421d93b51f9902de98891e31232) (ReplayFast.packedGroup 6 0x174400c8bb30bd627040cb405380da201c4ad8a5502c627a201cc02d0472014a016c039001201b40378a3f10a62eb4016807d121e00640548bb1043a2ecc2f5945717520df45d389c107c6376203ec00900de01b4429802d175a00e41838bb100fa2ea48b08cf30bfa49ec1d7947e80fb31449c5406f807201bc02c80ac80df01bc01c806d010e01f40ed83a5272101f603e842117c2020428b82f5015e0b0415380710cee05c2057c2130a06076c0c08f7720aa1334763408181020bd46e04087810e2b42040cde3036a359a03ec6e706a901be01c806d043a099418380810dce076ca0f8acf063900e6037830700de00e40368081103e01f4019408184ca01ac2a4860b010101f601c806f04ca1524305806d00fa507c035808183b61454187897f03520a3ca53407d807201bc132806d1e1e0f8c2a48d5f03b600f4a1c831c80df01f4036803900de248c52a8861003226dc0a080af0c7e194c568806d10c2248c00c89b727d62d1405982bf022a0dd2037c0591dea076c0378ad080fb00e404089bb0162016477a81db006601be037807c816301b43f9814f031e222c054c3172461020603680810072182c04380a90fae21949188721202e332c41a82bf290249ec42f40a98102021c01e80a907c62f8498f915f15620afc05880650c7a405c62c8bbb124102c60368019026a415a054c081010e00f40a28039015202c449392cd0e4a19046d781db11a902c600c806324621c943208daf03b627f2054c03d068a018c49380610119021e036881f222e22fc56a941f0be20b92040d41d007101f602c806a80df4f9c11781a6807300245d689a3006201bc320872500fa138c01c407d8012464c30b8bb280df00244d1806d10a62eb41be8ba70d3e00f455f403997623624a1183e31f46457c5d5403180da00243358853147e243c00c80310f1a065a018c009121e268c5d6806d10a628fc31f863d0c82194c80b8725232648c45d98bb10a922ccc03785d929020f8c018875d1755002603682e900fa021c11c8009007201cc1c98a5510c2248c4db8019015e190436182eb056a2d12037c29d061a0a8a01cc39300fa00244db806d10c2021c13382e909c600e2004c37d00da01f405485dd10c20ba40438267013232a41f18009080601ba004c5dd05d2138c04080088153021c11c807d05d201b41c98a5510c2248c00c837d17a60134a51946b09c608745f8408780fa0ba4043854f0be641d405480ad072601b452a8861230a248c274801927761b0408c8653122602ea054c0870be601f403680a9072626dc01cc37d17a6013401c40af8f1a0cd2043c07d015e512403e806d0a9202a404380af87262fba054c39310c1021e05480ad06fa021a056c0992099021e174854920ea17cc2a5807d07262f4c04389b6815315242a5839306a901f6054935907c63c3c054935907c601f4a5780a926b21dc4223807d05d202b40578c7f07c617f409c85870a120df46ec40af84ea0f8c04c8ca8815b17e4054935900fa163c249806d0a962f8438b837d001102a603e82e9047241d410e8549226e14941f182a326a501f6054807d013202b411c904c815b01f404c80a926b20f8c654407d80da17e403e849305d202b483a877126b211241f18be106fa457c5e8885f0d0a528a056c2e91b764d641f185490c0615ba054c06d0bf201f489c849305d209443f980ad0152063c445825b29460c7a056c06d0bf201f489c849305d241d40b9877126b20f9c3d883e322be26ca054c2e90926094403685f900fa44e404a824f1319025603685f900fa124c1748771088e02549a38178812b4d641f1877109261ec40a98b6b012a4c5a03ec07d10cd02560a885f905e61af4358877108921ec45c0887f25262e64067869481030ba483a935917a60ba483a804d26b2199c4db8039a48a2b42004c14d05d241d417986bd0d621b1439386c10eca01f416c90ef08f202b402694a30152184c0e08153295219dc38e914d020202041f1829d001200e47488e4926b21efc3e08bdd17ca2e6c04a93370a6e43ac39c819f0c3e146c2b384c10cdd02b65eb8bd319722f3a054c2e920ea021e0269245010326149b5407d94b60df41c98bd917e201349dd892900fa02049ac877107c6111c998904e8103021c52d407d94b60df45ec804d277624a41c98bf100fa3cec0408087849e2d2a040cbe3009a4eec494814d05b20bcc3b886130d8a111c37b9347137a039c08f83c1012e0db45c4834f20ce272ca30407d829a0ba483a8bf705e61b1439386f700fa0df41c98bd917e201c48f0877107c6537c223809b25be0eb41ed85d7066e10f203ec2e920ea0e4c5f88771072601c4827866707262fc4174907517ee537c9ac407197ee09f4494405d872e0e4c0bc402d829e051c0aa8bad0bba243a014c15d081a4052006c00d005200b401f805d1372480456980710472049c4318b4707860afc1bb407180ba01c401f807d0f8e218c1e18ad3001a00a490089b9005a2d1c15f8e3080fb01c402e89b917ea01f41f180c9168e094c492407d95a601744dc8bf5058a00a45f685eb001a2f9c86883c3047501c602e806d10c60f0c0498b4700522fb40368863001a2f9c02e89b9053a316433086410d3e2f5432d870d0d6200fc0389201005a01f45fa848d173a161430a86910e72440c5878b8503d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62fd8403046615ac22382e329760a7403a8251166e00f481386c505d608e477d832d19a901d624c94bd0e4a09ec320803d20061e82008c105082a0f8c00894bb04660a742fd8279131a2d141b5927b1685004620a806f29760b24082823307c60a7419b899304a21ed43d98b2b142e2da401e80d3003a131c1ba80650c7e18ec32186e10cfa1ac43a98349068e0cec80082810aca1b2c0ce807503260044307433784660f8ca5d829d0bf60cdc0b481390512091c2fa84c7028a034c24f92670e3e1c942e1927b0d621d3c14080af266a06cc868433784660f8ca5d829d029e0cdc4c48953132a007495784c70e4a5014320874f0b86019499a81b30b910cde0a783e329760a741b5803d066e1c94320806508320dda19bc5fb255e12645b1816f888e403a082c41504660f8ca5d829d152e2a7c1128033066e27840a29353152a01bc1648093255e131c082872306d22a6433e8e0b02de064a201c23329760a742fd8e99131a2d14223844b0b5a161c5a1436b807a0daa1c1c01d0705100623982a287df286c02241678ce21a3a060c0c102cd00a6134802884830284120417da15a05f207bc2bd01ed0e9e30183a687db132432b43eb87de488a1f0c5cb033d046e00d811a83bb06d40ee43df847a0acc63542d186620a4e01f823d88f608f2136c293085a00041a1802a847b041c168837d268e016411e826d07be0cac9c543df875e51f2168c10702a6016457582d087b705140a0821c840712a4a2e40cd819a010c06b81fd1cd239448ff8d70819b080c33981fb019a3b0c8ff8db68407080c10480cd1b3a47fc756436b81aa112c3d042e385c60daa1c2c44b21b50dae4c0838506d50f66a0689dc87970bec29d421ba7ae149c10d422d839e08b207acd691c06392c71e80f51c490f1e261935a878b51dc91d43c388920e2a029c05314b50f0617a802a8763191c7d0439d85be012c1ec439792520e5652d801903110e462779360870b053407440b789ee060a036c06d016d0436036810c870701b4203421b80da086a1bfc06d08110dde0368516848301b4120416d80da05b20b3c06d02cd0db603694e6846701b4119414380da050a1b5c06d0cd50da6036865486a701b42e3435180da12c21a5c06d0c3901ce0368072868301b420d418f80da063a19bc06d07050cd60368630863f01b442b431d80da260a18dc06d0ad90c5e0368c46862b01b4528430f80da1fc2186c06d14550a2e036828a861301b440e42f780da5402178c06d19ad0b96036864885c701b4a4542e180da507a165c06d0fa10ad6036932e856701b464342a380da0e72150c06d0fc10a3e036878e851301b4418427d80da210a13dc06d106509e6036883484bf01b4417425b80da20e2128c06d1079093e03687ce849b01b4400424780da200a11dc06d0fcd08de0368804845f01b4414422580da205a10ec06d1045084e03687cc842301b4413420f80da20620f3c06d109d0796036885083c301b440d41d580da1f4a0e8c06d0fd50706036882a837f01b442641a980da21aa0d3c06d10d1067e03687d8832f01b43f2419180da21d20c4c06d10cd061e036880682f701b43eb417980da207a0bac06d10d905ce036887282e301b441b416980da20fa0b0c06d101d056e03687ca82ab01b4432413980da1fb209ac06d0fbd049e03687da824b01b43f1411580da2052087c06d10f5040603687fa81e301b43f740ef80da1f22076c06d0ff903a603687f881cf01b442440e580da21da070c06d10f102ee03687d4817301b43fb40b380da1fd2058c06d0ffd02be036883a815b01b43ee40a988ca4562043c29900550206000818d005501067988ee50f3e3872015cdb91b92074c6b080811b8e40043678ff9010e08e40008c3b00563ffc6c8802f27ce06ac6cf8d870392072c25b81ad03ea0894265828f0446061c7b384db018209d2015cdc720021b2c7ea800100da140c015833118663d9c197804103ca0ca2015c503010237240e980871ac2371c000806d0c46367c80e8d871c8a00ac6c881ab03ce072417e822303e9021e00080871b82155c6e440879ac2371c80086cb0da60c0c00080870762074c6e48dbf0a3202a46c881b309ce12f461440a98102371c11c80010606358461d8199005e367c80e8d8702d212dc33784d306be36f2043cd611b8e400436887190a9e00046e181d3020e35f46e485b50b323fa49d684930846091c1708c0e8103358404381d301da370c80086d10eb2369c0008dc90ab208244ab80810ae9021e6b080871b2206cc6e340879b4e00049f38d8723ba00ec25b8dc70aba37040438027078a0102013c34b00da009c1ce835f035a06ac1ae84a5039247d421b84e4808335841b183730081021e00084b7186646b42ac8dc88083494c6de402b89aa05ac26384bf005602a46dc402b8056146c6e4402b9b3e131c0d9802b09aa021c80e8db91b0e0c2c3c180410f3e1b2c2be81411f9e068492881bf04be1592043c4c7036600ac26a8da7031236e4043830b0f06010434986cb0d663f3c68e925081530c0c844830a810f131c282830b0f3e1d9c35440818a560ec46df407d803202a2037c1db297642b41a84039868200ea018c27100b209b2016c471006500261c98009005a0c1ca0e9074801300b411c800900da3c3c1f18039147e214c5d68031121e) (ReplayFast.packedGroup 6 0x2d2c04b80c8852704c41b04097812e01c40c4800d047209a45d98ebb0dda1b045ec86ad21da4c2c5d0424b80e2032411c8269207104c61ad8298813b0c1c038c49317ee04c41b483e329be01c404e8fe7075a2fac1b289bd22aa1cfc149413197ee2e241258b8917ee0624006814f14b604c42628929020a0f8ca6f823500750da60c4800d17ee053c1b4837102090da65fb8a5b04ae2d2a125c24b14b50d96006818908962b5c86d82bf16950d5e11c8fb50ee10bce0a482f30d82194ca5f868c85cf0b9c5fb4353a1aa0e8435e4351865e0112003c00707050d2e0038400868f001c1f7421b800e086a006c0070019009e0038026821b001c0864273800e09ca022c00700890d06003836c867b001c385433b800e0d5a049c0070125059e00381668673001c1a94337800e0d4219ac0070ae10cce003834a85db001c1764327800e10ba18bc00706810c3e003833c8613001c62b42d3800e0b4a181c0070ad10b9e003831685c7001c51042d7800e4eaa167c00729fd0ace003942c8547001c94142a1800e0aca14cc00705450a5600382a084d7001c4ca41e7800e079a133c0071659090e003890a847b001c5d14237800e2d42115c007125d08a6003894a83db001c4e941df800e25120b9c00702e505a600381688203001c08041dd800e23c20edc00716b506ae0038b688343001c49c4185800e24020c0c0071129039600380e481c3001c070417f800e2dc20bec007128104de00387908213001c3c940fd800e307a07cc007122d02fe00389c8812b001c4ed4087800e276203ac007129901be0038c1280bb001c6024059800e2e9201fc00716c500ee003803e8073001c07c403185ce00cc56482a905862aec7a38afe80132bfc64a810e800f0e3c01880090072001c01d81db16fe4f9c03582428077060401c403180ba002601d823d00b2001c01880390452002403784fd134d01be01d90ad001100ee0c281df001200ec27e86e92a52002201dc47b03d900e601d800905ea001c0188009072600e411e82d70bfa0df4859405d800e3f34004403984ea4a6c1aa4009807200246288c6319aa30cc63d92ef0db900e60038031030600ea003c05d000e1a9c01c405d8c064ef400381db007209940bf82f506fa016411c806f07260c9c02e807500a606ac0be8d5d187207d40118b77017e153c02785b1052241b203ac393000e01bc01c823900b209941be81db05ea377402ec2e1066a273409b802a8073001c0ed86030071001e1be832b000e021c02e94c500ea0254470808700764f9c78783e3072612ea04ac73d010f01740038393047a09ac00480871bba0772043c37d0652180c9de405d800e08cc184860306fa0e4c312823706560c0c13580fd001237dc0ee40078612001c02e818305ae0b3c2a4822a80bb0df4003832b0342060c6198008800f001c004805d244200ea003c07500ba00ec301830909b602549358007010e41ec1a18000812b52ec2d4856a80bb0df470383390aea08e46b6805c80eb0c2411b8075012a31441848603072635e4084862500a20c0c9e98df6846f0e9c01d410998a20e4c08489130dbd0426a5d8c5102120e4c11c8095066630cc14a91d082130df41c9810912260cac631800919c5042604a833f012a08e403a837d07264744084823726b217b453088af22de058211bca47114a046c11b4109847201d41c9830923a253f404a837d0c0608f413382e30c9e0c3c14c8a471482256450f873b0b7a19745228a430a46151c0844299872608e403a823d061e47441be93590bda29844b194a3009a491414c4095847201d41c98009147e025452a430989fa077a04ac09504d5068614e81a083bb08e4132826700120b840ee8ae500ea28d4888874102362b14a3582b702324e0a121c24305c200ba181d4f504e90a66706805905c1007e00f801d024902de05b81d6850f23d413e801914390a16090812683db08f432841dd843a084c1f98308810f0b5c04341a1a9760a62017cdb51b6e035c6d48c3703ba00ac6af81a1033200bc7f88d9c83bb035c6d481dd1abd06866af8d8f09aa06cc6d49001245a1b2c2818fcf0c5606820b5c0a11e6200041a1830b0d963f1414281ed1dc90106798802b06860c0c70e830b0d961b547e28639050a0fe4772804102d6324c03d8364850b00ac9f3803b0c6a3ad20f6c02b1c3a3cdc0d982e082773fcc09d828703d904ee7f9809d0a9604ec14281ec85d7179c26282eb0b8a170c3b1856085d7179c288874d0e961d943a383b085a3435c23f401b803600fa13dc4c5020b501495785c51911022e26185ef07ee022c3aa876d27864d82045c6450cb20e2408c919680370df459a82eb07262cdc04588e504f60fcc00d810481170e4c0458b3d04f62cdc168898b02c62a52045d0ef05a2262c1758b3704f601d404683f1259a1c94320837d166a022c34f42eb871e2cca168c71d05a2105c59942d185a230aa140c52d190506761f38537167604641014105966e04144e0827a820b17c42f5808d00ea2cf2045c03d152900de22790810e421d1c80b871f0d621cac2f582db220e347406994150b061ae401b85a30a36022c1ce81050881064e170802a820b012424140838e4a1d3c320801d098e4cd4032833b070e172203ac233010500461f194bb053a10541198105002201d44c593531325)) (q (ReplayFast.packedGroup 6 0xb1c1338099007e112406c808307c637fc38f86b10e1a47a487590f503d206641a786bb0d0216da041c85d0075012e01d82f50096020c09c945104f9020e025803b05ea027ca288a1d00060a7401d82f5013a012c04f9451058e2cc404183790131020e041808e813f00ec17a809d053a012c4cc82c91312000c04c895306f22634041c91301064aba025c09d01320a74001858f09be3d44065838b088e012c4c890ed05a9012e01d82f905ea030c01d82c700060a74065809d09be3d4404c82f9013e012c6a484ad1609012e2fa88e31602012c7338379164d027e01d82c700060a7404e84df1ea2026417c82f500ae03ec5948d1501ba0de419b8feb1dae3c3c67e809e81f70274065809909fe0de42c1803b05ea0a7400183771e1e0f8c95783c50e3e1c94358874f022e549416b80cf8916060a065c09d00060a7426f8f5100760be409c84ad015d027601d82f50006052c0a7824f02d204e4a2882c704fa0a2426f8247013a514c3bd874f108a4cd404688d904f10276223934700d9026601d82fb05ea0a74001809d02d205c409c85f509de5144163827d0512321416d85830ea61d243a580fb07921c9c3588747088e01b4298949901ba032c957810b029647a4127809903d244142a1825e819714c41f185510ae6023204ec003029e0274065826b131e13bc067844708ce16844cc40cf800609ac01d82fb24f6266416a84df0732144a065c03b05f212b204ec003029e00ec17a829d013a032ca2880cf04ce08dc01f817f0b06036402685eb23ce11247a8871f234606cc8d540cf8006033c5aa83c31699033e277811f0ea6033c6428b66823f000c2fa814f0e4e1bdc24e90dd088e435a067c04d09de000c2fa814f0d6e1d4c64291d30a221eec3de8b3109ba0b6c06c858521d61ce41e681b30a3a12cc187828108ba12bc2a983bf042e1512065c0030076053c04e82f905ea0b54135898f132226242fa84ef01b2161416d895301961d4c1e690c50a6250e404640cb809a09ac2fa814f0e4e190c08f849f154602241f180cb1105027614e82c7059209ac4c88d0d13310266127866504b502161bc898c805304341358c59007d000e01d8a9f05ba08e40d5825106e22db40148085160e000c50b93e92a1e23bc4c981891fee0b140dd408580520dc45b68a9f05ba08e40d5825109e2012c3ba8d491fc21d245958993203631cc06d902b0b9a2cba001c08d00522a7c0d5837116da137c16e823904a2285c0bb9479108a23bc3a4815d01321ac418085cf211a44140e681c703d23b5c06780851656000c930899300aa2d82042c2af23d100a616e802906da285a014c29d153e06ac1b88b6d04a200a459582c703120df41c14029953e06ac1b88b6d09be17a450b809d0052190c3a9933523a602145a2409d953e06ac1b88b6d1a922c1c50b827705aa0b7404e85770549027616e823911b20272014ca9f04a206ac16e837116da35245838a1706fa09dc16a82f9047200a447782a5028e15243c68b4f09fe0f2c9fd812b825646c2014c029083e19441968338870706ec032437d942e0b7411c8251003a00647878b45083e23ba0ddc4df037618f21b8c2dd04720dc41bac0111e1d0dc650b82dd06db05dca3c941d11dd0b760d58251142e0dd454f803b05fe0bd41b888ef04d2098c0468b1f0bde131416e853907062d3c277804d218a117c3a6874b0af61d943a385610b5e2db426f8fe10b2a164c8c8899306da2d821b8ca9f00760dd417a8251142e0dc400c837d01090e0e1bc837086fb09440a381ab09de1e3432194bb0ea632145b6437186ea0dc45a281ab142e131c54f803b05ea00046f581b51ad50dc65a2837104a10dd6017825106ea23bc00c8a1686eb41c4128802f168a0dc600e8a1686db2c7c0fa836d1656160c1b8808d09121d3c6428a9e86e307d41b68b2b0b0617a458f82dd03c62a7c5ac84df0a8612121b6c2c701bd050e0a1814d0bba093a1b5c3770586063a012c367001600921b4c4c906a1092626285ba81cf049412480e686cb021c01e80e4843300ec7f7821886af024c46588c7098a053c082430f861e05fa19ed0db12d10c3e13e8b6d26c62d52183c10109be02c2179c2e7007a226426f818085cf065c26f82948497044426f800c83133ba4128416582220c3c264833c823309f400e8a1c822300ec047c07117e2183404792991251023e047823914b63c3c1308bf700e210445f8408f807604441f1807117e2320408c80a100e22fc4047837b05cd023e52d8ad700e22fc40c4826516962e24047912108ea26f2088c395005e04445d0824b05ea0bcc0388bf102ca2d72179c39504960bd40158b4b137a0afc56b41118232092c1ca8189028e04445c4929d05e504460388bf1031200341328a5b17ee131421381111bc10bce5a58277072a01c45f88b8903d64c2c95c8be317ee10140f88da084970e540c4800d176617dc1794119872a00ba038c097072e025c494800d0312053c03883e3255e0f1439181190ca62d2c1db8a5a80e3025c494800d0bea062418383c50232448c11c80710496181c04b85730a923342183c0971252092c03883ab29b5092e12589131766025c494929114b5092e5d9823926b20f8c1ab409780e2106404b409d805209a419683392069025e1258447013a2e240388493266226f48278f3b17c6) (ReplayFast.packedGroup 6 0xc15b944126a644a409283e50892049c01fc1e3015900de0018591032e00fc26781250a4e183401b8295260605ec261804ba052084a01fc591032e000c14a80bb056e341c09282b512561b0c3a7838d02f60e441bd819e806f16440cb857b0b0202b468a819f052a32b4683838d024e0494820817a80530b0c000401b8a4e0baa001c037000601f400d860d00520dec1c6929908da08dc00681dd19020ff428581da806f000c1c6800300fa006c2368c8107fa183494c837b006e00a444f8a0f1422142c5094037800601f400d846d19020ff4306929906f600dc267808d098a0ddc6f584df064d00de001859102fe01f400d84cf011a183401480370bba02f447a8b5f084e287201bc029000616444cc814100fa006c267808d02fe17bc50e837b071a2d541d48110805300dc0018d07005100de0018029099e006c01b81490b220a2c0b4827d0bd23eec361874f000605a42c8827d06f605c42778c85044900de0148003018a093a014c08d0006164413e8169048e13140148037007e04e42ee824f044a51e426f82f51eb900fe001803f088e00a46408247011a05a42c8827d0bd2104c20783fd049e09e41f6825a805300a40014037848e00fc04681690006164413e804b0053006c01b824700364d440468169098a00fc001859104fa00a42cc876e809713142238c81205e0f8c11c80010b3e16748a88844807f02340b4804b048e1314000803f05ea02340b48247098a012c01f80030b2209f42f4822500da137ca92824f0e961d1c78785a507c617042e181a4809700fc046804b04f205a42618003053a40bc11c859104fa4a34236837b049e3ebc0b883f70b3610a2036c0030b2209f40b4822509be18342f4804b04f2130ca92874b0e8e46444bb80ae80970e34001403f82d2000c2c8827d0036089426f82bb033600de0a481428053006c0b480030b2209f42f4825d048d003e007807b20bd003e0a78036800700fc0148003044a003c45c808500fa006c3038029001e22e4001803f0bea0dfc24593bd2a22515c54d400f80fa006c0ca8029011a01f400d815d000608940a7806d0266003c0258077a83a2dd2036c08d00fa006c0018029044a00fc03690810e4a1d3c13189e102da431469e406d80ee01f400d815701c6111c014806d21fe5382042c08d014a278203bc029000600cc767844b153a01f403b801a80fb0ba401d406da9760b34019404b807e00a4001822504f6278201fc093005300ec01c804b008a000c0b4802900da08dc0268085012e02342f886d9001a01f40ee803f0e4a190434f93ed021900fe001804b02d2053c014849d088e041c1358163284605fca56803e80fb01140a782b300f9025e0b4804d029e52ec9f4817f03ba058c1a3826b0c821c948f380a9007d021602581690052000c04294bb27d205fc0ee82cf0b1502160b4804d011a0b4c2f886d9259a27040068725003219040ee869f1eaa0432036c04b008a05a4014800300da0234a5d93e902fe07740b1826b052e09cc08d8379001901b61bc854f009601140b480290006003416b83f1003a176c0008345062604340da81af06723c0c0ab91b6809700a4a5d806d009609f2041c3f1078d01c610c844280db01c400184870b1e00a4025813904f20214127806d01060fc4437808c8107021412784df01064d6c0a884c3084a006a036c447020601b2041c4df01064aba042c4df0bea5024041c7250e9e4cd4123407189be000c243858f06f2020c0b8813900e213bc050814b0b424d5c03682f707ea078c04640838b1e012a038c003090e163c01481710272093c2778153190a03fc3a580db01ba1d1c144806d28a5012e025847b009600a4083404b8006012c4cc84df00e2111c041898f21ae5362041c003009626640418071088e00a48768989055e0de44c68953098e0002038c99909be053c03840838096266426f8003029e5344038c5a1217e13bc4c78953098e0212025c003007a3504025807116ce112c618828702320de404b40718096000c6a0835b00e213cc59840718096000c6a0803d0bea053c15690db06f201c4806870101064abc392864102320192041c3f107ca023479d8b5e8097000c6a0803d0bea2d54187804d0c361a7c14083e322ba120419a402980060a7402580e30052121c041827d05aa436c223844b16ce43b42898b55069e16ca041c03b05f649ec041803b0592000c01485f500960be417a829d0132436c2258b2922362c1402b809d0c821c9491d83e3086a02341fa83e711da2d5c81b84d8813b285401e80651fee00744768f0f082e2d0a04cc2fb05f20bd414e8289015e034c2c2942324561c7c1a786b1225e43ac0e081990b6e312435d837902760cb2041c03b0052012c17a829d0006020c04c84ef013a02bc123844b19e213141ba808c813b00f486d804d214a112c1018a1507c615d4a2d409982e20e145a6408380760bec93d40298006012c0a280e300760bec14e8169021a020c11b81630d3e05fc31e82c9202e099c014816f21a5020e01d82f51e1e012c071810d053a000c1f18099007e035428f8d530105026601c804502d2000c1ad83790b6e003418981630bb6020e0bf80110119012e01d82f90132012c135803900ae020c06e846906b60de48258ed707ae16da041c039009605a4001803b05ea09aca28817f053a))) (q (q (ReplayFast.packedGroup 6 0x34010803b00723c3c1f1818701122954029923b029e1c84392944d0d161d3c527850d18920bb40cc950f053a06e2044c03b0222092c267806300e6133c2ee80032a0a466a042c0211b1a41e2039c37b00ab0c54039402180aa00ec9f38021205e4074027800300f71bac03d80b51e3a06cc76f407b8dd638541058df08043021402a82a100423c3a02ac03b030601ec17a800327ce0214a0e83610916111c0358079000a00dc64e846108f60154475803480f74f9c01c81cd039e00ec04283610006060c027848b283a1bac03d901d04720bfc17e80b71fa209b421682011dae0834219858d28f602241f1808d0a4e019c4b48097898a0252033c53500ce0012046c31b006a0afc01e8e148113013c64788550aae0ef41fd8535006a03b2042c0390076022417d822d01120a8478786db27ce37dc035803b05f60d7c042927b076641640c1910518825412042c03b019e0224150803b05f202149f38f0f06be060c7f9941d08420ee41bc8c41219e0a6c253408986be021401c81cd00764f9c04482ff05fa060c80e822709ee16d40278265020e000c76b826d08760de410d811081134f9c044807b0005022678786db27ce37dc1af810700d60214a5d808d01123754029408981020634044408d882a04c4827824b1bd10226707812880f70fe4027820700f50216236803b0c1a060ca0e84cf007207340e793e719020e341bd86db06ba37dca82806b086202da03ec417000901ee0008081057101e60019479063101d61ea8c7a80e7256c0228a4f14b6407c0c34069839200e2033c89100ab00dc15f90db1292015449f4049930e275ca018094806b27444ea83d9010d001e0498aff13ee029457c4005812600d400280750582000a002c09300ce05f40038005030200d403a81df0bd6112401b814f23ce1c7c35887210e8e1cac36393cd01f2012423d8f5100d243ac7b8824280d306cc71840498b020a7416385a30486000c29386ab0452122c0c240358126001c033817d000a06041a08093000e019c0be8005229a0602002c1df006e00f406a844b000a08ac0268071064100160ef8363006e00f426880f90896035409b810902c601d423c8071091a316419090270486196c02380490d6e161439c90eb0e1a1d4401a842b0dde01e400240678076118401b800703be053c049807306f20d84115834f009a01a40c0803d02c6019c03a863b0c7a161c038848d0d621bc480b902d0006090c0d6836f05ea034c03585c304fe07ec079406981ba01a2039c00708c20a4a003c09300e601ec07c846d267e00342678037023a060401e804502ce001c6b5407b806e01cc1bd822b009a04840d0859100ea11b4049814d0bda3d243608703071a4914006818102b2341c06e812d04523b5c044939280e7024c0be8073030200ec683838d001a18341bd80bd05460ca4006804502ce001c6ed40738b2201d401b803d058a113406a837b12d608aa038c2bf0005012e2388f70807f253c2c88946806f012c05d8071006e03bc03e8197057a00fc8948134807f01f40cb804b01760a5401b807300e200fc056807b01de1814208837b033e13bc15e82d922661a5c1a98d1680f7012c03d819700fb164409a804b017601c401b80ef297a084a03dc125052a02ec01b803f015a03bc07b8d1680e300fc056803701de112c22681350b22065a025c213006e03bc01f80ad052a012c09a85f50896508c243871f032e1c3423c848d03aa24f4881404b8b22065c17382950bd200dc07782c5007e02b422691910ef61d3c2678125108a056a01fc295007e0dec0cf804b099e04941c6817b20820a12025c295007e0dec0cf84ef006e03bc1098591032e0b1417380bb00e6437a01fc295026a00dc077831d007e065ca6481250096067c03d83e300e101ee01f819708c60ed401f8197006e0a54077831d026a5324092804b033e0eb417280719556056a025c03f032e118ca648125006e03bc18e8135052a0de41ad817b24ba087c94f82391e1d00fe109803701de04d42438294806f00fc025807b006e01b620a846503b23c3a01bc03f00f601c410982e7032e000c1608037026a0a5405d949d00d901ee03d8197068252ea03dc58f00f60b9c109407b806e04d405684490b02012c03d8607277a012c01f841508f638ba03dc037026a000c05d831f056e425a036c379033d012e0018037026a049423d806d02ae012c0cb8527095a02b4224821305ce3ec2036c003024a012c0cb8527006e04d401f80bb056a48248988127015a0ffc06e846502464322025c003006e04d423e805b03aa1b3405d829f00960b949a9404b8ba200dc09286cd063e02ec91c86bd0d62000c23e805b03aa0a7c22d80ad0e7207a4a0982ca807f000c14a817b00da00fc0cb82cd04660494261800108fa016c0ea82a7042500fe03d803702f604d400182950e9a1d9401f81250a4e0fc4261855f0b82012a01fc7530e4e01b40ab8037052a04d42fa803f092e112425680ac807f01b401f810b006e05ec09a83e3092a0f9409385470ea61b940ab81e3015a427c1cf812b07b900fe01b817b026a01f41f883e5024a049c03d87530e4e479c01f407d806e04d475587250e9e01ee2c7817b052a084c173933502b501b601b80bb063e01ec036819680f705ec01b8135052a1744119821f024901b601b817b026a) (ReplayFast.packedGroup 6 0x126008841505c6008c20b830d07fe0f8c02c8049021e0de40d48aab02290126008841507c6008c1ff841705c60164024803d040601341bc8c07126602945334059812a0384037800500b20b6c069837920420172024c49300460f8c05889dd0092053c02989691556271203ac96901622264a4389c480930124058400b804238246b7800b23fa32c201fc53709e20b7c2424017828204fc01b4011881e005c008841501f9004603a801109be02340424011802e004420a8417007d01860108fb68023005c008840f07c6018420a819080eb005c008840f00720ffc031816114d20bc403d841f007a29f445794bb01220b240298a3914c20b6c0698310802f00442078075002e0114178807a802f01d4008801700060b1412b852700fa137c26281b080eb005c03e8017081e00e41ff83e300ea131420b8937129214dc23c8003091a095c0298d25125a0f4c3b44075802e103c20b88ae802f153c008840f07fe008c1f18241002e01d4041816114d229f401e80910c02000c03f82bf00f2414406a927b14e1020e2f78241098a0984030817507d601fc001407582e60114030c0610005005e162801702e6011400c826100e1005e2f382c50662137c03d84c504c201c40d88019002e1484147807502e901ee0b0803d1ef60de453040758aaa388c27784eb09da0c12008c40f002101ce4ee806300e6021a008c0230022105c4494011804603a40f683ff138e258c00c842713aa0044017807105ea52ec0d180028023008c0f689630472095400889d700e7137c0424071878200ba02dc021140e231202bc0eb1ec1008e0118003074a06b40fb807b009d008e16381ad00060b1c17a81f700d6008c02181fd1be2396c0d98e6e8013002401c40538042382a01ac00521b600da013c417006d009610380010056074c0558209004a3b32009c009005e0cc40de80211e863b047ae90b50615002601d80270012028401a82f500a6004c02ac0010006383c2e94053804e00d417a8052806b00d40138f0f07fa01d201ac021013200d417d80090a9e015478783550012153c287862707a20ce202ac1c9006a0be4013905309b201d201ad02f006a004c787402780760084013824b0b220a6462480551e1e02740094055804e092c7b6803a804f00ec004854f004e0f8c02a805b05fe015c17a807105de0c5471a407187c600242a785dd046a29b202dd03f0011015e98f86830b2201ca02ac0090076003401084c51b1a3d7417a82ff05fa023400081110b220a6427f8057000600846c68f5d025e0a447954027801200ec0068003004e01542628f5d05ea174a02ac00300760034010818700aa1644300829914aa312491d81990e3e1ac493d8f4714a625f45184055804e000c004800d0bde153c08882c10a4e06c4176837b149e474c3a692fb0e95009e004854f007600846c68e972a0a17fc02b82990b22177402a40138026016c11c802700765294044402780b6004c0e480090472153c03880ad008a0284010803b02ba0c042e7908d294a40bca628ee71bba0c4c05781b50106009c1b99344815f011401d815d0042393470284df12d2045451682f1042a067470b8a6f051a1362056c02124b20212050c54f06d101c6000808106a1016e00980a10392016c191828d000600ec247826d049604441608dfc80b7004c01d94a5037a016c0444013839200242a78021015e108405a80ad253602ec044801328a200bc0c78071016d02ee004854f015e108401081c9016a02b494d8a09017502b617e80ac817700242a7802f1e8202de000816b02cd02d605780090a9e1084010827525363ee40de80090a9e09d405a805b9e82016a05ac0090a9e09d4a5d8088815f00ec0e581c9001240bc17f82fd000604bc1368201001a06b426283a50d1102b601084f904e10026004803a8153011426f8507067a0452011c2090921002600480a905ea0714011807580060cb403a845481530024011803b0006122c0fa826c813f39840558d9680b73774010802b0002390c61683431d8a49e41b380270cf20d8c1b9862124a63d92029cb231ece06d419f8cd88013002401d403580420262004c00905fe0bd417e802300723774001826d065647c402b812e803f019c01a831a801300240ab80c30046014c031801f00b5014e004945100c6008c2ee801f000600bc0428255067500260318023001216447878085094242dc031813d08aa31ec0fc859902ca043c297867a801300e403180230042014c00e805b013e0214235836509be002204fc021294a0276670809880b700841aa8d95005d014e03180230042064407280ed065e014c00f83551b664a6c073405381ca121c08781450072008c1978021294a0a7416481e501a6244c95792670e3e170c27786b10dfa069a011c0230076133c029859104960214031405380461644088824b0076133c04680628047016c02982330222000c1608039037a092c01080890542008c000802b218e3b2a029c05b004200ec01c805329760bd4670943918920d2c82c405380a604441258089011b0084150808c8133312414c405b8042016c125811101120a84031808d80060b0471d405b88f22fbc02d803b02aa053c00685f52102450c5888021091a382c14c405b888e023402d8021020e0a640d682cd03850236223829329c5022612580850496)) (q (ReplayFast.packedGroup 6 0x1a000c0011f1a38ec61e8ff520f5005611a90428027080400982910ce6082c7ce818b1ae1004e038818b1d5e3b32008c0030026004401182f5002a080401182f50182060c113826504c600e40078021039a3b5c0498033098a1794465825315fd008e20a8fa88023008400182a1203a060c01d82650e7e003c04982011b5a131401880111195004e009818305fe0bf41dd83ff077200e411381cd09ee3b5c21c83ae802b08840e681cf0069004e1dd84151f520eea008c26f0055003e0118011009600ec007896300260e9451c4013809600444f88039004201140098507002a17a413b94530ef61d3c8e98e0b14c1008e025801113e2012400580450026141c0078963002a17a401d84471ee228e469982db055e008c031802d06f2298427791d3090a1d2c2a890688047012c008803b001e258c2238f71147201244f8800b008a004c28380150662010c2a7806d000629c42bb8a27193e07cc0f5839b1e5639147904011808a00542f4800f0086012c0248023002200cc26f8379066625741f480d10082257a008c0450046005401e84490bd2003c021804b0092004c0288d9b06f227ac026805300c60fd4008820280a700ec036804880a3000c00a803d0892111c02483310076010c02280210016137c160805100c615dc0368a251ee228dc0f981eb1e563c847228eb080a30fd4016403d807a008e126803b001e008c11d403d802a003c0248045007a00cc23d82d11a0100f6022940d00050056009800f12d200ec01189f6801f004c0078115007a27da007c04b00a2038c02580130086011401e89f1002a401c3d287a7001e01148408721202e2794001869b13de0b448b689ea80a301140b084870499012e1c68049809200240098050809300ec2678047803a011a009c03b0d9a004a023c00913d1004e23c80470b22004c031804300f216d4001804305ea3c3c06b802524fe00140194047a9760bd41d940438076010c011889a808700dc43e889b007b00ec004803d00160cc40108f0f04720bd400182bf0a6a01840388e0123fe38b2020c313069900b642e8f78804b000c03f825901ad003e158800e803f024c46388cb1556230200cc01906ad007601d8013251a000c00e803f005e09d400f80a11bda0bd4015820b1afd007e01f8331003a00bc13a82f5002616440048aff066200ac13a800305860aac00f832f0612012c11e401f80060b0c19880091bd6167c0168de6803b0cc401240138026007c00e83310012024c01983db242e087c020808b118d00fe198800905c1007601d801f00260cc4004803f003a011401989f107b6087a00ec03f003e004c05083310012010c17a801c808700fc00f8013066200240218033028a087c04940438662007c00480330662002400980a1000600041618af90002000c15480091e8e2ada00ecdb3003a0106049803307b6087c10e403f8662002403b401f802600ec00f8041002600ec00f803f074a0284021941d1afe00bc17a8001000607c40ff8da28087004c12b8002807f0e94198800901265074020801d03c2087401f820e808350741d283310012024c4f289f113c600fe8658002803f0cc400f80258012485a00fc3310076004c050800905c200bc6f582f508f600046f3859f229a001a009c03b00260f8c1988009222e2ba40ae809b003e00cc01282f5018d00960048303000252ec00182c315fd007e1ef9154802700e4198800901260cc40048025065e018c198800915ee08442fa9267255e007c00e83a90b861c8c38f872506260f1456f86e10e1a19042db8337008e0d24009834f15e21d44336402595ee053c1084007919a001c117401f803a46e2009c01d00c900460a784ef0dea51340898358801f034c2f4844f0cba003a005c03b000b105c0058005066200440108039037a0094001401180b60202005c415002200fc7a382e3000a124c011830d07c6002c0cc801301be000c033801f04023104223849b0e421a2c02080a70582025a020c30d092606dc0dc856305e602a418380a50129004e1f18023002200fc20a800500063d1c005801300ae0bf413880690445004e01c8069039600d406b820b0026000470e804105e500d617f815e80170b8c249802124c2013c01c80031892019c00f852700e900161ff8011082a00fc01183e3053a0bd41648049050600142238034800b0bd4002800b00863ebc74e89571f61010e01080f50366027c179400b85ea18bc0f740058772272c1a7806b000a010c11f855900f22aba002c003041201e41988037000a2abc122837904ae0f840054049807e000c16482f5053a0ffc008841500460f8c01c8035088e0ee4620839f0a260d3c0248079005e035c009807f00e60c1c00c8d8a809300841988037000a0914066837907c211aa01ac2e3061a126c3918653009200dc002803507162262024c03905c6000c2498079005e035c98e801301460c1c1db80a8807f105401f8f6d082e00fc01c847920b231fc0d6802100d6075c8b18a08807f00441ff8023082e1054024803f000a014c0b184fb03cd014e0438101017e02441c08044807f01240088023082e0c3420a849307fe0f8c26f944d007e35041bc888d137e270c2138332807f00440118417061a0f8c02484df289a105417183ff00b2014c24380f101da02e40e88583007d01660df90e50165) (q (ReplayFast.packedGroup 4 0x19fc466400b80160004787400b8002004c00580108027002c0498003003a011c56a8001001b095c124400b800232fc01d800300160004a87803305864fa40c9400b8076003400582f51e1e00461f18417001e485c00c802e801b00ec00582f505f2163c04980031e7e007418185df15a24ecc56a400b80760bd4787841500760bd41e7803b00060bd4170802f0916544a003c419006d0006003800b00760bd40008009003a09a4007803f0056024c2638deb1ad61b746bf400b80760bd4006914d001a0004004803b05ea000c047800b05c20e9401582ab1569003601d82f529760004004803b05ea000c11c808f002209a4267826500260f8c0c9800d0bd20b0c1b5899d136e4aec44540138076004426782690002023c00482ff05ea0b842b789f90649004601d8001011e0bd4001800900660c0c014400b84c609a41d2895080030004003c6a700750006001802105ea00540008415081e003c00583e3002208e4009803905fa0bd4138800f0066128c00b8c4903ee007c7a38253000d00860118000802b105c000c00300760bd40088239000209a4132800f03ea004a000c003002200ec00a800f05ea08e40098039000600ec17e82f504e2003c00884a303ee09dc7a38001005a0e34010402d857e0b040278c8f00be0152010c0330586) (ReplayFast.packedGroup 3 0x401d8003000e001478740078012000e0008007071a00ec003800b1902111c817829d099e16440498003003a011c56b8ad504ae006a005c007081e00ec00384cf08260c5a003c0011e1e00ec0058007045e5144019800d003a08440bc8025004d003601d800b000e08bca28803307c6024c10e85f50006003c118841f0766078401b84470745001e005824d0126000c003800d0421001e20a8003001608740bc8205000d002e0008f0f00260044005401380023c3c20a800b8016024c0018001001e0074023830315a22b5418b814f04ae04141f180c8801f3c3c20c800305c2003c01782552a26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31607 : (runProg 6 (evenMask 217) (s31607,get4 s31607 0) p31607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h82 h84 h86 h88 h90 h102 h104 h106
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u106 (R u102 Z1755 102) 106) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s31607 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4768 u84 84) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1295,(R Z5218 u84 84),Z1295,Z1295⟩,⟨(R u106 Z2271 106),Z5834,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3294 127),(R Z6921 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),Z4906,(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨Z1471,(R Z5311 u84 84),Z1471,Z1471⟩,⟨Z2401,(R Z6136 u74 74),Z2401,Z2401⟩,⟨Z3515,(R Z7123 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4988,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1655,(R Z5419 u90 90),Z1655,Z1655⟩,⟨(R (R Z2855 u115 115) u117 117),(R Z6548 u98 98),(R (R Z2855 u115 115) u117 117),(R (R Z2855 u115 115) u117 117)⟩,⟨Z3716,(R Z7458 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R Z5086 u86 86),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,⟨(R u104 Z2061 104),Z5612,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3127 63),(R (R (R Z6746 u68 68) u74 74) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3880,(R (R Z7731 u116 116) u122 122),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4793 u86 86),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1369,(R Z5237 u84 84),Z1369,Z1369⟩,⟨Z2293,Z5870,Z2293,Z2293⟩,⟨Z3326,(R Z6973 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z565,(R Z4924 u84 84),Z565,Z565⟩,⟨Z1502,(R (R Z5337 u86 86) u90 90),Z1502,Z1502⟩,⟨(R u104 Z2491 104),Z6264,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3560,(R (R (R Z7171 u74 74) u116 116) u122 122),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z742 79),Z5016,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z5518 u90 90),Z1788,Z1788⟩,⟨Z2966,(R Z6596 u118 118),Z2966,Z2966⟩,⟨Z3759,(R (R Z7595 u98 98) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z1046,Z5128,Z1046,Z1046⟩,⟨Z2095,Z5671,Z2095,Z2095⟩,⟨Z3199,(R Z6813 u68 68),Z3199,Z3199⟩,⟨Z4173,(R Z7788 u116 116),Z4173,Z4173⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R Z4824 u90 90),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨Z1398,(R Z5260 u84 84),Z1398,Z1398⟩,⟨Z2344,(R (R Z5992 u68 68) u98 98),Z2344,Z2344⟩,⟨Z3395,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z610,(R Z4944 u86 86),Z610,Z610⟩,⟨Z1518,(R Z5365 u86 86),Z1518,Z1518⟩,⟨Z2656,Z6406,Z2656,Z2656⟩,⟨Z3616,(R Z7341 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z760 15),Z5048,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1833,(R Z5545 u90 90),Z1833,Z1833⟩,⟨(R u63 Z3036 63),(R Z6680 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3816,(R (R Z7649 u98 98) u116 116),Z3816,Z3816⟩⟩,⟨⟨Z1148,Z5168,Z1148,Z1148⟩,⟨Z2198,Z5744,Z2198,Z2198⟩,⟨(R u63 Z3237 63),(R Z6834 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4575⟩⟩,⟨⟨⟨(R Z374 u24 24),Z4864,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1414,(R Z5288 u84 84),Z1414,Z1414⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6071 u70 70),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3455,(R Z7078 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z4966 u90 90),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5396 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z6488 u118 118),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,⟨Z3654,(R Z7421 u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z792 79),(R Z5068 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),(R Z5577 u90 90),(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118)⟩,⟨Z3093,(R (R Z6720 u68 68) u70 70),Z3093,Z3093⟩,⟨Z3858,(R (R Z7687 u118 118) u122 122),Z3858,Z3858⟩⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨(R u127 Z3259 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4776 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,(R (R Z5222 u84 84) u90 90),Z1304,Z1304⟩,⟨Z2276,Z5853,Z2276,Z2276⟩,⟨(R u127 Z3298 127),(R (R Z6931 u70 70) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z512,Z4910,Z512,Z512⟩,⟨Z1481,(R Z5319 u86 86),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6160 u74 74) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3525,(R (R Z7128 u74 74) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4996,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5429 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2880 u40 40),(R (R Z6561 u98 98) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3726,(R (R Z7488 u118 118) u122 122),Z3726,Z3726⟩⟩,⟨⟨Z979,(R Z5103 u90 90),Z979,Z979⟩,⟨(R u104 Z2065 104),Z5616,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3154 127),(R (R Z6769 u68 68) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z3884,(R (R Z7738 u98 98) u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4798 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1376,(R Z5244 u84 84),Z1376,Z1376⟩,⟨Z2313,(R Z5882 u74 74),Z2313,Z2313⟩,⟨Z3352,(R (R Z6980 u70 70) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z576,(R Z4929 u84 84),Z576,Z576⟩,⟨Z1506,(R Z5342 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2515 49),(R Z6288 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3572,(R Z7304 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z746 79),Z5020,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5527 u90 90),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2986 u42 42) u50 50),Z6611,(R (R Z2986 u42 42) u50 50),(R (R Z2986 u42 42) u50 50)⟩,⟨Z3763,(R Z7626 u122 122),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z5144,(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨(R Z2107 u42 42),Z5711,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3213,(R (R Z6819 u68 68) u98 98),Z3213,Z3213⟩,⟨(R (R Z4199 u84 84) u90 90),(R (R Z7846 u116 116) u118 118),(R (R Z4199 u84 84) u90 90),(R (R Z4199 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4836,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1402,(R Z5265 u84 84),Z1402,Z1402⟩,⟨Z2351,(R Z6012 u68 68),Z2351,Z2351⟩,⟨Z3417,(R (R Z7029 u70 70) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R Z615 u68 68) u74 74),(R Z4949 u86 86),(R (R Z615 u68 68) u74 74),(R (R Z615 u68 68) u74 74)⟩,⟨Z1530,(R Z5371 u86 86),Z1530,Z1530⟩,⟨Z2667,(R Z6444 u118 118),Z2667,Z2667⟩,⟨Z3620,(R Z7350 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z764 15),Z5053,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1844 u40 40),(R Z5549 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u127 Z3051 127),(R Z6692 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3826,(R Z7657 u116 116),Z3826,Z3826⟩⟩,⟨⟨(R u88 Z1158 88),Z5180,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,Z5749,Z2212,Z2212⟩,⟨(R u63 Z3245 63),(R (R Z6838 u68 68) u122 122),(R u63 Z3245 63),(R u63 Z3245 63)⟩,Z4733⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),Z4881,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1439,(R Z5299 u84 84),Z1439,Z1439⟩,⟨(R u102 Z2383 102),(R (R Z6095 u70 70) u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3462,(R (R Z7097 u74 74) u98 98),Z3462,Z3462⟩⟩,⟨⟨Z682,(R Z4971 u90 90),Z682,Z682⟩,⟨Z1606,(R Z5406 u86 86),Z1606,Z1606⟩,⟨Z2806,Z6500,Z2806,Z2806⟩,⟨Z3665,Z7429,Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1993,(R Z5581 u90 90),Z1993,Z1993⟩,⟨Z3097,(R (R Z6727 u68 68) u70 70),Z3097,Z3097⟩,⟨Z3862,(R (R Z7694 u98 98) u116 116),Z3862,Z3862⟩⟩,⟨⟨Z1235,(R (R Z5198 u84 84) u86 86),Z1235,Z1235⟩,⟨Z2249,Z5781,Z2249,Z2249⟩,⟨(R u63 Z3266 63),(R (R Z6879 u68 68) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4752 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4781 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1311,(R (R Z5227 u84 84) u90 90),Z1311,Z1311⟩,⟨(R u106 Z2280 106),Z5860,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3318,(R (R Z6945 u70 70) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),Z4916,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,(R (R Z5327 u86 86) u90 90),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6236,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3536,(R (R Z7142 u74 74) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z729 15),Z5004,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),Z5471,(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6568 u98 98) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3737,(R Z7576 u118 118),Z3737,Z3737⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5110 u90 90),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5653,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3182,(R Z6782 u68 68),Z3182,Z3182⟩,⟨Z4109,(R (R Z7757 u98 98) u118 118),Z4109,Z4109⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4814 u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1389,(R Z5248 u84 84),Z1389,Z1389⟩,⟨Z2329,(R Z5942 u116 116),Z2329,Z2329⟩,⟨Z3373,(R Z6988 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z585,(R Z4934 u84 84),Z585,Z585⟩,⟨Z1510,(R Z5351 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2595 49),Z6304,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3589,(R Z7330 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),Z5034,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R Z5531 u90 90),Z1818,Z1818⟩,⟨Z3018,(R Z6627 u122 122),Z3018,Z3018⟩,⟨Z3771,(R Z7633 u98 98),Z3771,Z3771⟩⟩,⟨⟨Z1085,Z5149,Z1085,Z1085⟩,⟨(R u106 Z2163 106),Z5715,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3226 u122 122),(R Z6825 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩,⟨(R Z4397 u90 90),(R (R Z7851 u118 118) u122 122),(R Z4397 u90 90),(R Z4397 u90 90)⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4847,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1406,(R Z5271 u84 84),Z1406,Z1406⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6024 u68 68) u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3433,(R Z7055 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z619 15),Z4953,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5378 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2701 49),(R Z6456 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,(R (R Z7359 u98 98) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5057 u84 84) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R Z5563 u90 90),Z1885,Z1885⟩,⟨Z3074,(R (R Z6707 u116 116) u122 122),Z3074,Z3074⟩,⟨Z3830,(R Z7679 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z1167,Z5185,Z1167,Z1167⟩,⟨Z2223,Z5763,Z2223,Z2223⟩,⟨(R u127 Z3250 127),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4894,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5303 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u106 Z2387 106),(R Z6106 u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3467,(R (R Z7106 u74 74) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z691,(R Z4976 u90 90),Z691,Z691⟩,⟨(R Z1630 u24 24),(R Z5410 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2815 63),(R Z6524 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R Z7433 u122 122),Z3680,Z3680⟩⟩,⟨⟨Z922,(R Z5076 u86 86),Z922,Z922⟩,⟨(R Z2002 u40 40),(R Z5585 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6735 u68 68) u74 74),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,⟨Z3868,(R Z7703 u118 118),Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z5204 u84 84) u86 86),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨Z2259,Z5785,Z2259,Z2259⟩,⟨(R u63 Z3270 63),(R (R Z6888 u70 70) u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4786 u86 86),Z158,Z158⟩,⟨Z1362,(R (R Z5232 u84 84) u90 90),Z1362,Z1362⟩,⟨(R u106 Z2284 106),Z5865,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3322,(R (R Z6969 u70 70) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z544 79),Z4920,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1497,(R (R Z5332 u86 86) u90 90),Z1497,Z1497⟩,⟨(R Z2476 u40 40),Z6252,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3543,(R (R Z7165 u74 74) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z735 15),Z5010,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1782,Z5506,Z1782,Z1782⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3746,Z7584,Z3746,Z3746⟩⟩,⟨⟨Z1023,(R Z5114 u90 90),Z1023,Z1023⟩,⟨(R u104 Z2073 104),Z5667,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3194,(R (R Z6790 u68 68) u116 116),Z3194,Z3194⟩,⟨(R Z4121 u84 84),(R (R Z7764 u98 98) u118 118),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨Z250,(R Z4820 u90 90),Z250,Z250⟩,⟨Z1394,(R Z5254 u84 84),Z1394,Z1394⟩,⟨Z2340,(R Z5984 u68 68),Z2340,Z2340⟩,⟨Z3380,(R (R Z6992 u70 70) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z589,(R (R Z4938 u86 86) u90 90),Z589,Z589⟩,⟨Z1514,(R Z5360 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2608 49),Z6316,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3596,Z7335,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),Z5044,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,(R Z5539 u90 90),Z1826,Z1826⟩,⟨(R u63 Z3025 63),(R Z6667 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3794,(R Z7642 u122 122),Z3794,Z3794⟩⟩,⟨⟨(R (R Z1098 u18 18) u24 24),Z5154,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R (R u106 (R (R Z2187 u74 74) u98 98) 106) u122 122),Z5731,(R (R u106 (R (R Z2187 u74 74) u98 98) 106) u122 122),(R (R u106 (R (R Z2187 u74 74) u98 98) 106) u122 122)⟩,⟨(R u63 Z3232 63),(R (R Z6829 u68 68) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4415 u90 90)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4857,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1410,(R Z5275 u84 84),Z1410,Z1410⟩,⟨(R u106 Z2375 106),(R Z6040 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3439,(R (R Z7067 u74 74) u122 122),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z634 15),Z4960,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5391 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2713 49),Z6474,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3644,(R (R Z7395 u116 116) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z788 79),(R Z5062 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),(R Z5573 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3086,(R (R (R Z6713 u68 68) u70 70) u74 74),Z3086,Z3086⟩,⟨Z3847,(R Z7683 u118 118),Z3847,Z3847⟩⟩,⟨⟨(R u88 Z1216 88),Z5190,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2236,Z5767,Z2236,Z2236⟩,⟨(R u127 Z3254 127),(R Z6852 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4743⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4902,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5307 u84 84),Z1452,Z1452⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6121 u74 74),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3505,(R (R Z7115 u74 74) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z695,Z4980,Z695,Z695⟩,⟨(R u88 Z1646 88),(R Z5414 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2829,(R Z6536 u98 98),Z2829,Z2829⟩,⟨Z3688,(R Z7443 u122 122),Z3688,Z3688⟩⟩,⟨⟨Z941,(R Z5082 u86 86),Z941,Z941⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5603,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z6739 u68 68) u74 74),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,⟨Z3876,(R Z7725 u118 118),Z3876,Z3876⟩⟩,⟨⟨(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R Z5208 u84 84) u90 90),(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R (R Z1287 u73 73) u81 81) u121 121)⟩,⟨(R Z2263 u42 42),Z5824,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3274 63),(R (R (R Z6898 u70 70) u74 74) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4770 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1298,(R Z5219 u84 84),Z1298,Z1298⟩,⟨(R u106 Z2272 106),Z5835,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3295 127),(R Z6928 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z483 u2 2) u42 42),(R Z4907 u90 90),(R (R Z483 u2 2) u42 42),(R (R Z483 u2 2) u42 42)⟩,⟨Z1478,(R Z5312 u84 84),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6140 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3517,(R (R Z7125 u74 74) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z720 u74 74),Z4989,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5421 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2859,(R Z6555 u98 98),Z2859,Z2859⟩,⟨Z3719,(R Z7459 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R Z5087 u86 86),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,⟨(R u104 Z2062 104),Z5613,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3128 63),(R (R (R Z6747 u68 68) u74 74) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3881,(R (R Z7732 u118 118) u122 122),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4795 u86 86),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1370,(R Z5241 u84 84),Z1370,Z1370⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨Z3327,(R Z6977 u70 70),Z3327,Z3327⟩⟩,⟨⟨Z567,(R Z4925 u84 84),Z567,Z567⟩,⟨Z1503,(R (R Z5338 u86 86) u90 90),Z1503,Z1503⟩,⟨Z2493,Z6272,Z2493,Z2493⟩,⟨Z3563,(R (R (R Z7172 u74 74) u118 118) u122 122),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z743 79),Z5017,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R Z5519 u90 90),Z1789,Z1789⟩,⟨Z2969,(R Z6599 u122 122),Z2969,Z2969⟩,⟨Z3760,(R (R Z7596 u98 98) u122 122),Z3760,Z3760⟩⟩,⟨⟨Z1048,Z5138,Z1048,Z1048⟩,⟨Z2096,Z5705,Z2096,Z2096⟩,⟨Z3200,(R (R Z6815 u68 68) u116 116),Z3200,Z3200⟩,⟨Z4185,(R Z7791 u116 116),Z4185,Z4185⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z4825 u90 90),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1399,(R Z5262 u84 84),Z1399,Z1399⟩,⟨Z2345,(R Z5996 u68 68),Z2345,Z2345⟩,⟨Z3397,(R (R (R Z7000 u70 70) u98 98) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z4946 u86 86),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1519,(R Z5367 u86 86),Z1519,Z1519⟩,⟨Z2664,Z6408,Z2664,Z2664⟩,⟨Z3617,(R Z7342 u122 122),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z761 15),Z5050,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R Z5546 u90 90),Z1834,Z1834⟩,⟨(R u63 Z3037 63),(R Z6683 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3817,(R (R Z7650 u98 98) u118 118),Z3817,Z3817⟩⟩,⟨⟨(R Z1153 u24 24),Z5170,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2203,Z5745,Z2203,Z2203⟩,⟨(R u63 Z3238 63),(R Z6835 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4577⟩⟩,⟨⟨⟨(R Z375 u40 40),Z4865,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1426,(R Z5289 u84 84),Z1426,Z1426⟩,⟨(R u106 Z2380 106),(R Z6080 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3456,(R (R Z7079 u74 74) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z671,(R Z4967 u90 90),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5403 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2776 u38 38) u50 50),(R Z6492 u122 122),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,⟨Z3656,(R Z7422 u122 122),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z793 79),(R Z5069 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R Z5578 u90 90),Z1977,Z1977⟩,⟨Z3094,(R (R (R Z6721 u68 68) u70 70) u98 98),Z3094,Z3094⟩,⟨Z3859,(R Z7688 u98 98),Z3859,Z3859⟩⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5195 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2242,Z5778,Z2242,Z2242⟩,⟨(R u127 Z3263 127),(R (R Z6876 u68 68) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4778 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R (R Z5223 u84 84) u90 90),Z1307,Z1307⟩,⟨Z2277,Z5855,Z2277,Z2277⟩,⟨(R u127 Z3299 127),(R Z6934 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4911,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1482,(R Z5321 u86 86),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6163 u74 74) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3528,(R (R (R Z7134 u74 74) u98 98) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z726 15),Z4999,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),Z5465,(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,⟨(R Z2881 u24 24),(R (R Z6563 u98 98) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3729,(R Z7568 u98 98),Z3729,Z3729⟩⟩,⟨⟨Z980,(R Z5104 u90 90),Z980,Z980⟩,⟨(R u104 Z2066 104),Z5630,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3166 127),(R Z6775 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z3885,(R (R Z7739 u98 98) u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4799 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1381,(R Z5245 u84 84),Z1381,Z1381⟩,⟨Z2318,Z5906,Z2318,Z2318⟩,⟨Z3357,(R (R Z6981 u70 70) u122 122),Z3357,Z3357⟩⟩,⟨⟨Z579,(R Z4931 u84 84),Z579,Z579⟩,⟨Z1507,(R Z5346 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2518 49),(R Z6290 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3574,(R Z7305 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z747 79),Z5030,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z5528 u90 90),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2989 u42 42) u50 50),Z6615,(R (R Z2989 u42 42) u50 50),(R (R Z2989 u42 42) u50 50)⟩,⟨Z3764,(R (R Z7630 u116 116) u118 118),Z3764,Z3764⟩⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),Z5145,(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,⟨(R Z2108 u42 42),Z5712,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3219,(R Z6820 u68 68),Z3219,Z3219⟩,⟨(R Z4241 u84 84),(R (R Z7847 u116 116) u122 122),(R Z4241 u84 84),(R Z4241 u84 84)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4839,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1403,(R Z5266 u84 84),Z1403,Z1403⟩,⟨Z2352,(R Z6015 u68 68),Z2352,Z2352⟩,⟨Z3418,(R (R Z7031 u70 70) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z616 u68 68),(R Z4950 u86 86),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1536,(R Z5372 u86 86),Z1536,Z1536⟩,⟨(R Z2668 u50 50),(R Z6448 u122 122),(R Z2668 u50 50),(R Z2668 u50 50)⟩,⟨Z3632,(R Z7351 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z765 15),Z5054,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1849 104),(R Z5550 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z3063 127),(R Z6695 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3827,(R Z7659 u122 122),Z3827,Z3827⟩⟩,⟨⟨(R u88 Z1159 88),Z5181,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,Z5750,Z2214,Z2214⟩,⟨(R u63 Z3247 63),(R (R Z6839 u68 68) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4734 u84 84)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),Z4882,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5300 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2384,(R (R Z6096 u70 70) u118 118),Z2384,Z2384⟩,⟨Z3463,(R Z7102 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z688,(R Z4973 u90 90),Z688,Z688⟩,⟨(R Z1627 u24 24),(R Z5407 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2808 63),Z6504,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,Z7430,Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1998 u40 40),(R Z5582 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3107,(R (R (R Z6728 u68 68) u70 70) u116 116),Z3107,Z3107⟩,⟨Z3863,(R (R Z7695 u98 98) u118 118),Z3863,Z3863⟩⟩,⟨⟨Z1236,(R (R Z5200 u84 84) u86 86),Z1236,Z1236⟩,⟨Z2250,Z5782,Z2250,Z2250⟩,⟨(R u63 Z3267 63),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z4782 u84 84),Z146,Z146⟩,⟨Z1341,(R (R Z5229 u84 84) u90 90),Z1341,Z1341⟩,⟨(R u106 Z2281 106),Z5861,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3319,(R Z6959 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z524 15),Z4917,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1494,(R (R Z5328 u86 86) u90 90),Z1494,Z1494⟩,⟨Z2454,Z6242,Z2454,Z2454⟩,⟨Z3538,(R (R Z7144 u74 74) u122 122),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z730 15),Z5006,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R (R Z2885 u24 24) u40 40),Z6571,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3739,(R Z7577 u122 122),Z3739,Z3739⟩⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R Z5111 u90 90),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5660,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3183,(R (R Z6783 u68 68) u98 98),Z3183,Z3183⟩,⟨Z4111,(R (R Z7760 u98 98) u116 116),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4815 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1390,(R Z5250 u84 84),Z1390,Z1390⟩,⟨Z2331,(R (R Z5956 u68 68) u70 70),Z2331,Z2331⟩,⟨Z3375,(R (R Z6989 u70 70) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z586,(R Z4935 u84 84),Z586,Z586⟩,⟨Z1511,(R Z5352 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2596 49),Z6308,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,(R Z7331 u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z751 79),Z5035,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1820,(R Z5532 u90 90),Z1820,Z1820⟩,⟨(R u63 Z3019 63),(R Z6628 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3773,Z7638,Z3773,Z3773⟩⟩,⟨⟨Z1086,Z5151,Z1086,Z1086⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u122 122),Z5716,(R (R u106 (R Z2183 u98 98) 106) u122 122),(R (R u106 (R Z2183 u98 98) 106) u122 122)⟩,⟨(R Z3227 u118 118),(R (R Z6826 u68 68) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩,⟨(R Z4405 u90 90),(R (R (R Z7852 u116 116) u118 118) u122 122),(R Z4405 u90 90),(R Z4405 u90 90)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4849,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,(R Z5272 u84 84),Z1407,Z1407⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6027 u68 68) u122 122),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3434,(R Z7056 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),Z4954,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u86 86),(R Z5379 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2706 49),Z6460,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R (R Z7360 u98 98) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5059 u84 84) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1892 u38 38),(R Z5564 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3079,(R (R Z6708 u116 116) u122 122),Z3079,Z3079⟩,⟨Z3831,(R Z7680 u118 118),Z3831,Z3831⟩⟩,⟨⟨Z1168,Z5187,Z1168,Z1168⟩,⟨Z2224,Z5764,Z2224,Z2224⟩,⟨(R u127 Z3251 127),(R (R (R Z6846 u68 68) u98 98) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4739⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4898,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1445 u84 84),(R Z5304 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u102 Z2388 102),(R Z6108 u74 74),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3498,(R Z7107 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z692,(R Z4977 u90 90),Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z5411 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2820 63),(R Z6528 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3683,(R Z7434 u98 98),Z3683,Z3683⟩⟩,⟨⟨Z937,(R Z5077 u86 86),Z937,Z937⟩,⟨(R u104 Z2004 104),(R Z5586 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3120 u122 122),(R (R Z6736 u68 68) u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨Z3873,(R Z7709 u116 116),Z3873,Z3873⟩⟩,⟨⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z5205 u84 84) u86 86),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2260,Z5786,Z2260,Z2260⟩,⟨(R u63 Z3271 63),(R (R Z6889 u70 70) u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4787 u86 86),Z159,Z159⟩,⟨Z1363,(R (R Z5233 u84 84) u90 90),Z1363,Z1363⟩,⟨Z2286,Z5866,Z2286,Z2286⟩,⟨Z3323,(R (R Z6970 u70 70) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4921 u84 84) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R (R Z5334 u86 86) u90 90),Z1499,Z1499⟩,⟨Z2477,(R Z6255 u98 98),Z2477,Z2477⟩,⟨Z3553,(R (R Z7166 u74 74) u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z736 15),Z5011,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1783,(R Z5510 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2921 49),(R Z6591 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3747,(R Z7585 u116 116),Z3747,Z3747⟩⟩,⟨⟨Z1025,Z5116,Z1025,Z1025⟩,⟨(R u104 Z2074 104),Z5668,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3195,(R (R Z6791 u68 68) u118 118),Z3195,Z3195⟩,⟨(R Z4125 u86 86),(R (R (R Z7766 u98 98) u116 116) u118 118),(R Z4125 u86 86),(R Z4125 u86 86)⟩⟩⟩,⟨⟨⟨Z255,(R Z4821 u90 90),Z255,Z255⟩,⟨Z1395,(R Z5255 u84 84),Z1395,Z1395⟩,⟨Z2341,(R Z5985 u68 68),Z2341,Z2341⟩,⟨Z3392,(R (R Z6996 u70 70) u98 98),Z3392,Z3392⟩⟩,⟨⟨Z590,(R Z4939 u86 86),Z590,Z590⟩,⟨Z1515,(R Z5361 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2610 49),(R Z6340 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7338,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z757 79),Z5045,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1827,(R Z5540 u90 90),Z1827,Z1827⟩,⟨(R u63 Z3030 63),(R Z6668 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3799,(R Z7643 u98 98),Z3799,Z3799⟩⟩,⟨⟨(R (R Z1102 u18 18) u24 24),Z5155,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u122 122),Z5739,(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u122 122),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u122 122)⟩,⟨(R u63 Z3233 63),(R Z6830 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4417 u90 90)⟩⟩,⟨⟨⟨Z353,Z4858,Z353,Z353⟩,⟨Z1411,(R Z5276 u84 84),Z1411,Z1411⟩,⟨(R u102 Z2376 102),(R Z6060 u70 70),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3451,(R Z7069 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z647 79),Z4962,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5393 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z6476,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R (R Z7397 u118 118) u122 122),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z789 79),(R Z5063 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1899 102),(R Z5574 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3087,(R (R Z6715 u68 68) u70 70),Z3087,Z3087⟩,⟨Z3848,(R Z7684 u122 122),Z3848,Z3848⟩⟩,⟨⟨(R u88 Z1217 88),Z5191,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2237,Z5774,Z2237,Z2237⟩,⟨(R u127 Z3255 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4745⟩⟩,⟨⟨⟨Z460,Z4903,Z460,Z460⟩,⟨Z1465,(R Z5308 u84 84),Z1465,Z1465⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6124 u74 74),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3506,(R (R Z7116 u74 74) u118 118),Z3506,Z3506⟩⟩,⟨⟨Z707,Z4981,Z707,Z707⟩,⟨(R u88 Z1647 88),(R Z5415 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2840 127),(R Z6539 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R Z7444 u98 98),Z3697,Z3697⟩⟩,⟨⟨Z943,(R Z5083 u86 86),Z943,Z943⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5604,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3124,(R (R Z6743 u68 68) u74 74),Z3124,Z3124⟩,⟨Z3877,(R Z7726 u122 122),Z3877,Z3877⟩⟩,⟨⟨Z1291,(R Z5210 u84 84),Z1291,Z1291⟩,⟨(R Z2266 u42 42),Z5827,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3291 127),(R (R (R Z6900 u70 70) u74 74) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4773 u84 84),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1300,(R Z5220 u84 84),Z1300,Z1300⟩,⟨Z2274,Z5836,Z2274,Z2274⟩,⟨(R u127 Z3296 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z484 u2 2) u42 42),Z4908,(R (R Z484 u2 2) u42 42),(R (R Z484 u2 2) u42 42)⟩,⟨Z1479,(R (R Z5313 u86 86) u90 90),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6148 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3521,(R (R Z7126 u74 74) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R Z721 u70 70),Z4992,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5426 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2860,(R (R Z6559 u98 98) u116 116),Z2860,Z2860⟩,⟨Z3721,(R Z7481 u118 118),Z3721,Z3721⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u115 115),Z5096,(R (R (R Z969 u67 67) u81 81) u115 115),(R (R (R Z969 u67 67) u81 81) u115 115)⟩,⟨(R u104 Z2063 104),Z5614,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3140 63),(R Z6764 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z3882,(R Z7736 u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4796 u86 86),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1371,(R Z5242 u84 84),Z1371,Z1371⟩,⟨Z2300,Z5872,Z2300,Z2300⟩,⟨Z3328,(R Z6978 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z569,(R Z4926 u84 84),Z569,Z569⟩,⟨Z1504,(R (R Z5339 u86 86) u90 90),Z1504,Z1504⟩,⟨(R u104 Z2498 104),Z6280,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3564,Z7295,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z744 79),Z5018,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R Z5521 u90 90),Z1796,Z1796⟩,⟨Z2972,(R Z6600 u122 122),Z2972,Z2972⟩,⟨Z3761,(R Z7604 u122 122),Z3761,Z3761⟩⟩,⟨⟨Z1049,Z5140,Z1049,Z1049⟩,⟨Z2102,Z5706,Z2102,Z2102⟩,⟨Z3201,(R (R Z6817 u68 68) u122 122),Z3201,Z3201⟩,⟨(R (R Z4189 u84 84) u86 86),(R (R Z7794 u116 116) u118 118),(R (R Z4189 u84 84) u86 86),(R (R Z4189 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨Z300,Z4827,Z300,Z300⟩,⟨Z1400,(R Z5263 u84 84),Z1400,Z1400⟩,⟨Z2347,(R Z6000 u68 68),Z2347,Z2347⟩,⟨Z3399,(R (R Z7006 u70 70) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R Z4947 u86 86),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1520,(R Z5369 u86 86),Z1520,Z1520⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3618,(R Z7343 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z762 15),Z5051,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1838,(R Z5547 u90 90),Z1838,Z1838⟩,⟨Z3042,(R Z6688 u122 122),Z3042,Z3042⟩,⟨Z3820,(R (R Z7651 u98 98) u122 122),Z3820,Z3820⟩⟩,⟨⟨(R Z1154 u24 24),Z5171,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,Z5747,Z2204,Z2204⟩,⟨(R u63 Z3241 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4579⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),Z4866,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1427,(R Z5290 u84 84),Z1427,Z1427⟩,⟨(R u106 Z2381 106),(R Z6087 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3458,(R (R Z7081 u74 74) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z676,(R Z4968 u90 90),Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5404 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2778 u38 38) u50 50),(R Z6495 u98 98),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,⟨Z3658,Z7423,Z3658,Z3658⟩⟩,⟨⟨(R u79 Z794 79),(R Z5070 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1989,(R Z5579 u90 90),Z1989,Z1989⟩,⟨Z3095,(R (R Z6722 u68 68) u70 70),Z3095,Z3095⟩,⟨Z3860,(R Z7689 u98 98),Z3860,Z3860⟩⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5196 u84 84) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2247,Z5779,Z2247,Z2247⟩,⟨Z3264,(R (R Z6877 u68 68) u122 122),Z3264,Z3264⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4779 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1309 u18 18),(R (R Z5224 u84 84) u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2278,Z5857,Z2278,Z2278⟩,⟨(R u127 Z3300 127),(R Z6941 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4913,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,(R Z5324 u86 86),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6164 u74 74) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3531,(R (R (R Z7135 u74 74) u98 98) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z727 15),Z5000,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),Z5469,(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6564 u98 98) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3733,Z7573,Z3733,Z3733⟩⟩,⟨⟨Z990,(R Z5105 u90 90),Z990,Z990⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5648,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R Z3175 u117 117) u121 121),(R (R Z6777 u68 68) u118 118),(R (R Z3175 u117 117) u121 121),(R (R Z3175 u117 117) u121 121)⟩,⟨Z3886,(R (R Z7740 u98 98) u122 122),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4807,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R Z5246 u84 84),Z1382,Z1382⟩,⟨Z2319,Z5910,Z2319,Z2319⟩,⟨Z3359,(R (R Z6982 u70 70) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z580,(R Z4932 u84 84),Z580,Z580⟩,⟨Z1508,(R Z5349 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2519 49),(R Z6292 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3575,Z7320,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z748 79),Z5032,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z5529 u90 90),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2990 u42 42) u50 50),(R Z6619 u116 116),(R (R Z2990 u42 42) u50 50),(R (R Z2990 u42 42) u50 50)⟩,⟨Z3765,(R (R Z7631 u116 116) u122 122),Z3765,Z3765⟩⟩,⟨⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),Z5146,(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117)⟩,⟨(R u106 Z2110 106),Z5713,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6821 u68 68),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩,⟨(R Z4243 u84 84),(R (R Z7848 u118 118) u122 122),(R Z4243 u84 84),(R Z4243 u84 84)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4841,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,(R Z5267 u84 84),Z1404,Z1404⟩,⟨Z2358,(R (R Z6019 u68 68) u116 116),Z2358,Z2358⟩,⟨Z3420,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z4951 u86 86),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1542,(R Z5374 u86 86),Z1542,Z1542⟩,⟨(R Z2670 u50 50),Z6452,(R Z2670 u50 50),(R Z2670 u50 50)⟩,⟨Z3633,(R Z7352 u122 122),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z766 15),Z5055,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z5561 u90 90),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R (R Z3068 u115 115) u121 121),(R (R Z6703 u116 116) u118 118),(R (R Z3068 u115 115) u121 121),(R (R Z3068 u115 115) u121 121)⟩,⟨Z3828,Z7662,Z3828,Z3828⟩⟩,⟨⟨(R u88 Z1161 88),Z5182,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,Z5751,Z2217,Z2217⟩,⟨(R u127 Z3248 127),(R (R Z6843 u68 68) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4735 u86 86)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),Z4890,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5301 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6099 u70 70) u122 122),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3464,(R (R Z7104 u74 74) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z689,(R Z4974 u90 90),Z689,Z689⟩,⟨(R Z1628 u24 24),(R Z5408 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2811 63),Z6512,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R Z7431 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5074 u86 86) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1999 u40 40),(R Z5583 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3116,(R (R (R Z6729 u68 68) u70 70) u118 118),Z3116,Z3116⟩,⟨Z3864,(R (R Z7696 u98 98) u122 122),Z3864,Z3864⟩⟩,⟨⟨Z1259,(R (R Z5202 u84 84) u86 86),Z1259,Z1259⟩,⟨Z2251,Z5783,Z2251,Z2251⟩,⟨(R u63 Z3268 63),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4754 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z148,(R Z4783 u84 84),Z148,Z148⟩,⟨Z1343,(R (R Z5230 u84 84) u90 90),Z1343,Z1343⟩,⟨(R u106 Z2282 106),Z5863,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3320,(R Z6960 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z525 15),Z4918,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1495,(R (R Z5329 u86 86) u90 90),Z1495,Z1495⟩,⟨Z2467,Z6244,Z2467,Z2467⟩,⟨Z3539,(R (R Z7151 u74 74) u122 122),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z731 15),Z5008,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1770,Z5484,Z1770,Z1770⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6580,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3741,(R Z7578 u98 98),Z3741,Z3741⟩⟩,⟨⟨(R Z995 u24 24),(R Z5112 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5661,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3184,(R Z6784 u68 68),Z3184,Z3184⟩,⟨Z4113,(R (R Z7761 u98 98) u118 118),Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4816 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,(R Z5252 u84 84),Z1392,Z1392⟩,⟨Z2338,(R (R Z5960 u68 68) u74 74),Z2338,Z2338⟩,⟨Z3376,(R (R Z6990 u70 70) u118 118),Z3376,Z3376⟩⟩,⟨⟨Z587,(R Z4936 u84 84),Z587,Z587⟩,⟨Z1512,(R Z5353 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2597 49),(R Z6311 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,Z7332,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z752 79),Z5042,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,(R Z5534 u90 90),Z1821,Z1821⟩,⟨(R u63 Z3023 63),Z6659,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3774,(R Z7640 u116 116),Z3774,Z3774⟩⟩,⟨⟨Z1096,Z5152,Z1096,Z1096⟩,⟨(R u106 (R (R Z2184 u74 74) u98 98) 106),Z5729,(R u106 (R (R Z2184 u74 74) u98 98) 106),(R u106 (R (R Z2184 u74 74) u98 98) 106)⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z6827 u68 68) u118 118),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩,(R Z4407 u90 90)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4853,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1408,(R Z5273 u84 84),Z1408,Z1408⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6028 u68 68) u122 122),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3436,(R Z7057 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z622 15),Z4956,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5380 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),Z6464,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7367 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z786 79),(R Z5060 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R Z5565 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3082,(R (R Z6711 u118 118) u122 122),Z3082,Z3082⟩,⟨Z3832,(R Z7681 u122 122),Z3832,Z3832⟩⟩,⟨⟨Z1174,Z5188,Z1174,Z1174⟩,⟨Z2225,Z5765,Z2225,Z2225⟩,⟨(R u127 Z3252 127),(R (R (R Z6847 u68 68) u98 98) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4740⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4899,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5305 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u102 Z2389 102),(R Z6112 u74 74),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3500,(R (R Z7108 u74 74) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z693,(R Z4978 u90 90),Z693,Z693⟩,⟨(R u88 Z1643 88),(R Z5412 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 Z2824 63),(R Z6532 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3684,Z7439,Z3684,Z3684⟩⟩,⟨⟨Z938,(R Z5078 u86 86),Z938,Z938⟩,⟨(R u104 Z2009 104),Z5598,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6737 u68 68) u74 74),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,⟨Z3874,(R Z7720 u116 116),Z3874,Z3874⟩⟩,⟨⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R (R Z5206 u84 84) u86 86),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121)⟩,⟨Z2261,Z5787,Z2261,Z2261⟩,⟨(R u63 Z3272 63),(R (R Z6890 u70 70) u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z4788 u86 86),Z160,Z160⟩,⟨Z1364,(R (R Z5234 u84 84) u90 90),Z1364,Z1364⟩,⟨Z2287,Z5868,Z2287,Z2287⟩,⟨Z3324,(R Z6971 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),(R Z4922 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R (R Z5335 u86 86) u90 90),Z1500,Z1500⟩,⟨(R Z2478 u40 40),(R Z6256 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3555,(R (R Z7168 u74 74) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z739 15),Z5013,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,(R Z5511 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2927 49),(R Z6592 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3756,(R Z7586 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z1031,Z5117,Z1031,Z1031⟩,⟨(R u104 Z2081 104),Z5669,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3196,(R Z6806 u68 68),Z3196,Z3196⟩,⟨(R Z4127 u86 86),(R (R (R Z7767 u98 98) u116 116) u122 122),(R Z4127 u86 86),(R Z4127 u86 86)⟩⟩⟩,⟨⟨⟨Z261,(R Z4822 u90 90),Z261,Z261⟩,⟨Z1396,(R Z5256 u84 84),Z1396,Z1396⟩,⟨Z2342,(R Z5988 u68 68),Z2342,Z2342⟩,⟨Z3393,(R (R Z6997 u70 70) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z591,(R Z4941 u86 86),Z591,Z591⟩,⟨Z1516,(R Z5362 u86 86),Z1516,Z1516⟩,⟨Z2652,(R Z6348 u122 122),Z2652,Z2652⟩,⟨Z3614,Z7339,Z3614,Z3614⟩⟩,⟨⟨Z758,Z5046,Z758,Z758⟩,⟨Z1828,(R Z5541 u90 90),Z1828,Z1828⟩,⟨(R u63 Z3031 63),(R Z6672 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3810,(R Z7647 u98 98),Z3810,Z3810⟩⟩,⟨⟨Z1129,Z5156,Z1129,Z1129⟩,⟨Z2189,Z5740,Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R Z6831 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4419 u90 90)⟩⟩,⟨⟨⟨Z354,Z4862,Z354,Z354⟩,⟨Z1412,(R Z5286 u84 84),Z1412,Z1412⟩,⟨Z2377,(R (R Z6063 u70 70) u98 98),Z2377,Z2377⟩,⟨Z3452,(R Z7070 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z648 79),Z4963,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5394 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2757,(R Z6484 u116 116),Z2757,Z2757⟩,⟨Z3651,Z7411,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z790 79),(R Z5065 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5575 u90 90),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z3091,(R (R Z6716 u68 68) u70 70),Z3091,Z3091⟩,⟨Z3854,(R (R Z7685 u116 116) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u88 Z1228 88),Z5192,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2238,Z5775,Z2238,Z2238⟩,⟨(R u127 Z3257 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4746⟩⟩,⟨⟨⟨Z465,(R Z4904 u84 84),Z465,Z465⟩,⟨Z1469,(R Z5309 u84 84),Z1469,Z1469⟩,⟨(R u106 Z2393 106),(R (R Z6131 u74 74) u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3510,(R (R Z7117 u74 74) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z713,Z4983,Z713,Z713⟩,⟨(R u88 Z1649 88),(R Z5416 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2841 127),(R Z6540 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3701,(R (R Z7450 u98 98) u116 116),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z5084 u86 86),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5605,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3125 63),(R (R Z6744 u68 68) u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3878,(R Z7727 u116 116),Z3878,Z3878⟩⟩,⟨⟨Z1292,(R Z5212 u84 84),Z1292,Z1292⟩,⟨(R u106 Z2269 106),Z5828,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3292 127),(R Z6917 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4774 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1301,(R Z5221 u84 84),Z1301,Z1301⟩,⟨Z2275,Z5837,Z2275,Z2275⟩,⟨(R u127 Z3297 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z485 u2 2) u42 42),Z4909,(R (R Z485 u2 2) u42 42),(R (R Z485 u2 2) u42 42)⟩,⟨Z1480,(R Z5317 u86 86),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6156 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3524,(R (R Z7127 u74 74) u122 122),Z3524,Z3524⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4994,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5427 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2870,(R (R Z6560 u98 98) u116 116),Z2870,Z2870⟩,⟨Z3722,(R (R Z7486 u116 116) u118 118),Z3722,Z3722⟩⟩,⟨⟨Z978,Z5101,Z978,Z978⟩,⟨(R u104 Z2064 104),Z5615,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3153 127),(R Z6768 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z3883,(R Z7737 u98 98),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4797 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,(R Z5243 u84 84),Z1375,Z1375⟩,⟨Z2303,(R Z5874 u68 68),Z2303,Z2303⟩,⟨Z3351,(R (R Z6979 u70 70) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z574,(R Z4927 u84 84),Z574,Z574⟩,⟨Z1505,(R Z5341 u86 86),Z1505,Z1505⟩,⟨Z2503,(R Z6284 u116 116),Z2503,Z2503⟩,⟨Z3566,Z7296,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z745 79),Z5019,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z5522 u90 90),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2978,Z6607,Z2978,Z2978⟩,⟨Z3762,(R Z7621 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z5142,(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R Z2104 u42 42),Z5709,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3203,(R Z6818 u68 68),Z3203,Z3203⟩,⟨(R (R Z4191 u84 84) u86 86),(R (R Z7795 u116 116) u122 122),(R (R Z4191 u84 84) u86 86),(R (R Z4191 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4828,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1401,(R Z5264 u84 84),Z1401,Z1401⟩,⟨Z2348,(R Z6008 u68 68),Z2348,Z2348⟩,⟨Z3412,(R (R Z7028 u70 70) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z614 u74 74),(R Z4948 u86 86),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1529,(R Z5370 u86 86),Z1529,Z1529⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,⟨Z3619,Z7348,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z763 15),Z5052,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1843 u40 40),(R Z5548 u90 90),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z3050 127),(R Z6691 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3823,Z7656,Z3823,Z3823⟩⟩,⟨⟨(R u88 Z1156 88),Z5179,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2211,Z5748,Z2211,Z2211⟩,⟨(R u63 Z3244 63),(R (R Z6837 u68 68) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4581⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),Z4867,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1430,(R Z5291 u84 84),Z1430,Z1430⟩,⟨(R u102 Z2382 102),(R (R Z6092 u70 70) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3460,(R Z7095 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z680,(R Z4969 u90 90),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5405 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2779 u38 38) u50 50),(R Z6496 u98 98),(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩,⟨Z3661,(R Z7424 u98 98),Z3661,Z3661⟩⟩,⟨⟨Z810,(R Z5071 u84 84),Z810,Z810⟩,⟨Z1990,(R Z5580 u90 90),Z1990,Z1990⟩,⟨Z3096,(R (R Z6726 u68 68) u70 70),Z3096,Z3096⟩,⟨Z3861,(R Z7692 u98 98),Z3861,Z3861⟩⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5197 u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2248,Z5780,Z2248,Z2248⟩,⟨(R u63 Z3265 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4780 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1310 u18 18),(R (R Z5225 u84 84) u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2279 106),Z5858,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3317,(R (R Z6943 u70 70) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),Z4915,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R Z5326 u86 86),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6168 u74 74) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3534,(R (R (R Z7136 u74 74) u98 98) u122 122),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z728 15),Z5002,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),Z5470,(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6567 u98 98) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3735,(R Z7575 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R Z5107 u90 90),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5650,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z3177,(R Z6781 u68 68),Z3177,Z3177⟩,⟨Z4033,(R (R Z7746 u98 98) u118 118),Z4033,Z4033⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4813 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,(R Z5247 u84 84),Z1388,Z1388⟩,⟨Z2326,Z5918,Z2326,Z2326⟩,⟨Z3372,(R Z6987 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z581,(R Z4933 u84 84),Z581,Z581⟩,⟨Z1509,(R Z5350 u86 86),Z1509,Z1509⟩,⟨(R (R u49 Z2524 49) u50 50),Z6301,(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,⟨Z3578,Z7321,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z749 79),Z5033,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z5530 u90 90),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2991 u42 42) u50 50),(R Z6620 u116 116),(R (R Z2991 u42 42) u50 50),(R (R Z2991 u42 42) u50 50)⟩,⟨Z3767,(R (R Z7632 u118 118) u122 122),Z3767,Z3767⟩⟩,⟨⟨Z1084,Z5147,Z1084,Z1084⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5714,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6824 u68 68),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩,⟨(R Z4389 u90 90),(R (R Z7849 u116 116) u118 118),(R Z4389 u90 90),(R Z4389 u90 90)⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4846,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1405,(R Z5269 u84 84),Z1405,Z1405⟩,⟨Z2364,(R (R Z6020 u68 68) u116 116),Z2364,Z2364⟩,⟨Z3432,(R (R (R Z7036 u70 70) u118 118) u122 122),Z3432,Z3432⟩⟩,⟨⟨Z618,(R Z4952 u90 90),Z618,Z618⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5376 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2671 u50 50),(R Z6455 u98 98),(R Z2671 u50 50),(R Z2671 u50 50)⟩,⟨Z3635,(R Z7353 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z767 15),Z5056,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5562 u90 90),Z1871,Z1871⟩,⟨Z3071,(R (R Z6704 u116 116) u118 118),Z3071,Z3071⟩,⟨Z3829,(R Z7664 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R u88 Z1162 88),Z5183,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2218,Z5762,Z2218,Z2218⟩,⟨(R u127 Z3249 127),(R (R Z6844 u68 68) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4737 u90 90)⟩⟩,⟨⟨⟨(R u104 (R u88 Z399 88) 104),Z4892,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1443 u90 90),(R Z5302 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u106 Z2386 106),(R (R Z6100 u70 70) u122 122),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3465,(R (R Z7105 u74 74) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z690,(R Z4975 u90 90),Z690,Z690⟩,⟨Z1629,(R Z5409 u86 86),Z1629,Z1629⟩,⟨(R u63 Z2814 63),(R Z6521 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7432 u118 118),Z3670,Z3670⟩⟩,⟨⟨Z917,(R Z5075 u86 86),Z917,Z917⟩,⟨(R Z2001 u40 40),(R Z5584 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R (R Z6730 u68 68) u70 70) u122 122),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,⟨Z3866,(R Z7702 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z1260,(R (R Z5203 u84 84) u86 86),Z1260,Z1260⟩,⟨Z2252,Z5784,Z2252,Z2252⟩,⟨(R u63 Z3269 63),(R (R (R Z6883 u68 68) u118 118) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4756⟩⟩⟩,⟨⟨⟨⟨Z149,(R (R Z4785 u86 86) u90 90),Z149,Z149⟩,⟨Z1357,(R (R Z5231 u84 84) u90 90),Z1357,Z1357⟩,⟨(R u106 Z2283 106),Z5864,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3321,(R (R Z6968 u70 70) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z531 15),Z4919,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R (R Z5330 u86 86) u90 90),Z1496,Z1496⟩,⟨(R Z2475 u40 40),Z6246,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3542,(R (R Z7164 u74 74) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z732 15),Z5009,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1773,Z5486,Z1773,Z1773⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6584,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3745,Z7583,Z3745,Z3745⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5113 u90 90),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5662,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3188,(R Z6789 u68 68),Z3188,Z3188⟩,⟨Z4115,(R (R Z7763 u98 98) u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z249,(R Z4818 u90 90),Z249,Z249⟩,⟨Z1393,(R Z5253 u84 84),Z1393,Z1393⟩,⟨Z2339,(R Z5981 u68 68),Z2339,Z2339⟩,⟨Z3378,(R (R Z6991 u70 70) u122 122),Z3378,Z3378⟩⟩,⟨⟨Z588,(R Z4937 u86 86),Z588,Z588⟩,⟨Z1513,(R Z5359 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2598 49),(R Z6312 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R Z7333 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z753 79),Z5043,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,(R Z5538 u90 90),Z1822,Z1822⟩,⟨(R u63 Z3024 63),(R Z6664 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3793,(R Z7641 u118 118),Z3793,Z3793⟩⟩,⟨⟨(R (R Z1097 u18 18) u24 24),Z5153,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u122 122),Z5730,(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u122 122),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u122 122)⟩,⟨(R (R Z3229 u118 118) u122 122),(R (R Z6828 u68 68) u122 122),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩,(R Z4413 u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4855,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1409,(R Z5274 u84 84),Z1409,Z1409⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6032 u70 70) u74 74),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3437,(R (R Z7066 u74 74) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z630 15),Z4958,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5381 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2712 49),Z6472,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3642,(R Z7389 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z787 79),(R Z5061 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R Z5572 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3085,(R (R Z6712 u118 118) u122 122),Z3085,Z3085⟩,⟨Z3842,(R Z7682 u116 116),Z3842,Z3842⟩⟩,⟨⟨Z1181,Z5189,Z1181,Z1181⟩,⟨Z2230,Z5766,Z2230,Z2230⟩,⟨(R u127 Z3253 127),(R Z6851 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4741⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4901,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z5306 u84 84),Z1447,Z1447⟩,⟨Z2390,(R Z6120 u74 74),Z2390,Z2390⟩,⟨Z3501,(R Z7114 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z694,Z4979,Z694,Z694⟩,⟨Z1645,(R Z5413 u86 86),Z1645,Z1645⟩,⟨(R u63 Z2826 63),(R Z6535 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,(R Z7441 u116 116),Z3686,Z3686⟩⟩,⟨⟨Z940,(R Z5080 u86 86),Z940,Z940⟩,⟨Z2029,Z5600,Z2029,Z2029⟩,⟨(R Z3122 u116 116),(R (R (R Z6738 u68 68) u74 74) u98 98),(R Z3122 u116 116),(R Z3122 u116 116)⟩,⟨Z3875,(R Z7724 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R (R Z5207 u84 84) u86 86),(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121)⟩,⟨Z2262,Z5788,Z2262,Z2262⟩,⟨(R u63 Z3273 63),(R (R Z6896 u70 70) u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4762⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4789 u86 86),Z161,Z161⟩,⟨Z1366,(R Z5236 u84 84),Z1366,Z1366⟩,⟨Z2288,Z5869,Z2288,Z2288⟩,⟨Z3325,(R (R Z6972 u70 70) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z4923 u84 84) u90 90),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1501,(R (R Z5336 u86 86) u90 90),Z1501,Z1501⟩,⟨(R Z2479 u40 40),Z6260,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3559,(R (R (R Z7170 u74 74) u116 116) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z741 15),Z5015,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R Z5517 u90 90),Z1787,Z1787⟩,⟨(R u49 Z2932 49),(R Z6595 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R Z7587 u122 122),Z3758,Z3758⟩⟩,⟨⟨Z1032,Z5127,Z1032,Z1032⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨Z3197,(R Z6807 u68 68),Z3197,Z3197⟩,⟨Z4149,(R (R (R Z7768 u98 98) u118 118) u122 122),Z4149,Z4149⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),(R Z4823 u90 90),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨Z1397,(R Z5258 u84 84),Z1397,Z1397⟩,⟨Z2343,(R (R Z5991 u68 68) u98 98),Z2343,Z2343⟩,⟨Z3394,(R (R (R Z6998 u70 70) u98 98) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z601,(R Z4942 u86 86),Z601,Z601⟩,⟨Z1517,(R Z5363 u86 86),Z1517,Z1517⟩,⟨Z2654,Z6404,Z2654,Z2654⟩,⟨Z3615,(R Z7340 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z759 15),Z5047,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1832,(R Z5543 u90 90),Z1832,Z1832⟩,⟨(R u63 Z3035 63),Z6675,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3813,(R Z7648 u98 98),Z3813,Z3813⟩⟩,⟨⟨Z1141,Z5166,Z1141,Z1141⟩,⟨Z2197,Z5741,Z2197,Z2197⟩,⟨(R u63 Z3235 63),(R Z6833 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4573⟩⟩,⟨⟨⟨Z364,Z4863,Z364,Z364⟩,⟨Z1413,(R Z5287 u84 84),Z1413,Z1413⟩,⟨Z2378,(R (R Z6064 u70 70) u98 98),Z2378,Z2378⟩,⟨Z3454,(R Z7071 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z660 79),Z4964,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2768,(R Z6485 u118 118),Z2768,Z2768⟩,⟨Z3652,Z7412,Z3652,Z3652⟩⟩,⟨⟨(R u79 Z791 79),(R Z5067 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5576 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3092,(R (R Z6719 u68 68) u70 70),Z3092,Z3092⟩,⟨Z3855,(R (R Z7686 u116 116) u122 122),Z3855,Z3855⟩⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5193 u84 84) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2240,Z5776,Z2240,Z2240⟩,⟨(R u127 Z3258 127),(R (R Z6855 u68 68) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4747⟩⟩,⟨⟨⟨Z471,(R Z4905 u86 86),Z471,Z471⟩,⟨Z1470,(R Z5310 u84 84),Z1470,Z1470⟩,⟨(R u102 Z2394 102),(R (R Z6132 u74 74) u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3512,(R (R Z7118 u74 74) u98 98),Z3512,Z3512⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4987,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u88 Z1650 88),(R Z5417 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2852 127),(R Z6547 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,(R (R Z7451 u98 98) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R Z5085 u86 86),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5606,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3126 63),(R (R (R Z6745 u68 68) u74 74) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3879,(R (R Z7730 u116 116) u118 118),Z3879,Z3879⟩⟩,⟨⟨Z1294,(R Z5214 u84 84),Z1294,Z1294⟩,⟨(R u106 Z2270 106),Z5832,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u127 Z3293 127),(R Z6920 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31607 ok31607)
