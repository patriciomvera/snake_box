import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s18977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755296490569756) (lf 57349) (lf 57349)) (node (lf 67624059232299) (lf 122608834625548) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 114354578489382) (lf 942181) (lf 942181)) (lf 3260741)) (node (node (lf 5570207763) (lf 100059853537326) (lf 5570207763) (lf 5570207763)) (node (lf 57730333745223) (lf 972885278027612228) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577896691) (lf 108857825738812) (lf 16577896691) (lf 16577896691)) (lf 3506553)) (node (node (lf 3959660571) (lf 1008916274136809524) (lf 3959660571) (lf 3959660571)) (node (lf 8781650092566125265038) (lf 4026990600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846250203) (lf 85765396856848)) (node (node (lf 6509830161) (lf 9298122893429356281928) (lf 6509830161) (lf 6509830161)) (node (lf 66526963769369) (lf 134148203675660) (lf 66526963769369) (lf 66526963769369)) (lf 3416479) (lf 8264843990133075312664))) (node (node (node (lf 4630618117) (lf 1008892084880834588) (lf 4630618117) (lf 4630618117)) (node (lf 35738221977629) (lf 134148203995148) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 1098976173398786098) (lf 7047274567) (lf 7047274567)) (lf 3490127)) (node (node (lf 10182728842672787832836) (lf 119852807749678) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 119311039013063) (lf 1004417079669555274) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712114419) (lf 134148204068924) (lf 16712114419) (lf 16712114419)) (lf 83567178965016)) (node (node (lf 33537051025429) (lf 136347495825460) (lf 33537051025429) (lf 33537051025429)) (node (lf 62127843385361) (lf 972885277557686280) (lf 62127843385361) (lf 62127843385361)) (lf 140754468946164) (lf 138546786975760)) (node (node (lf 1466419) (lf 9298140911126400680014) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 111056849027084) (lf 16711885001) (lf 16711885001)) (lf 3293461) (lf 900803493190074392))) (node (node (node (lf 9740205143287027277830) (lf 1008892084880932892) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 581699) (lf 12818251814) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 108857825738808) (lf 7449960491) (lf 7449960491)) (lf 3318163)) (node (node (lf 10268893331) (lf 1135024762163740718) (lf 10268893331) (lf 10268893331)) (node (lf 6241738821) (lf 122610042765400) (lf 6241738821) (lf 6241738821)) (node (lf 16577880247) (lf 1098986069003403332) (lf 16577880247) (lf 16577880247)) (lf 4295393315)) (node (node (lf 10738704532) (lf 9298276005921082507318) (lf 10738704532) (lf 10738704532)) (node (lf 14564352197) (lf 81367618715660) (lf 14564352197) (lf 14564352197)) (lf 2105535) (lf 1116992771199516688)) (node (node (lf 33538930286613) (lf 1117015860944175200) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 801722101290909716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522847) (lf 900803493190172696))) (node (node (node (lf 1140973575) (lf 1008892085954936860) (lf 1140973575) (lf 1140973575)) (node (lf 118211393167559) (lf 12818284600) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407344877774) (lf 118754504278072) (lf 131407344877774) (lf 131407344877774)) (lf 3285391)) (node (node (lf 48932092846089) (lf 1135007169977434164) (lf 48932092846089) (lf 48932092846089)) (node (lf 12249052440094292082700) (lf 134153237332076) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1153058410315284696) (lf 1098992666073202768) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1135017065582231587)) (node (node (lf 1269903) (lf 981902372551442496) (lf 1269903) (lf 1269903)) (node (lf 103367511432038939215052822) (lf 118753161723916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8657969249) (lf 1008923970718318608)) (node (node (lf 1107989974220161174) (lf 6980100104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843423) (lf 9002893894868871446548) (lf 1843423) (lf 1843423)) (lf 3375413) (lf 9150512885654113337368)))) (node (node (node (node (lf 548869) (lf 963856087935991836) (lf 548869) (lf 548869)) (node (lf 94905178124558541550665754) (lf 122609640030220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942115) (lf 97863783088178) (lf 942115) (lf 942115)) (lf 3211591)) (node (node (lf 82814444134824463330082835) (lf 1135007169977434158) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 57729796874309) (lf 107759388057668) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577880243) (lf 114355383959612) (lf 16577880243) (lf 16577880243)) (lf 3391869)) (node (node (lf 85232590957988797898440714) (lf 1008919572671742004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5436465169) (lf 6174474248) (lf 5436465169) (lf 5436465169)) (lf 68727732084845) (lf 85769423388688)) (node (node (lf 15100813465) (lf 9298140907827865796680) (lf 15100813465) (lf 15100813465)) (node (lf 12691900403601495359512) (lf 118753161871372) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293449) (lf 83566373748760))) (node (node (node (lf 4764803079) (lf 819740898383806492) (lf 4764803079) (lf 4764803079)) (node (lf 11658900734477227950108) (lf 882810540257738772) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781959) (lf 115454224334904) (lf 16577781959) (lf 16577781959)) (lf 3277139)) (node (node (lf 10182836931263069331460) (lf 138546787123246) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 118761216090308) (lf 122609103372362) (lf 118761216090308) (lf 118761216090308)) (node (lf 8121147507) (lf 891820485607211076) (lf 8121147507) (lf 8121147507)) (lf 85766202220572)) (node (node (lf 51131384569869) (lf 900819985864589366) (lf 51131384569869) (lf 51131384569869)) (node (lf 15034097870) (lf 1098986069003108360) (lf 15034097870) (lf 15034097870)) (lf 1056879) (lf 109955995041808)) (node (node (lf 102816619585683) (lf 8265123247394833252438) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709622395033) (lf 972891874627551244) (lf 123709622395033) (lf 123709622395033)) (lf 3490073) (lf 83570400329752))) (node (node (node (lf 5033271307) (lf 8043681221830785957916) (lf 5033271307) (lf 5033271307)) (node (lf 1630403) (lf 14966030374) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 111056849027128) (lf 68727060930667) (lf 68727060930667)) (lf 3473761)) (node (node (lf 12282159251) (lf 123152819290158) (lf 12282159251) (lf 12282159251)) (node (lf 6241738765) (lf 1098997064119607384) (lf 6241738765) (lf 6241738765)) (node (lf 2039929) (lf 108858899759174) (lf 2039929) (lf 2039929)) (lf 7516618787)) (node (node (lf 778273) (lf 102262098100282) (lf 778273) (lf 778273)) (node (lf 16443400341) (lf 936830091722391564) (lf 16443400341) (lf 16443400341)) (lf 2056383) (lf 123151745286160)) (node (node (lf 11363716799950966136882) (lf 12817891336) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389369947) (lf 81370034929684) (lf 8389369947) (lf 8389369947)) (lf 3309863) (lf 1008889885857677336))) (node (node (node (lf 9346855575561) (lf 1134992876326748188) (lf 9346855575561) (lf 9346855575561)) (node (lf 127008023109831) (lf 118753631862840) (lf 127008023109831) (lf 127008023109831)) (node (lf 111225898279995991999184976) (lf 134148203970616) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457393)) (node (node (lf 84628054252200188107210760) (lf 102262098051124) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1695823) (lf 3758194696) (lf 1695823) (lf 1695823)) (node (lf 140754200477912) (lf 118754504409176) (lf 140754200477912) (lf 140754200477912)) (lf 83565970915344)) (node (node (lf 1564823) (lf 1117012562409111616) (lf 1564823) (lf 1564823)) (node (lf 9076798002144061571222) (lf 97860293378060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249050849) (lf 1117012562409111568)) (node (node (lf 66524279136309) (lf 105013292728332) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 936830092528189460) (lf 1843297) (lf 1843297)) (lf 3359035) (lf 9150548914451132366872)))) (node (node (node (node (lf 1138823) (lf 1116978477548290076) (lf 1138823) (lf 1138823)) (node (lf 137451705688218) (lf 14966030348) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990891) (lf 97863783120946) (lf 1990891) (lf 1990891)) (lf 3375433)) (node (node (lf 12013723795) (lf 963872580610506798) (lf 12013723795) (lf 12013723795)) (node (lf 57729259970569) (lf 1004413780866187334) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867123) (lf 115454895603772) (lf 68727597867123) (lf 68727597867123)) (lf 3506557)) (node (node (lf 14698127515) (lf 1008923970718318644) (lf 14698127515) (lf 14698127515)) (node (lf 6510223433) (lf 107756703416328) (lf 6510223433) (lf 6510223433)) (lf 68726792364093) (lf 100059182383120)) (node (node (lf 417827) (lf 1117002666804641864) (lf 417827) (lf 417827)) (node (lf 14564384921) (lf 891820483057057804) (lf 14564384921) (lf 14564384921)) (lf 3440913) (lf 900803493190025240))) (node (node (node (lf 108861718642823) (lf 7600896313666168111132) (lf 108861718642823) (lf 108861718642823)) (node (lf 516143) (lf 945837291984273428) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 7248248888) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473751)) (node (node (lf 85772108734610) (lf 1117002666804314158) (lf 85772108734610) (lf 85772108734610)) (node (lf 129207314800843) (lf 114356457824336) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896951) (lf 9002920942854914785348) (lf 7986896951) (lf 7986896951)) (lf 4295344163)) (node (node (lf 85837127663781805736280076) (lf 1135007169977516086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033618214931) (lf 1098987168514752520) (lf 50033618214931) (lf 50033618214931)) (lf 974959) (lf 123151745187856)) (node (node (lf 133053390676114) (lf 9150593984532266614870) (lf 133053390676114) (lf 133053390676114)) (node (lf 67626072694811) (lf 1098992666072973324) (lf 67626072694811) (lf 67626072694811)) (lf 3391773) (lf 7379517368183718068248))) (node (node (node (lf 15944059559947) (lf 9298059818845317169180) (lf 15944059559947) (lf 15944059559947)) (node (lf 11953940559313576148996) (lf 12818284586) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389533805) (lf 114355383959608) (lf 8389533805) (lf 8389533805)) (lf 3162467)) (node (node (lf 14429905047) (lf 138546787516462) (lf 14429905047) (lf 14429905047)) (node (lf 5436383245) (lf 7248535644) (lf 5436383245) (lf 5436383245)) (node (lf 66528305946681) (lf 945870277937086544) (lf 66528305946681) (lf 66528305946681)) (lf 109955995140131)) (node (node (lf 778263) (lf 9298167921729048674362) (lf 778263) (lf 778263)) (node (lf 16443285653) (lf 3758407692) (lf 16443285653) (lf 16443285653)) (lf 9445859000902036996286) (lf 1008916274136809488)) (node (node (lf 65424767508519) (lf 12818104328) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 891794094777925652) (lf 6510321693) (lf 6510321693)) (lf 3260715) (lf 7896107267041817853976))) (node (node (node (lf 82209907356971112272592904) (lf 4295393326) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8486466157489704943750) (lf 134148203995192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323209296) (lf 891820483057057852) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178869)) (node (node (lf 972865490711134356) (lf 113254932676660) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 114912858300615) (lf 114354578096136) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389615723) (lf 134148204101736) (lf 8389615723) (lf 8389615723)) (lf 900803493189845008)) (node (node (lf 2214830105) (lf 1135030259721961536) (lf 2214830105) (lf 2214830105)) (node (lf 53332287348809) (lf 108856349229068) (lf 53332287348809) (lf 53332287348809)) (lf 3187075) (lf 136347495825424)) (node (node (lf 35737953542169) (lf 12818137100) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471083827036192) (lf 1098959680724238356) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3408193) (lf 1008889886931681304)))) (node (node (node (node (lf 872488965) (lf 85766202359836) (lf 872488965) (lf 872488965)) (node (lf 68723839311931) (lf 12818677772) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 945853784457363506) (lf 7047258181) (lf 7047258181)) (lf 3490125)) (node (node (lf 29138736029715) (lf 1135009369000722478) (lf 29138736029715) (lf 29138736029715)) (node (lf 57730333745161) (lf 108858631249990) (lf 57730333745161) (lf 57730333745161)) (node (lf 13724936103172250681396) (lf 1098997064119550012) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3441023)) (node (node (lf 14698111115) (lf 1117012562409111604) (lf 14698111115) (lf 14698111115)) (node (lf 6510223377) (lf 6174507016) (lf 6510223377) (lf 6510223377)) (lf 114852675792889672121417788) (lf 113254932529168)) (node (node (lf 10994736874783047434250) (lf 9150548944137946316878) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441666201) (lf 107759119400972) (lf 119311441666201) (lf 119311441666201)) (lf 3391763) (lf 1134990677302951960))) (node (node (node (lf 40133852274697) (lf 9297996768450533867548) (lf 40133852274697) (lf 40133852274697)) (node (lf 96718788228421268288241696) (lf 81371108990996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028488) (lf 936856480001851448) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3277145)) (node (node (lf 3691192343) (lf 1135020364117164078) (lf 3691192343) (lf 3691192343)) (node (lf 1053955576127045770) (lf 122609640112210) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130791) (lf 972885278631592004) (lf 16712130791) (lf 16712130791)) (lf 123151745138723)) (node (node (lf 87971467575444) (lf 8265069186607118663734) (lf 87971467575444) (lf 87971467575444)) (node (lf 12470512451469747699730) (lf 7248609288) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105595) (lf 100059853537296)) (node (node (lf 64325255864371) (lf 1008926170815397978) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126021967331868874) (lf 7248510988) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522845) (lf 9297978751853001097240))) (node (node (node (lf 1140957189) (lf 8043744272225569259548) (lf 1140957189) (lf 1140957189)) (node (lf 98531217821735768226848834) (lf 14966161450) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584210991) (lf 115454895603768) (lf 7584210991) (lf 7584210991)) (lf 3178857)) (node (node (lf 48929945346057) (lf 900819985864507444) (lf 48929945346057) (lf 48929945346057)) (node (lf 7315628101) (lf 12818677864) (lf 7315628101) (lf 7315628101)) (node (lf 113643749955258445950812216) (lf 114356457799760) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 138546787123235)) (node (node (lf 1319055) (lf 1117002666804314176) (lf 1319055) (lf 1319055)) (node (lf 1098997070428668052) (lf 6979633164) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8658067521) (lf 1008919572671741968)) (node (node (lf 93696104730989123407855638) (lf 122609103093768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 81370840268820) (lf 794719) (lf 794719)) (lf 3457327) (lf 9150485864056349065240))) (node (node (node (lf 10035389081661512712200) (lf 123151745187886) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 40136939708425) (lf 891820484734795844) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679219) (lf 107758314094652) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 118757994471572) (lf 7516717108) (lf 118757994471572) (lf 118757994471572)) (node (lf 131405532717255) (lf 936830091722391560) (lf 131405532717255) (lf 131405532717255)) (lf 16980599003) (lf 83570400100368)) (node (node (lf 2214797329) (lf 8265069196502723313736) (lf 2214797329) (lf 2214797329)) (node (lf 48934106505241) (lf 118753161838604) (lf 48934106505241) (lf 48934106505241)) (lf 3285391) (lf 6715317487938654404632)) (node (node (lf 11511308765289750364184) (lf 107764957872140) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1153045214564843680) (lf 4026990630) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3522881) (lf 1134990677303492632))))) (node (node (node (node (node (lf 90117) (lf 85766202310684) (lf 90117) (lf 90117)) (node (lf 32439015923739) (lf 114355585286156) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 6174507046) (lf 876647) (lf 876647)) (lf 3293509)) (node (node (lf 3422773267) (lf 1008906378532012078) (lf 3422773267) (lf 3422773267)) (node (lf 48933166964745) (lf 107758515617860) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846332147) (lf 108858631045180) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 6107144219) (lf 109958679560244) (lf 6107144219) (lf 6107144219)) (node (lf 1712209) (lf 107756703383560) (lf 1712209) (lf 1712209)) (lf 16846250171) (lf 837755296490422288)) (node (node (lf 6510092321) (lf 8265123239698251857992) (lf 6510092321) (lf 6510092321)) (node (lf 66526426767385) (lf 107756703416332) (lf 66526426767385) (lf 66526426767385)) (lf 3178761) (lf 702645112269930520))) (node (node (node (lf 4630683653) (lf 85769423585308) (lf 4630683653) (lf 4630683653)) (node (lf 68723839311925) (lf 134155384815628) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 107756703416376) (lf 7047274535) (lf 7047274535)) (lf 3539279)) (node (node (lf 10182836931263069331474) (lf 123151745286190) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 119311039013061) (lf 1004418179181199434) (lf 119311039013061) (lf 119311039013061)) (node (lf 16980582645) (lf 7969885260326791331908) (lf 16980582645) (lf 16980582645)) (lf 83567380529176)) (node (node (lf 33537050976269) (lf 138546787516468) (lf 33537050976269) (lf 33537050976269)) (node (lf 62128917192721) (lf 107758314094600) (lf 62128917192721) (lf 62128917192721)) (lf 17181942010) (lf 100059182432272)) (node (node (lf 32439284441139) (lf 1008919573745631310) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564270233) (lf 111057922768908) (lf 14564270233) (lf 14564270233)) (lf 3326229) (lf 927825091356950552))) (node (node (node (lf 9740205143287027277828) (lf 85769423683612) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 614467) (lf 12818284582) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 108858631045176) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 10268893319) (lf 119854284357678) (lf 10268893319) (lf 10268893319)) (node (lf 7315480645) (lf 118754235899992) (lf 7315480645) (lf 7315480645)) (node (lf 16577781975) (lf 1098986069003436100) (lf 16577781975) (lf 16577781975)) (lf 4496818228)) (node (node (lf 270363) (lf 900822184887844922) (lf 270363) (lf 270363)) (node (lf 16443449555) (lf 81367887151116) (lf 16443449555) (lf 16443449555)) (lf 2056439) (lf 102258876825616)) (node (node (lf 64325524332597) (lf 1135030259722092640) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321755) (lf 801722103706828820) (lf 6510321755) (lf 6510321755)) (lf 3162407) (lf 927825091357048856))) (node (node (node (lf 3154255887) (lf 9150593952646429409308) (lf 3154255887) (lf 3154255887)) (node (lf 113812943986823) (lf 107764957872184) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129856946281) (lf 1098997064119550008) (lf 62129856946281) (lf 62129856946281)) (lf 3375473)) (node (node (lf 84628054144109948558278664) (lf 102258876825652) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12249124497688330010636) (lf 134148204101727) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 140754200477940) (lf 118754235875416) (lf 140754200477940) (lf 140754200477940)) (lf 1135017065582231619)) (node (node (lf 1564827) (lf 1008923970718318656) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 6979665932) (lf 135804116066455) (lf 135804116066455)) (lf 8657969217) (lf 1117010363385823248)) (node (node (lf 135252682399894) (lf 12818677768) (lf 135252682399894) (lf 135252682399894)) (node (lf 1827035) (lf 9002902902068126203924) (lf 1827035) (lf 1827035)) (lf 3359031) (lf 8043744270026546003992)))) (node (node (node (node (lf 155655) (lf 981870486713909276) (lf 155655) (lf 155655)) (node (lf 104466155454618) (lf 118753631862796) (lf 104466155454618) (lf 104466155454618)) (node (lf 106994141370981130044981282) (lf 1098976173398360114) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260743)) (node (node (lf 10134659219) (lf 102258876825646) (lf 10134659219) (lf 10134659219)) (node (lf 44535120437257) (lf 122608700719172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846315699) (lf 114356189265980) (lf 16846315699) (lf 16846315699)) (lf 3416479)) (node (node (lf 10537361555) (lf 113257214492724) (lf 10537361555) (lf 10537361555)) (node (lf 62128917192783) (lf 6979780616) (lf 62128917192783) (lf 62128917192783)) (lf 68727329366109) (lf 1116978477548142608)) (node (node (lf 123156108116120) (lf 1008916275210747976) (lf 123156108116120) (lf 123156108116120)) (node (lf 15101272279) (lf 6174507020) (lf 15101272279) (lf 15101272279)) (lf 3326217) (lf 819738698689396760))) (node (node (node (lf 4765048839) (lf 9297978754052024352796) (lf 4765048839) (lf 4765048839)) (node (lf 532543) (lf 891794096455729172) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 118753161871416) (lf 66528037642343) (lf 66528037642343)) (lf 3342675)) (node (node (lf 10268876947) (lf 981894675969933358) (lf 10268876947) (lf 10268876947)) (node (lf 1663051) (lf 1099000918181838922) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 9002902928456405270596) (lf 8121147479) (lf 8121147479)) (lf 85766403784732)) (node (node (lf 85835946946058649289785356) (lf 1008906378532094006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15034097864) (lf 972886377069330440) (lf 15034097864) (lf 15034097864)) (lf 1056863) (lf 113254932578320)) (node (node (lf 102266796662930) (lf 981902374027870294) (lf 102266796662930) (lf 102266796662930)) (node (lf 136904298930329) (lf 114355383959564) (lf 136904298930329) (lf 136904298930329)) (lf 3522841) (lf 1116976278525083672))) (node (node (node (lf 2885902347) (lf 8265042150715703230492) (lf 2885902347) (lf 2885902347)) (node (lf 1663171) (lf 12818677798) (lf 1663171) (lf 1663171)) (node (lf 7584194667) (lf 111057922768952) (lf 7584194667) (lf 7584194667)) (lf 3490145)) (node (node (lf 14429642899) (lf 1117015860944044078) (lf 14429642899) (lf 14429642899)) (node (lf 7315480589) (lf 1099000919121363032) (lf 7315480589) (lf 7315480589)) (node (lf 66528440295481) (lf 1098987168515031110) (lf 66528440295481) (lf 66528440295481)) (lf 136347495333923)) (node (node (lf 221207) (lf 1116994970222854202) (lf 221207) (lf 221207)) (node (lf 16443449541) (lf 81371108376588) (lf 16443449541) (lf 16443449541)) (lf 2023663) (lf 136347495432208)) (node (node (lf 1499191) (lf 6375440392) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 81371108671508) (lf 6241869853) (lf 6241869853)) (lf 3162411) (lf 83570400428056))) (node (node (node (lf 44531361898505) (lf 9298275991627431346204) (lf 44531361898505) (lf 44531361898505)) (node (lf 8486466157489772093634) (lf 122610042732600) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242088) (lf 7248609336) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3482023)) (node (node (lf 84628054252200188107194376) (lf 1116994970222805044) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 100948774286038799349235726) (lf 4026630152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140754200461528) (lf 1098997064119713880) (lf 140754200461528) (lf 140754200461528)) (lf 83566373568528)) (node (node (lf 1826967) (lf 1135026961187029056) (lf 1826967) (lf 1826967)) (node (lf 9076798002144061472918) (lf 1098976173398310924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249018081) (lf 123152819290128)) (node (node (lf 35737953558553) (lf 81370235961356) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095537232) (lf 936830093333495828) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3277117) (lf 9298122867041077215256)))) (node (node (node (node (lf 1204359) (lf 1134992876326207516) (lf 1204359) (lf 1204359)) (node (lf 1126004372998078618) (lf 12818645004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 133056612319426) (lf 882803389674061874) (lf 133056612319426) (lf 133056612319426)) (lf 3162443)) (node (node (lf 12013756563) (lf 1008908577555300398) (lf 12013756563) (lf 12013756563)) (node (lf 57730333810761) (lf 945864779774967878) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727597867061) (lf 118753430536252) (lf 68727597867061) (lf 68727597867061)) (lf 3539325)) (node (node (lf 12550627475) (lf 117655261069364) (lf 12550627475) (lf 12550627475)) (node (lf 7583965257) (lf 108856349261832) (lf 7583965257) (lf 7583965257)) (lf 114852675792889672658419804) (lf 102258474074128)) (node (node (lf 56628540203047) (lf 1135017065582559304) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709622509769) (lf 909834881834975244) (lf 123709622509769) (lf 123709622509769)) (lf 3457297) (lf 1008889885857529880))) (node (node (node (lf 13745036271623) (lf 8264979100320919928860) (lf 13745036271623) (lf 13745036271623)) (node (lf 1564859) (lf 972858889748545556) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040712) (lf 134148203708472) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490135)) (node (node (lf 1237015) (lf 1135017065582231598) (lf 1237015) (lf 1237015)) (node (lf 129207314768011) (lf 122609506025552) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986798679) (lf 936856480807256132) (lf 7986798679) (lf 7986798679)) (lf 4496818222)) (node (node (lf 85837127663780156267462668) (lf 8265042165009354391606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 63228026183699) (lf 972891874627551240) (lf 63228026183699) (lf 63228026183699)) (lf 974943) (lf 7516618768)) (node (node (lf 1089973376620322962) (lf 9298167937122211463254) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357961242) (lf 118754235842572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440925) (lf 8264961083723387158552))) (node (node (node (lf 1140957195) (lf 7896134290838605381660) (lf 1140957195) (lf 1140957195)) (node (lf 13423386818) (lf 107764957872170) (lf 13423386818) (lf 13423386818)) (node (lf 1957999) (lf 114356189265976) (lf 1957999) (lf 1957999)) (lf 3195235)) (node (node (lf 1253401) (lf 1135043453861691438) (lf 1253401) (lf 1253401)) (node (lf 7315628113) (lf 14966161500) (lf 7315628113) (lf 7315628113)) (node (lf 66527500640313) (lf 972891875701358672) (lf 66527500640313) (lf 66527500640313)) (lf 109955995164736)) (node (node (lf 86441664369572614215221262) (lf 981894675969933376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 134154915823812) (lf 4026843148) (lf 134154915823812) (lf 134154915823812)) (lf 8658067577) (lf 109958679560208)) (node (node (lf 65424767508503) (lf 107764957872136) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057693) (lf 936830091722719252) (lf 68725987057693) (lf 68725987057693)) (lf 3309867) (lf 8043681219631762702360))) (node (node (node (lf 10035389073414974177288) (lf 109955995041838) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1646665) (lf 134155384815672) (lf 1646665) (lf 1646665)) (node (lf 13577380161132188991568) (lf 909834881834975292) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3195253)) (node (node (lf 972865490711134356) (lf 117653516058676) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 114912858300559) (lf 6174113800) (lf 114912858300559) (lf 114912858300559)) (lf 8389615707) (lf 963853888912556048)) (node (node (lf 2214830097) (lf 136347495825472) (lf 2214830097) (lf 2214830097)) (node (lf 66526963769431) (lf 111055640920076) (lf 66526963769431) (lf 66526963769431)) (lf 3195139) (lf 138546787516432)) (node (node (lf 66524816023605) (lf 105015306240012) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564909264) (lf 1098959680724336660) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440961) (lf 9150593950447406153752)))) (node (node (node (node (lf 1409359877) (lf 900805692213329948) (lf 1409359877) (lf 1409359877)) (node (lf 33539064504349) (lf 7248535564) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 972875382221635634) (lf 7852630117) (lf 7852630117)) (lf 3359055)) (node (node (lf 29139004465171) (lf 109955995140142) (lf 29139004465171) (lf 29139004465171)) (node (lf 99135754527527676485877768) (lf 108858899685446) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13724918087124272316468) (lf 6980075580) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3473791)) (node (node (lf 14698373275) (lf 123152819290164) (lf 14698373275) (lf 14698373275)) (node (lf 7583965201) (lf 6979813384) (lf 7583965201) (lf 7583965201)) (lf 114852675792886373586534460) (lf 123151745138704)) (node (node (lf 10994736881380117200906) (lf 8265123242996786741326) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101272265) (lf 107759387836428) (lf 15101272265) (lf 15101272265)) (lf 3178773) (lf 819738698689445912))) (node (node (node (lf 79791760533807327459983364) (lf 900805692213428252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11806492703664705601568) (lf 122605479493652) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 107758314094648) (lf 1925227) (lf 1925227)) (lf 3342681)) (node (node (lf 5838675991) (lf 1008923970718318638) (lf 5838675991) (lf 5838675991)) (node (lf 8634058124478159274122) (lf 115455701016658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130775) (lf 107759119597636) (lf 16712130775) (lf 16712130775)) (lf 123151745310766)) (node (node (lf 87971467575444) (lf 1008906379606097974) (lf 87971467575444) (lf 87971467575444)) (node (lf 14698602707) (lf 134148204068872) (lf 14698602707) (lf 14698602707)) (lf 2105591) (lf 900819985864507408)) (node (node (lf 33538661834773) (lf 9150593986731289870426) (lf 33538661834773) (lf 33538661834773)) (node (lf 999919527894007962) (lf 7248609292) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359007) (lf 837753097870065688))) (node (node (node (lf 1946296333) (lf 8265105201110486532124) (lf 1946296333) (lf 1946296333)) (node (lf 98530627489893313900199942) (lf 882810542271004722) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 115455969345592) (lf 7449960527) (lf 7449960527)) (lf 3211625)) (node (node (lf 31337759285257) (lf 1008906378532012084) (lf 31337759285257) (lf 31337759285257)) (node (lf 6241689613) (lf 7248609375) (lf 6241689613) (lf 6241689613)) (node (lf 113643749955258445145505848) (lf 1098992666073071696) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 138546787147840)) (node (node (lf 1564833) (lf 1135017065582231616) (lf 1564833) (lf 1564833)) (node (lf 48934106587207) (lf 7248068620) (lf 48934106587207) (lf 48934106587207)) (lf 8658034801) (lf 113257214492688)) (node (node (lf 93696104730989123407757334) (lf 115455096930312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 81371108704276) (lf 778331) (lf 778331)) (lf 3506479) (lf 9298059816646293913624))) (node (node (node (lf 1204243) (lf 7516618798) (lf 1204243) (lf 1204243)) (node (lf 48933703852103) (lf 1004413780731969604) (lf 48933703852103) (lf 48933703852103)) (node (lf 8255332435) (lf 107759119401020) (lf 8255332435) (lf 8255332435)) (lf 3424633)) (node (node (lf 1269787) (lf 136347495432244) (lf 1269787) (lf 1269787)) (node (lf 131405532717199) (lf 81370034634760) (lf 131405532717199) (lf 131405532717199)) (lf 16980598971) (lf 1116976278524854288)) (node (node (lf 4362346521) (lf 8265105225299742343240) (lf 4362346521) (lf 4362346521)) (node (lf 66526426882073) (lf 6174474252) (lf 66526426882073) (lf 66526426882073)) (lf 3293443) (lf 702645109048705048)) (node (node (lf 1531963) (lf 107758515421196) (lf 1531963) (lf 1531963)) (node (lf 9445746397715736690848) (lf 114354578456614) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3547567) (lf 9298275989428408090648))))) (node (node (node (node (node (lf 155653) (lf 900805692213280796) (lf 155653) (lf 155653)) (node (lf 67623924949035) (lf 122609505796108) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 7248248870) (lf 942183) (lf 942183)) (lf 3342661)) (node (node (lf 5570256915) (lf 100063074762798) (lf 5570256915) (lf 5570256915)) (node (lf 57729259986953) (lf 122608700588100) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662547) (lf 111057922768956) (lf 16443662547) (lf 16443662547)) (lf 3187075)) (node (node (lf 6107127827) (lf 1117002666804314164) (lf 6107127827) (lf 6107127827)) (node (lf 6510223439) (lf 108856349229064) (lf 6510223439) (lf 6510223439)) (lf 16846119099) (lf 85766202163216)) (node (node (lf 10805813401) (lf 981894677446475848) (lf 10805813401) (lf 10805813401)) (node (lf 12691900407449987498056) (lf 111055640952844) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211529) (lf 9150287705672744402968))) (node (node (node (lf 1543577607) (lf 1116978477548339228) (lf 1543577607) (lf 1543577607)) (node (lf 68723839311901) (lf 105013292875796) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 108856349261880) (lf 6912794663) (lf 6912794663)) (lf 3162451)) (node (node (lf 10182836929063844724740) (lf 7516717102) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 118760746303684) (lf 1004421477716131914) (lf 118760746303684) (lf 118760746303684)) (node (lf 138555110105330) (lf 891820484533469252) (lf 138555110105330) (lf 138555110105330)) (lf 1116976278524944408)) (node (node (lf 51129237020685) (lf 1135043453861691444) (lf 51129237020685) (lf 51129237020685)) (node (lf 123709085573321) (lf 107759119400968) (lf 123709085573321) (lf 123709085573321)) (lf 16980590836) (lf 102258474123280)) (node (node (lf 30240126951443) (lf 9150593980134220103758) (lf 30240126951443) (lf 30240126951443)) (node (lf 16711884953) (lf 1098989367538040844) (lf 16711884953) (lf 16711884953)) (lf 3408153) (lf 963853888912785432))) (node (node (node (lf 1812045835) (lf 1116978477548437532) (lf 1812045835) (lf 1812045835)) (node (lf 680003) (lf 107764957872166) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 108858899480632) (lf 16846250187) (lf 16846250187)) (lf 3408225)) (node (node (lf 12282175639) (lf 1117012562409111598) (lf 12282175639) (lf 12282175639)) (node (lf 5033730061) (lf 118754504335448) (lf 5033730061) (lf 5033730061)) (node (lf 16577781943) (lf 972886378143219782) (lf 16577781943) (lf 16577781943)) (lf 123151745187875)) (node (node (lf 270359) (lf 963872580610555962) (lf 270359) (lf 270359)) (node (lf 16443400389) (lf 882786895388639244) (lf 16443400389) (lf 16443400389)) (lf 2056431) (lf 1135009369000722448)) (node (node (lf 64325255864341) (lf 9298276029010826690656) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 81367887446036) (lf 68725987057755) (lf 68725987057755)) (lf 3211559) (lf 963853888912883736))) (node (node (node (lf 5301739535) (lf 9298167905236374257692) (lf 5301739535) (lf 5301739535)) (node (lf 127008023060679) (lf 107758515421240) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084186217) (lf 6980075576) (lf 70926084186217) (lf 70926084186217)) (lf 3408241)) (node (node (lf 84628054252200188107210772) (lf 900822184887795764) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12249124504285802479628) (lf 134155384815724) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1153058410315284696) (lf 118754504310872) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1008919579315667022)) (node (node (lf 1826971) (lf 1117010363385823296) (lf 1826971) (lf 1826971)) (node (lf 9076798002144061571270) (lf 7248101388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8657838145) (lf 1008926169741606928)) (node (node (lf 35737953558581) (lf 7248535560) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 909808495837659156) (lf 1827031) (lf 1827031)) (lf 3424567) (lf 8265105198911463276568)))) (node (node (node (node (lf 286739) (lf 1008892084880785436) (lf 286739) (lf 286739)) (node (lf 137451705688242) (lf 122610042732556) (lf 137451705688242) (lf 137451705688242)) (node (lf 1925351) (lf 972875381952970802) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 10403094675) (lf 900822184887795758) (lf 10403094675) (lf 10403094675)) (node (lf 57730333745221) (lf 1098986074036666436) (lf 57730333745221) (lf 57730333745221)) (node (lf 16309182643) (lf 114356457701436) (lf 16309182643) (lf 16309182643)) (lf 3441021)) (node (node (lf 10537361547) (lf 1117005965339246644) (lf 10537361547) (lf 10537361547)) (node (lf 53331750412305) (lf 7248216072) (lf 53331750412305) (lf 53331750412305)) (lf 68727329366077) (lf 1134992876326060048)) (node (node (lf 319523) (lf 9150593976835685220424) (lf 319523) (lf 319523)) (node (lf 14564384969) (lf 6979813388) (lf 14564384969) (lf 14564384969)) (lf 3375377) (lf 837753097467314200))) (node (node (node (lf 13355835527) (lf 837755296893321244) (lf 13355835527) (lf 13355835527)) (node (lf 516155) (lf 1004413777510744084) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 6174507064) (lf 66528037642341) (lf 66528037642341)) (lf 3359063)) (node (node (lf 10537312403) (lf 1008916274136809518) (lf 10537312403) (lf 10537312403)) (node (lf 6107553867) (lf 114355585384528) (lf 6107553867) (lf 6107553867)) (node (lf 8121147447) (lf 909834883042984004) (lf 8121147447) (lf 8121147447)) (lf 1116978477548199964)) (node (node (lf 85837127537679366701088780) (lf 100063074844726) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728595) (lf 108858631045128) (lf 1728595) (lf 1728595)) (lf 1007727) (lf 117653515960336)) (node (node (lf 133053390700723) (lf 9150566962934502342742) (lf 133053390700723) (lf 133053390700723)) (node (lf 136903761928345) (lf 114356189265932) (lf 136903761928345) (lf 136903761928345)) (lf 3244315) (lf 1134990677303001112))) (node (node (node (lf 5033517067) (lf 900805694897848348) (lf 5033517067) (lf 5033517067)) (node (lf 1728707) (lf 14966161446) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 945870276460675128) (lf 68727060930661) (lf 68727060930661)) (lf 3514795)) (node (node (lf 12282159239) (lf 1135030259721961518) (lf 12282159239) (lf 12282159239)) (node (lf 6241787973) (lf 6980100188) (lf 6241787973) (lf 6241787973)) (node (lf 66528306077785) (lf 111057922916426) (lf 66528306077785) (lf 66528306077785)) (lf 136347495456820)) (node (node (lf 221199) (lf 1135009369000771642) (lf 221199) (lf 221199)) (node (lf 14564237461) (lf 1098959680723648524) (lf 14564237461) (lf 14564237461)) (lf 2023647) (lf 138546787123216)) (node (node (lf 31339772796967) (lf 14965374984) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1098959680723943444) (lf 68725718605853) (lf 68725718605853)) (lf 3195179) (lf 1116976278525181976))) (node (node (node (lf 44531361882121) (lf 100059182432302) (lf 44531361882121) (lf 44531361882121)) (node (lf 7896134315035445444742) (lf 6980100152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577312605488510992464) (lf 134148204068920) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545)) (node (node (lf 119307280507029) (lf 1135009369000722484) (lf 119307280507029) (lf 119307280507029)) (node (lf 100949364644900102929465358) (lf 107756703023112) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056315) (lf 7248609372) (lf 2056315) (lf 2056315)) (lf 819738698689216528)) (node (node (lf 1564815) (lf 123152819290176) (lf 1564815) (lf 1564815)) (node (lf 9076798001593970114710) (lf 4026990604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304157634784) (lf 1117015860944044048)) (node (node (lf 66524816023607) (lf 122605478772748) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095537184) (lf 9002947938064399990804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3350935) (lf 8265123213309972791320)))) (node (node (node (node (lf 1204363) (lf 819740897712701468) (lf 1204363) (lf 1204363)) (node (lf 35738222026805) (lf 6980100108) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 891810588928819250) (lf 7315726437) (lf 7315726437)) (lf 3391821)) (node (node (lf 14161436819) (lf 102262098051118) (lf 14161436819) (lf 14161436819)) (node (lf 48933703852041) (lf 972886377539240006) (lf 48933703852041) (lf 48933703852041)) (node (lf 13724936103172250681444) (lf 118754235842620) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3359103)) (node (node (lf 14698111123) (lf 1135024762163740724) (lf 14698111123) (lf 14698111123)) (node (lf 5436416017) (lf 114354578489352) (lf 5436416017) (lf 5436416017)) (lf 114852675792889672658419772) (lf 4295344144)) (node (node (lf 10847144907794593103878) (lf 9298276015816687157320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 136904298930391) (lf 936856480001851404) (lf 136904298930391) (lf 136904298930391)) (lf 3490065) (lf 83570400280600))) (node (node (node (lf 13745036271621) (lf 837755300114546716) (lf 13745036271621) (lf 13745036271621)) (node (lf 1564855) (lf 122605479362580) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004680) (lf 891820483057057848) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539287)) (node (node (lf 1677910035) (lf 1008919572671741998) (lf 1677910035) (lf 1677910035)) (node (lf 1053962173398212802) (lf 1098992666073096272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986667575) (lf 936856481612562500) (lf 7986667575) (lf 7986667575)) (lf 117653515911203)) (node (node (lf 85837127663781805736230924) (lf 9150485880549023481910) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12470512453668972421186) (lf 114356189265928) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 909407) (lf 136347495333904)) (node (node (lf 33538930286643) (lf 1117010363386036310) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 1098997064119549964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473693) (lf 819738702581776408))) (node (node (node (lf 1946263563) (lf 8043708243428550230044) (lf 1946263563) (lf 1946263563)) (node (lf 1630279) (lf 115461539381290) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 114356457701432) (lf 7584211051) (lf 7584211051)) (lf 3228003)) (node (node (lf 13745439023113) (lf 837769590141796404) (lf 13745439023113) (lf 13745439023113)) (node (lf 6241787917) (lf 134148203995228) (lf 6241787917) (lf 6241787917)) (node (lf 113643749955258445950943320) (lf 972891875969794128) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 136347495432227)) (node (node (lf 1319067) (lf 1008916274136809536) (lf 1319067) (lf 1319067)) (node (lf 118761350267028) (lf 107756703236108) (lf 118761350267028) (lf 118761350267028)) (lf 8658067569) (lf 1117002666804314128)) (node (node (lf 30239992635415) (lf 107758515421192) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 972858889278554132) (lf 8389369885) (lf 8389369885)) (lf 3359023) (lf 8265042148516679974936))) (node (node (node (lf 10035389081661512728588) (lf 113254932578350) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 48933166964805) (lf 107764957872188) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990771) (lf 936856480001851452) (lf 1990771) (lf 1990771)) (lf 3277173)) (node (node (lf 118757524684948) (lf 119852807749684) (lf 118757524684948) (lf 118757524684948)) (node (lf 131405666967751) (lf 6979420168) (lf 131405666967751) (lf 131405666967751)) (lf 8389615675) (lf 981868287690473488)) (node (node (lf 4362346525) (lf 138546787516480) (lf 4362346525) (lf 4362346525)) (node (lf 53332287348761) (lf 114354578456588) (lf 53332287348761) (lf 53332287348761)) (lf 3219847) (lf 702645107840745496)) (node (node (lf 66524279119897) (lf 12818251788) (lf 66524279119897) (lf 66524279119897)) (node (lf 1013431976446263456) (lf 1098959680724369428) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473729) (lf 9298167903037351002136)))) (node (node (node (node (lf 4630585349) (lf 927827290380206108) (lf 4630585349) (lf 4630585349)) (node (lf 68723570860085) (lf 14966161420) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 97863514947634) (lf 7315693637) (lf 7315693637)) (lf 3408207)) (node (node (lf 29139004497941) (lf 113254932676654) (lf 29139004497941) (lf 29139004497941)) (node (lf 114912455614661) (lf 122608834936902) (lf 114912455614661) (lf 114912455614661)) (node (lf 13724936101522781798452) (lf 7248511036) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3506559)) (node (node (lf 1286173) (lf 1117015860944044084) (lf 1286173) (lf 1286173)) (node (lf 62128917192777) (lf 7248248840) (lf 62128917192777) (lf 62128917192777)) (lf 140754468946164) (lf 7516569616)) (node (node (lf 11142328850567594852366) (lf 981897975981359182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711950553) (lf 1098986069003108364) (lf 16711950553) (lf 16711950553)) (lf 3195157) (lf 837753097467363352))) (node (node (node (lf 9740205138888510980100) (lf 963856087936139292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11806492703664705568800) (lf 12818137126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 107759119401016) (lf 8255283307) (lf 8255283307)) (lf 3391835)) (node (node (lf 3691175955) (lf 117655261069358) (lf 3691175955) (lf 3691175955)) (node (lf 6241787979) (lf 115455969452114) (lf 6241787979) (lf 6241787979)) (node (lf 16712130743) (lf 107759388033092) (lf 16712130743) (lf 16712130743)) (lf 138546786975779)) (node (node (lf 10738704538) (lf 9150593966940080570422) (lf 10738704538) (lf 10738704538)) (node (lf 16309215443) (lf 81366410756108) (lf 16309215443) (lf 16309215443)) (lf 2105583) (lf 1008906378532012048)) (node (node (lf 64325524299827) (lf 9298167939321234718810) (lf 64325524299827) (lf 64325524299827)) (node (lf 1126021967331868826) (lf 134148204068876) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3473695) (lf 9150422813661565763608))) (node (node (node (lf 1171471) (lf 8265123215508996046876) (lf 1171471) (lf 1171471)) (node (lf 98531217785703672605851654) (lf 105015306715186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 1098993765584617528) (lf 7449731119) (lf 7449731119)) (lf 3260777)) (node (node (lf 48929945329673) (lf 100063074762804) (lf 48929945329673) (lf 48929945329673)) (node (lf 7315431437) (lf 14966161512) (lf 7315431437) (lf 7315431437)) (node (lf 113643749955257345633878072) (lf 114356457898064) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 109958679560227)) (node (node (lf 1826977) (lf 981897974504865856) (lf 1826977) (lf 1826977)) (node (lf 103366625961301253300994070) (lf 134148203528204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8658034785) (lf 1117005965339246608)) (node (node (lf 104465887019158) (lf 118753631862792) (lf 104465887019158) (lf 104465887019158)) (node (lf 778327) (lf 7453367392674450538516) (lf 778327) (lf 778327)) (lf 3522863) (lf 8043708241229526974488))) (node (node (node (lf 1543675923) (lf 136347495333934) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874311) (lf 936856481008582724) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255332403) (lf 107759387836476) (lf 8255332403) (lf 8255332403)) (lf 3449251)) (node (node (lf 1946378259) (lf 138546787123252) (lf 1946378259) (lf 1946378259)) (node (lf 8781650092566125297862) (lf 1098959680723648520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846315739) (lf 1134990677302771728)) (node (node (lf 6509830169) (lf 963880278936961096) (lf 6509830169) (lf 6509830169)) (node (lf 66526963769417) (lf 6979780620) (lf 66526963769417) (lf 66526963769417)) (lf 3318163) (lf 7379400274593406222360)) (node (node (lf 33539064487979) (lf 122608700391436) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 6174474278) (lf 843877) (lf 843877)) (lf 3178821) (lf 85765397004316))))) (node (node (node (node (node (lf 286725) (lf 927827290380156956) (lf 286725) (lf 286725)) (node (lf 67623924883483) (lf 115455096930316) (lf 67623924883483) (lf 67623924883483)) (node (lf 876611) (lf 97860561862706) (lf 876611) (lf 876611)) (lf 3162439)) (node (node (lf 5570453523) (lf 1116992771199516718) (lf 5570453523) (lf 5570453523)) (node (lf 48933703852101) (lf 107759119622212) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443662515) (lf 972891874627551292) (lf 16443662515) (lf 16443662515)) (lf 3219847)) (node (node (lf 6107389979) (lf 1135017065582231604) (lf 6107389979) (lf 6107389979)) (node (lf 7583965263) (lf 114354578456584) (lf 7583965263) (lf 7583965263)) (lf 2072701) (lf 1008892084880637968)) (node (node (lf 15100813469) (lf 9150566955237920948296) (lf 15100813469) (lf 15100813469)) (node (lf 12691792317210438467608) (lf 114354578489356) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260681) (lf 9297861658262689251352))) (node (node (node (lf 2617319431) (lf 1134992876326256668) (lf 2617319431) (lf 2617319431)) (node (lf 68723570810909) (lf 81370236256276) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 114354578489400) (lf 16040911047) (lf 16040911047)) (lf 3195219)) (node (node (lf 10182836931262867980292) (lf 136347495432238) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 118761216090310) (lf 122609103241290) (lf 118761216090310) (lf 118761216090310)) (node (lf 2023543) (lf 891820485338775620) (lf 2023543) (lf 2023543)) (lf 1116976278525206552)) (node (node (lf 51131384569877) (lf 837769590544482358) (lf 51131384569877) (lf 51131384569877)) (node (lf 14027440328) (lf 107759387836424) (lf 14027440328) (lf 14027440328)) (lf 17181942004) (lf 4295393296)) (node (node (lf 92487031301390908245950482) (lf 1117005965339525198) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136904298930377) (lf 945870276460675084) (lf 136904298930377) (lf 136904298930377)) (lf 3424537) (lf 1008889885857579032))) (node (node (node (lf 2885787659) (lf 1134992876326354972) (lf 2885787659) (lf 2885787659)) (node (lf 1614019) (lf 107758515421222) (lf 1614019) (lf 1614019)) (node (lf 137454927306954) (lf 1098987168514752568) (lf 137454927306954) (lf 137454927306954)) (lf 3440993)) (node (node (lf 14429659287) (lf 1135026961187029038) (lf 14429659287) (lf 14429659287)) (node (lf 7315628107) (lf 122610042896472) (lf 7315628107) (lf 7315628107)) (node (lf 16577650871) (lf 9002983994349209714758) (lf 16577650871) (lf 16577650871)) (lf 123151745310772)) (node (node (lf 270351) (lf 1008908577555349562) (lf 270351) (lf 270351)) (node (lf 14161584277) (lf 909808493555515404) (lf 14161584277) (lf 14161584277)) (lf 2056415) (lf 109955995140112)) (node (node (lf 64325524299797) (lf 1135043453861691504) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 936830091722686484) (lf 53332555816989) (lf 53332555816989)) (lf 3227943) (lf 981868287690801176))) (node (node (node (lf 113259295359110) (lf 1116978477548830748) (lf 113259295359110) (lf 113259295359110)) (node (lf 118210990497927) (lf 122609505796152) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722695761) (lf 7248511032) (lf 62129722695761) (lf 62129722695761)) (lf 3441009)) (node (node (lf 84628054252196339615170568) (lf 1008908577555300404) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12249124504285802430476) (lf 81365202731016) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 136905708437720) (lf 1098997064119582808) (lf 136905708437720) (lf 136905708437720)) (lf 702645106632753168)) (node (node (lf 1237135) (lf 1008926169741606976) (lf 1237135) (lf 1237135)) (node (lf 8191327264458147414166) (lf 134148203560972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050873) (lf 119854284357648)) (node (node (lf 31339772813337) (lf 134148203995144) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 7969930269934786052116) (lf 1827023) (lf 1827023)) (lf 3178809) (lf 963853890657894424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769423536156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1126004372998078618) (lf 6376095756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 97862709379122) (lf 1990887) (lf 1990887)) (lf 3342663)) (node (node (lf 12013707411) (lf 927843783054671918) (lf 12013707411) (lf 12013707411)) (node (lf 48933166948361) (lf 1098986069003329604) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007157) (lf 1098992666072973372) (lf 2007157) (lf 2007157)) (lf 3473789)) (node (node (lf 12550643867) (lf 1135020364117164084) (lf 12550643867) (lf 12550643867)) (node (lf 62127843434513) (lf 134148203675656) (lf 62127843434513) (lf 62127843434513)) (lf 68727329235005) (lf 3490037776)) (node (node (lf 352291) (lf 9298167929425630068808) (lf 352291) (lf 352291)) (node (lf 16711885015) (lf 7248248844) (lf 16711885015) (lf 16711885015)) (lf 3408145) (lf 83567179055128))) (node (node (node (lf 13355901063) (lf 7379535384781250838556) (lf 13355901063) (lf 13355901063)) (node (lf 516151) (lf 936830092729516052) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 6979813432) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)) (node (node (lf 10537345173) (lf 109958679560238) (lf 10537345173) (lf 10537345173)) (node (lf 99740291233317385788735498) (lf 122609505894480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896983) (lf 909834884116725828) (lf 7986896983) (lf 7986896983)) (lf 1116978477548462108)) (node (node (lf 85837127663781805736280084) (lf 1116992771199598646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 63228026216531) (lf 108858899480584) (lf 63228026216531) (lf 63228026216531)) (lf 1007711) (lf 119852807651344)) (node (node (lf 133053122240658) (lf 1008923971792142422) (lf 133053122240658) (lf 133053122240658)) (node (lf 9150593986187843141784) (lf 114356457701388) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3375389) (lf 819738699360550936))) (node (node (node (lf 111061010333835) (lf 9150485866255372320796) (lf 111061010333835) (lf 111061010333835)) (node (lf 1613893) (lf 134153237332006) (lf 1613893) (lf 1613893)) (node (lf 7584194661) (lf 972891874627551288) (lf 7584194661) (lf 7584194661)) (lf 3539297)) (node (node (lf 14429642887) (lf 136347495825454) (lf 14429642887) (lf 14429642887)) (node (lf 7315529797) (lf 14966128732) (lf 7315529797) (lf 7315529797)) (node (lf 66528306077753) (lf 1098989367538319434) (lf 66528306077753) (lf 66528306077753)) (lf 138546787147828)) (node (node (lf 188431) (lf 9298059835337991585850) (lf 188431) (lf 188431)) (node (lf 16443449493) (lf 97859890626572) (lf 16443449493) (lf 16443449493)) (lf 2023615) (lf 981894675969933328)) (node (node (lf 31339772698647) (lf 81370235961352) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 882786895388966932) (lf 8389402717) (lf 8389402717)) (lf 3244331) (lf 1134990677303099416))) (node (node (node (lf 10035172900632860393480) (lf 102258474123310) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8486466154191170060422) (lf 12818677816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242064) (lf 134148204101688) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539313)) (node (node (lf 87971199107220) (lf 109955995140148) (lf 87971199107220) (lf 87971199107220)) (node (lf 100949364644900102929432590) (lf 108856348868616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389615731) (lf 134148204068956) (lf 8389615731) (lf 8389615731)) (lf 83567178874896)) (node (node (lf 8191210140627507527822) (lf 1117015860944044096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1777753) (lf 107756703383564) (lf 1777753) (lf 1777753)) (lf 3162371) (lf 1135030259721961488)) (node (node (lf 66524279136281) (lf 12818104332) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471084095471648) (lf 9002983966861419020308) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3375425) (lf 9150566928849641881624)))) (node (node (node (node (lf 106662426919046) (lf 837755296490618908) (lf 106662426919046) (lf 106662426919046)) (node (lf 35738222026781) (lf 14966128652) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 936846585202606130) (lf 7852597349) (lf 7852597349)) (lf 3457357)) (node (node (lf 1220629) (lf 1116994970222805038) (lf 1220629) (lf 1220629)) (node (lf 57729796874249) (lf 108858027245638) (lf 57729796874249) (lf 57729796874249)) (node (lf 112434676557187077582389300) (lf 118754504278076) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3383707)) (node (node (lf 12550627467) (lf 119854284357684) (lf 12550627467) (lf 12550627467)) (node (lf 7584096337) (lf 118753161871368) (lf 7584096337) (lf 7584096337)) (lf 114852675792889672658288700) (lf 109955994992656)) (node (node (lf 10847144912192639614982) (lf 8265105228598277226574) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709622509721) (lf 107758314094604) (lf 123709622509721) (lf 123709622509721)) (lf 3522833) (lf 1116976278525034520))) (node (node (node (lf 40133315338245) (lf 9150422815860589019164) (lf 40133315338245) (lf 40133315338245)) (node (lf 11806492703664705601592) (lf 81370840555540) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044872) (lf 909834881834975288) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3178841)) (node (node (lf 1677910023) (lf 1117005965339246638) (lf 1677910023) (lf 1677910023)) (node (lf 981897982089117834) (lf 972892974609006674) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130803) (lf 936856481880997956) (lf 16712130803) (lf 16712130803)) (lf 117653516083246)) (node (node (lf 87971467575444) (lf 9298059833138968330294) (lf 87971467575444) (lf 87971467575444)) (node (lf 12470404365078690807826) (lf 118754235842568) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 115457138689183988937637950) (lf 138546787024912)) (node (node (lf 31339638579221) (lf 9298276023513268551766) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 6980075532) (lf 138003407855819) (lf 138003407855819)) (lf 3490077) (lf 9150404799263056248856))) (node (node (node (lf 15944059559941) (lf 8265069172313467502620) (lf 15944059559941) (lf 15944059559941)) (node (lf 47834058006599) (lf 12818677802) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 1098992666072973368) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 31337759301641) (lf 100059853537332) (lf 31337759301641) (lf 31337759301641)) (node (lf 7315529741) (lf 134155384815708) (lf 7315529741) (lf 7315529741)) (node (lf 113643749955258445950943288) (lf 9002983999846767853648) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 136347495456832)) (node (node (lf 1319063) (lf 109958679560256) (lf 1319063) (lf 1319063)) (node (lf 134154915823764) (lf 114354578309132) (lf 134154915823764) (lf 134154915823764)) (lf 8658067553) (lf 1135017065582231568)) (node (node (lf 65424633258023) (lf 108858027065352) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 81370034962452) (lf 1826911) (lf 1826911)) (lf 3440943) (lf 900803495874592792))) (node (node (node (lf 10035389081661512728584) (lf 117653515960366) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 57729259987013) (lf 12818677820) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679251) (lf 972885277557686332) (lf 7852679251) (lf 7852679251)) (lf 3309941)) (node (node (lf 118757994471574) (lf 123151745286196) (lf 118757994471574) (lf 118757994471574)) (node (lf 114912858267791) (lf 81367887151112) (lf 114912858267791) (lf 114912858267791)) (lf 8255135803) (lf 1008889885857349648)) (node (node (lf 6509830173) (lf 1135043453861691456) (lf 6509830173) (lf 6509830173)) (node (lf 66526426882121) (lf 115454224302092) (lf 66526426882121) (lf 66526426882121)) (lf 3227907) (lf 702645108243398680)) (node (node (lf 66524816023577) (lf 12818284556) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564909216) (lf 97863783039014) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3506497) (lf 1116976278525575192)))) (node (node (node (node (lf 1409392645) (lf 963856087936040988) (lf 1409392645) (lf 1409392645)) (node (lf 68723570860061) (lf 134153237331980) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1098976173398655026) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 29139004465157) (lf 117653516058670) (lf 29139004465157) (lf 29139004465157)) (node (lf 119310502125765) (lf 1098987168514957382) (lf 119310502125765) (lf 119310502125765)) (node (lf 13724936103172250566708) (lf 7248609340) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539327)) (node (node (lf 15944730714125) (lf 1135030259721961524) (lf 15944730714125) (lf 15944730714125)) (node (lf 53331750363153) (lf 891820483057057800) (lf 53331750363153) (lf 53331750363153)) (lf 140754468946164) (lf 136347495284752)) (node (node (lf 11142328850567594819598) (lf 9150566958536455831630) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101272217) (lf 108858631045132) (lf 15101272217) (lf 15101272217)) (lf 3277077) (lf 83567179104280))) (node (node (node (lf 9740205143286557491204) (lf 981870486714056732) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 565315) (lf 105015306240038) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 107759387836472) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 5838921751) (lf 1117010363385823278) (lf 5838921751) (lf 5838921751)) (node (lf 5436432397) (lf 122609640243282) (lf 5436432397) (lf 5436432397)) (node (lf 16577880279) (lf 107759388131396) (lf 16577880279) (lf 16577880279)) (lf 138546787147822)) (node (node (lf 10537353364) (lf 1116992771199991862) (lf 10537353364) (lf 10537353364)) (node (lf 8929206034056095482002) (lf 81366679191564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105567) (lf 100063074762768)) (node (node (lf 64324987412501) (lf 1117012562409291866) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126021967331803290) (lf 134148204101644) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3490079) (lf 9297996766251510611992))) (node (node (node (lf 1140973579) (lf 9298140883638609985564) (lf 1140973579) (lf 1140973579)) (node (lf 98531217821732469624815622) (lf 122607492759602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 118753430536248) (lf 16040911055) (lf 16040911055)) (lf 3309929)) (node (node (lf 48932092846101) (lf 1116992771199516724) (lf 48932092846101) (lf 48932092846101)) (node (lf 7315628045) (lf 134148204068959) (lf 7315628045) (lf 7315628045)) (node (lf 141303956283609) (lf 1098992666073170000) (lf 141303956283609) (lf 141303956283609)) (lf 109958679560259)) (node (node (lf 1269911) (lf 1117005965339246656) (lf 1269911) (lf 1269911)) (node (lf 103367511432038939215151126) (lf 107756703268876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8658034753) (lf 981902372551442448)) (node (node (lf 135252682399922) (lf 14966030344) (lf 135252682399922) (lf 135252682399922)) (node (lf 778319) (lf 882786898073387028) (lf 778319) (lf 778319)) (lf 3162419) (lf 8265069170114444247064))) (node (node (node (lf 1812111379) (lf 138546787024942) (lf 1812111379) (lf 1812111379)) (node (lf 44535120453641) (lf 945863686705791044) (lf 44535120453641) (lf 44535120453641)) (node (lf 7718199347) (lf 972886377069330492) (lf 7718199347) (lf 7718199347)) (lf 3473785)) (node (node (lf 1946378251) (lf 963880277192015924) (lf 1946378251) (lf 1946378251)) (node (lf 8781650092566125297806) (lf 97862709297160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846315707) (lf 85764994203664)) (node (node (lf 4362346513) (lf 9150548940839411433544) (lf 4362346513) (lf 4362346513)) (node (lf 53332287234073) (lf 7248216076) (lf 53332287234073) (lf 53332287234073)) (lf 3326211) (lf 7600761203478323494936)) (node (node (lf 33539064422427) (lf 108858027065356) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 107756703416358) (lf 876645) (lf 876645)) (lf 3195205) (lf 819740897712652316))))))
set_option maxRecDepth 524288 in
private def p18977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222330c68b0d1118f6345863c8c2b1a2c30a45bf8d2e16fa2bfc6970afd18b634b862c8c371a5c30d45e98d2e17a22f1c6970bc5195e33086748c73198431c45eb8cc217aa084c679021116f634285bc8adf1a142b746258d0a189229bc69b0a6d194e34f85368ca31a7429b45c18d3214da2dfc6950a6d102e329840a8b7b194420545bb8cae102a0a9c5bf02a516b62de81528b3317040a9457f8b76054a084c5ad021102262cc8088801f15fc007457b8af6003a2bbc577001d15ce2b9800e8adf15bc00745b182ee0f641f786450d1616c4080812f0d1213d428b86430d2e17a40df8209845a08221d9c3db07650d7e1ee835e86bb0f741ae436187ba0d82175c3df05d50bbe1ef82ee87db0f641f643eb87b20faa68dc2331a45170e1f185c296cf0f8468d460387ca180a332c18116cd110e2b28664809b110c0264b6384962d8a5b2c48d16c934e60c3865a8c5309043144253848e094a1dcc3e307710aee12582ba856f092c15b42b584960ad217ec3e705f90c061f3830083bf08d40ef41e3846a078a106c2330419082e119820a867f093419f426f849209ba1b6c3e506d90dae1f2836a86d30f941b441dd846a07720f0c23503c109c6124827084d70924135426d849209b215cc24b05710d961f2836486cf0f941b343c187c60f021dec3e307790eee1f183ba877f0f8c1df43f587c20fd21f9c3e107e50fe61f083f88c130f943044d3781ca34d632385a78cfa169a699c14d025534c605780f09a5f008c1284d2d881e1292319c64d0c65179633e85e49a57043c09b45cf893609442e786769a53168433b4d2783120ea407b4251847e09421fbc39b07ed33de08b8cf69a4b05dc327812f0b7317ec2dc4d2389f608321f8c3d907e1348611a80c503b92bee323867b8cfa19ea579cd2115cf2bcc093812915cd2bce57d812315e5348657b8aeb024a2c625d2c2c305ba2e9268fc53b0a861472107c233041d34760aa815f01dd346e1d4818907ed069e68c818502be04ea0c8c191034d34660c280ee9a2f10840148435007e345632f85898c821622689c063033d084611982109a2308cc27d82109a1f043c09e4d0d8aa6124c28b4cc5883210d21c4c35b071132e60c780470335328e6628cb9050a328a662c29104f233124bdc38312f52e861bd837506f226325c9cb9317422e5c1618bb897432e4c5d082c117352e8e148841904a12e861638b9397462e8416c8b928f371edc3cd8d0d11ae07dc46f4d0d83d607bc47d479b8f6e1eac3cd81ed0f3d19562a1853909d1180e0638368842708cc24184870425175616482c5197901360c7804d0335173e32086028b4705540af80f68b4319042d045938bda168a276c323030215841ec84590462018c0fd86430c921a5c33585bb0baa1a542c98669196e067c03a807708de11c42118027008e006421f84150336174c2e786410cf215ec32a85c7001e102c0cb80bd0962054c29b80fb09da084265bc4590462018c0ce4cb38ab208e25b3c3d90ac20c8c1f745df84920f9c1f2827081f31a142ef40f581ea055c07c4b65812a0cfa0ecc22f03b11996115866496c7044408682b696c31a5c2ea412d87b20fbc0968b5f8c8a2d7634585b096b7031c07b4b5988e215f62be861a96ab053403a4b5196a232dc16d8bae96a30b6416f8b94967f2eac66c82dd19652cf61ec81830cca0fbc343c5f70c9719343254665830608f232dc3e107ed148625185208283123404a81ae827f04fc0aa81408c531094015825e8b0b1a1c2c244eb8bfa0942273c4eb0a76139a30bc2df18bd184e286849c8af315e433a849c8c1b02040534609898e03441b4459f8cc2167a303c0bb095603a426d85cb8b52193434045c389f20ef21fdc3e107f5149e12382a304a50236046808b02dd100e21a84030b85149629285390a4d0bfe1f382fe8b8b17242c0c6410c1915f634b86628aeb1a1430945718ae2181a220c60708071a1432c41998cd6185a035c6850b9500262bc86288007000c00c801b00122cf201bc42104b90026001800900c6066403580370032100c220835116b911062478b5716a22d6c0e184cf0a1a21cc43f887d0546159c2754403800600645a943ff886a0b8e2ba865a8333007400c8b548013000c00c8b58800f15d4304400380c600dc00180090846000400381950b8615c432c801d0032006c5af8b3f16ca105421a834d06a22d842668b66801300645b1400380c601ac01b801d0032001c00180010012108c0ca85c30b8a15c42ba86590b9a06641ff843f0882110c21984350ab611bc33285810c2a0b8a004c06500d6018c01b8009000e000c0008d0f0332100c0ca85c90afa183412e8d0c9a1f001c00085cd0aea17140ca84251a1b006400e8b9f175a2e64685c249053a094a684c55508e1341e34385c49a0b1a142e145e78b861a142f34d038cf2173a680c423086933fe32480cf8cd6164a064c0cb019e005a061c0cd0192005a060c0c30182005a67ec4f902220ef2497c06300ed08ee115823a8f6f1edc49781f503d21eba497c7b7125e079c3e647b783e607940f887b699f7055c0af813c986f30dc61d82c5189130de16482db186d31ce16e8c7299f305640b0813c97172e2c5c782db19392e2e16e82d917152cae13b8291051a2caa67bc5410a72084267ac98b06321d4a679c1830471) (ReplayFast.packedGroup 6 0x372c4bf83810fa1372e1b983750fb11fa61be83710fd1333625584d8995b2e4c2ea8cad05ba333242fc3cf07a20f0c42f4dc986760d926e3c3cf07a21e1a6cbc55d02fa0e046cb4dc582f6088c2ac81f10471269e2ac84f3079236a23b8c10f04211d763ae89c10ee20c344d3475d8eba0c8c18789a48ebb1db4185875c923b02fc48e4d51830635426e1cdc30eda0c5c3b84dc386320c6c4e0474183ca1d026e0c1871a1d36fe0bf8cb70ac62d842f7823c89ef05cc2aa805b09ed2d560b985950b6e2d526dac05b02e60c646da4dbb80ca05cc1868db59b5e36ce67f80749b4b0cec1b44d759aea04540d54da3804e065a6d0c03901d135d60a08d75035904be04e8171025d36560bb83171b5d146627985189b070f3c1ea88629aeb122c1de4d6f85da187c3244d69811e06aa6afc0d106d524962ab8d6e92430cec2a183bc923b12d40ec46cd863e1b3248cc0c101ed243600980b085ff058417f45b98b7204c2482c10109ea35d409848fb804e108c34f45b187a616c2475c0c70d2d21f6171840a8c130cec30448258336009c2bd85d28e6b026c6c146cd83ce3662291c5490a451b2e0c38d5e89ff08cc27f458f8b4e17cc11e44738ad211ca1dac735076a0c6c49044a786a2149222ec11102790ed6490858f076a1cd44128cfb094e247447d887d0d9a1b2c0ae845c91bf18f43224825924a248447d873502fe163c6d1891d030e36cc68788ea8f5708ec098861d8b6e17da2bec06500e913de2288db6894f15a46b4410b8216043400b445d878620921dac7351b4224846da887d11be1cd42c7818712420ed44868325120a23ec22c8231027e33ec687813d012e23ac0888db3123224941ed84f70ad2196c1b7839f0f5600e431f85910b1a169c2df80eb094e36521dac45900c611741da82df059211bc2be82ec88bb1a6c03a84510b1a369449243b59a1e04f447580fb0222246422e83b50c7a18726a6c61b0cc611ba698c1851a6133f61f88d3501d5237e6dd8925123a248439a858f10fa23ec19483e70d9b04fc67d86cb0786246467e83490a491b2e22c82310ac206041ec86cd0d96199433c8d4d0c8613b45b088eb196e193410085bf094e074446f4dbd8a76150c2914dbb923a368e49085610e6a0f3c22886650c9219a46d14db38ac6114427a82191b520f24412445d855a117417644ff89fe083c244c4890aa124be2fb864b07e1140e2818210904b24bc09e458f9b6620942c783d50796249448c8db98ad213e42914db58ac623ea2c7cdb31b7224942b48735104a016c0b9887d00c601d42c78b5d11f636d447584fb0a450fde2b483f69b73248439a882500b605cc2aa845110fa36de03184590d3536d60808217026135ae1128d6a9b671cd4412891d12420f4402d81730cca1924067807500c621f26bfc21f1afd36c603180749b5f0f4c2ab83ee9b5b13ec2b485229b0b08946c24dab8ab236a611d85191b4f19842f84da58c360bb415582ad123213e46b34b5b872e2d6a6d1c46f08b221f26d0c17f11f5367e01c80769b3b02bc07a4d9b830635326a0cd4108dd36660c0803906fe365e1f88d3501d12e8e2b08ba30cc936560f1879a9b27169c2c84d91829a35e26c7ccff07e10ed627b82ad076936360c4865a9b1708e469f80e89b13030c0f14d878d3201d26adc4590ab211446ad4d8582ea0f4c6be4d8381fa04ba6c0c4b5017e0d826bfc10107a605dc3228b5d00b604c26bec3231a99237e0f188de9a93115c6a44d7b80c635e611d8d5500e9356e6ad8d779a8611ba6bac5190b7316e43494d73820e0ed26b8c0c503c535be5d183ee96ab2d540984d6d817603a26b5c559047535a60c383f89acf04441df4d6588ae0bb26b1c103079a358627983b49abf0e6c1fa4d5d830a02bc09c4529823614141df447387360fca236c4730a5211b26adc1751ab3158c11d4d578a3214b42374d558b2a17da6a9c3e5067633f26a8c5650475353e2b7859b014935362b2823b1a971a1c1f74d4980ca0bb26a3c0cf00ed3516334847096bf04c45af83ee9a8717e43374d419a760fc269fc5a90bed0a6e12b829a9a7b0fbc69dc64b0cd9348e34c80769a2f06241cf865a9a271a642384cf389e60eca659c16701ed2e8e28c8b518cc2191259fc665167b33fc03b492f8222246234fc57b0b751a760a986508d3701d423786998b2e19ba2e7c41f0b9d1a5e130836a8d2b019403b468b8aae0f4c1f64689812a12340d846858cc2146a276c23309d913ae20f84ea8cfb0a1468b412d82ee04b2303c37b0c0d19e61158b3c8ceb2d4459f43f787c20fda2eac2cb0ba919ae00e8ba28c9b08c46894641845632ca01bc241006d14862b38520847b08ac11e419d846206720cdc18f03350abe12182ae8c7f05fc49743ef87b20fba12cc24104b1097e120825e83b708bc0ed4197831a065a0cac18d0329067e118819e8bf708ac6794239845608e211bc22b046d0ce6122833884b7090412d425d8482097219ac24506690cde1228336876b0f6c1da42ed87be0bb22ccc5fb0b3117e62fd85f88bbb17ec2ee45ab8bf616aa2cbc5fb0b2d054e32681528b6f19342db46198c9a1862310c64d0c4117b6326863e8b2b19342ca45a98c9a16a2007c5ed001d162e2f6858a8af719042bd46698cd619a230fc66b0c3d176633585d88c5f19f431740898d16)) (q (ReplayFast.packedGroup 6 0x13ae11f84ea95730dec6f745a188361682555c37f19f92a9e1868d6e954b05dc6e944f7863613da551c17f1af52a4618f8d988b6308742d847a583021e92542c17f1b6129ee0c08d7c819b03340f14343898e0d0a539c1751ad511760c3845c94d705dc6d74a6783122d6a335c23f0cd517ee2b285fa94bf0e746aa4a59898e357a526c4ad03b1292619d8a34947f15842288b511b2928d608883bc945b061c1fa49df805e09b2016c02d02dd2766188831506261daa0d8c489036126c60bd80e48687373c068834306d525fe0ba817f02f61b9a32ec3730cb91f9610a821710411e9603183231b66199233cc5650cf10bbe032830f08ae0bba3aec56709c1197e1e186648cbb1574666454d8c9e17e4221454781ba1f9229fc3e107ca0f8c42c83c310b511fe24384a4887716142ce4431886236a43d3443186e60e043d242bb81ca34fc11c4049857625fc02442bb8576012220cc44908610aee542854d06a214fc1a684e1142e151c0b581650a9a0aec10881e31ad10aee0b583e102ba15341f381e10cbe03dc3ae879b0652299a024ca171476012420c841713b22a2a024ca17009228ec2088abf14b20aec4d883e307ce0ad421d865d151600846f9818f08fd19761f18a17057626c429f83e10a9a0d441a68ae515a62b1c2708477099a19724ecc35115c926c62118a4c93330054058447f848a01ac2de8cb908fe11dc0fd8a5f1c222b9215dc27305762a741408277158e0d34545497f85be28d2198c423004e0652121c2911be1012651680491c26090c16483308cbf197c26784cd14d5197e56584d314e50cc650b8aab12fe0cc4266865e92ff14fc2a6834d09c10cc650b83310cbf0d345524331868e2a8c198865f12fe0a644ec497f87c20f941f18987131a25fc6e583c7015e213a32fc3e107ca0f8c14e89b115210cc616a8aa0848729ec024ce13154e012470c8e15142e2b5c20b853f0a9a0d1c1a68ab909c22b0426682430532277a121ce1704860f841f189991492277c0c68027086a196432f856f0b120cc451f803e93330f941f183e7135a0ab44cc4e198032277a70bc4231491384e7098a2d946a0b245164a8585be0b745424e1386a2384c5538e15858a2a12709c35114f70b2416d8a7a9c23121c707c08f03613836015842504b9127623b849d0c192b3e57d84da87db02ec0be83750aae34dc1f6441187ca0f8c1f382b7056a0054208833e942f2b3c50b4add890e06c2567cadd05be2b3a3e3c3c50f8d382e6d3851485770f941f183e704d609b4206801105751276694849c9c130f841f383289c0f38141f7469f810211dc34f4d459a8a08f2702cd3b08e1380e2b182369a8b35142fa4e019b4e145a6d4c37b12212d9604780b0849b09345b24d918ad234e23d5c3d50636016c0b98555044a36443d54a558a0a046c1084a538ab213cc6d4476d95f613623b1c76d0ec5294652083348cef13341c24613892a114421845a1838e184c09186770b421832525c4231b4528662108285086927e668385728573004415c4117822e082a4f4c38310c523b60ba87aa8d9f0734537459b81ba00fa246c5f90d0511d62af84d90d0617e411e41938abe08f203dc56f0b35008e5228a1f1bfe291450c8235046606b40d589f513d211d403d89f9091a15242a0851f0326294c52a802314a1064e0e2843f032614344fb419393a2063411a887f11fa2384367819303da16f433884968047008c11981c70a1a184c47688fd0cee085c5254a45846608d45224dff846608d46b449f99bfe107c4fc4dff846608d45228a1e8c2711dc309469b86c20954180443388a21a6a01ec03d1a2a10ca6fec4d3086937ee21084329bf307f45294df7808e294a6fac5810b7537ce2fe82508af315e43054df1803a18142ff858b05c600fc0f78cc48c3f187c3184def817633342e580e4949f1044252487d90fa10d2525c5a1014d290e12f840506712906004860a8cbb105c21a865d0cae12541e783c9137528fe1ba89ba93630d6c4d883c3135928962b283c30cf11db61bd83810ec11d8e3b186fb06ea1db24f7c417099a19f224dc0e1007d09662108258891b08cc11a81b3812a12340d940a5814a34a424d49d193de28945218a3f02d208cc0ad816313a203bc52080db0f3e1e7410b81370eed28fe1198235038e06ec5278a3f148b121c0d64a3d842e23b24f7ca4b046a08cc6b48a3f13de28f4527854904661504521851f037a14340fe88ec93df292c1a88a4505ba27ba6f6c43f1971205e40c88170432209a6f5c285084237a6014825e810f11fc04383389bcf23643d081eb11dd379622c846e99e30dec6784de3844619026f0cde111de08644724de1843a088c4a14ddf8bc617ba6bcc56302fe35e2244c48b0911377602d8173026135be0c080651ade0fc26edc11b0a0a0ef267ec17d00720c7c67e4d558ad634e207fcd550479015602a80ff0261376627a82089baf155c1e283ee9bab15940ed44b583020c342be41db83020c7c1f840bf896a02fc0ed4dd387a604c2678c0bb09560d7a482c3d512092d465a8851a920b087c48249b787020dd44db4c6b83de02e45d0c4ad03b525ee4bd8c6b09a233c24bdc4cd09a631ba3f4c7e90fe61f541bb87e48fd32e844bd89b08fa31fa43e84dd186fe0df43c247e986fe1fa26e7c0d106d937360be80e88fa3) (q (ReplayFast.packedGroup 6 0x53c2f985a71b413a0e22c864c9d03115c187846e9cf705fc73d4e7f89560dec26d44e189760e3c2704e7d89761a5e130869702ce0c0273dc0ff00ed06960d281d899d702ec1bd8cea9b4305e46d04d3f9a7e39421b5c56106d539e62b3851c9cef14c4238436b83020c8c1f8404383ee110a020c4bb06d500060218001008139d62b583a71ce70c941f94e699bc239a2738c56b0756196a737c17f15e939b622c8e529cd705fc11d4e6992b608544a74e538ab6394a733c0ff00e9399606280ee9cc710bc26d4e61861e35e2700c2230ab238046e24445888a0ad272ac4a30a4935de2ad831d1ca924be2af818308860df449740a983120eac2b583fa8147158c6bb8236800b02a400280a285db05341764e5f8ac2155c4ba45a1803e1682715c55d1c55335e0bc8cd69c43156c710458583de16126bec4bf1af90cf625f833c8d03131c3404c8582fa321272ec26114b1396e0af83bc92c7258c4b74d3d8ac234f423744619cb63942213c42705ea118270bce1b1c2d2bd672d8d5895df2bbc13b8af499970a4413c8cca9cb7350c7274e59842e3962703c5611c0d30e661c8b070522314a63acc7516362c441448b1498eb396c14b829118e9396e63d828b19150c4618883170626255272cc10111d9395e0bd81f71ca13956651842f1c09394e21784709ca3158c11e496392c60dec3e44e4f8ac611ba1f5c3eb1a7734ec2364b9f84f22e7a6a0c5611a8125b61c0838312a90c464ab831112d939360c1856507e21a1c6a8446b8ac611aa725c0dd1789333e6a18d588efb212c1c0877c995f10bc2354095812a0d62560c1890752333a342c2230d0a36ba106c211158208323b6c55d0ed932b61e783ee96a315741b98b510cb929360af8167009e0302104ca4d029608225c9c1111ab92d7e0c08b5e8bab2e4c65685d505be0b6c6574b5f80b60f445af468587aa1a12724c48d1a6d039e1c180e69c8f1d341138726805700ac0cb40e78072039a4a4c2231291095e01c8321085e12ac05d825685770dec15d4e3f9c7e1c1410f87429c8b055c32d4e43871a1a5a720c21b043a211a381c221042a1c0a715c55f1c5504d604e81349c7f0864112870293470c244d14cd782f605c43824cd399ae133c6694e3d91fa07a44984e3b878a20fa71cc8a910e208744454e3783060fc271ac10f041d252610e89489c6719842894d4b8aca352a475c39911d52f9e5f387c09c5f38bc718ce310e9607d43774e3183e207cc37d4e2f876a1c9c0fb86ea966307cc0f6886c910f079444347418e822cc43a547418e8207cc0f687228e831d041da45a98b520fea594c4ad03da2ca2386c70d04460894380470d8e1a088439b4e2d830e0fea627c45111511d8e069876286ab1a24708835497cf07d44774b3396662f9c6274e2b8aa625c2714c21b1295389e10d894297bf157c11c4b37843220ba3f3cb3717be1f9c3f84bdf87020dec4d747e786e61f9a162c2c517bd38966828a4a924b11444924e23906a23e44a4821b108538862ae855f12d9387e1e389689653157c5944e1d92ae26440fb87d69c37386c14682991621386e63d828f1635386611389769c2f325463b8291162d2f9e06d8be696572cac47c4c0b8376302a70ac77b044e1f3a3f4c847078e25aa3e8c7d10fd120e610a8221044620e215dc0bb0575384e0fb81f30f4124d60f989349be3157c2b18990826b08846d7861d026937be49182251045377e110822310d520de1108215106d374e3fe822510fd20d641a8823042e23a241ac221042a20d26e7c2210446204a6e5c221044621a24dacdcb136a0dc44c84dcb86fa0dcc4be4ce7899e339a319c6330bed34e61cd8d38837f02e425681be9b6318842fb4daf82ea088411c4da983020c341f84d9983e20ed22e1c15f0b8534d61968cf0867b0e4419e4c859a6a038a56bcc8515ae31f215dc17b013a088415d4d958a7a152c6c5c3a109d10cf619e86029afb0e3419e83649af705dc3824d4b830608846a54acf81762b3a6b7c0bb01c5019e2ae83f08027005400980669adb03440f04d259a4a0fba072c09d01c935ae0aa83bc8b0b02e452645738b0a15ca6a5c3d11a9617ea675c4ab06c1328e2b083f087d715841f54b2199462c82664c37f07022562342c6850be12cee288850d18d1142628485be9673020419c45cb81d2172c26c468181a2078a31ec39509d1076e1bf81da8b732ce465f8279199116a60ab836a89bb05d41128640828b18f42f84143820616e428c40eb870603aa099c133028604d2075c4dd0d0216a4073c0eb028a039a2d8c5570b612cde4e087f706ea26d2598c73903d21c9a595c7cb03ea25ca567c17b1b151dae2ae8ace8eb7157c0bd8cea860b1d6c182876a965308e424684da8edb124c3b683f096432cdc5958b208aef2cc459d82771651042608485769abf05f46af46cd81721b326afc381095a02e42ae83f10c8e06fe2d385e50cf6293407281bf09b134de2a9849309b133f62ae817d07020fc22e9c5890ba52e1616582ec8c230dec6b6429b83062e1212bc25705360d84316861099d731ac6ef8238999f0c941fd4cc39a6e0fc2654c08f035d2efe04680b0971f0a141488ca8970b159449785fa96b7133c6754acf86fa2b3c1f84b5195f60fc2572cb8505862e0a56bc2c5171d2b2e6618ccf058a2efa560c093035d) (ReplayFast.packedGroup 6 0x1024202825f0c1e164c2c5800f0142014401d44d981ba020400f802906b60ce426c862a8a570b5c16f8c168a370b7c57f44fd93de307226fc527183513662c9858b0142016c01d44c3853a3052242c3ad01e912060c480c501ed117e25e8d70886712ac1bb8e6287af089c249851a878307ac23043b98202087c0984143879a050a1d9c177078e3a2c46f83b2876f205c41c8e4110590d8e2aa8432828f0c3c57a40a588ee0204052407986c609c2039c073028e01e21cbc55b0be617d433d86691cee136a117c22f017216621a1c55902060f3447642ff80ca398217dc31916bd0be61918d3b0cc905b610e816c85a312f427442cd86fe0fc2143c45904ff15841b583231c0909ee0bd858e84d30b541698b9a84cf099c16882dd19b9099e65f82d7196909261678248849f12f40f0419593f206520d9c1b314b6274453181cd046608d41278a75036a23520d9c1b314c5093e6fc8a748367274411982350366008c5228dff14fe37dc5468a29048a020400f81c513a6063401380db1a9d0926127867505a20b345dc419782f605fc37b4191870217dc3258dd50be619ec31785a703ee060c0b0855d19d602ec73f865d1b9a105c0148da881f3108c0e684350cb2341407c819700160642104c20915a60b5c50842099c122aba0e4c35b1bd5068e18b8e8a82db07a40d184f5092605b42f081c882db178c2f4820882c30dac3438e508293044409dc18702750456250841280031a4c08a80010606117c0a4815187ea05541a2815082930f7c0b083db060604544ae8001091e14bc0a4852b1d0e28b41f987dd10aa15ac2b4899f133a09a44d04151877a14e41f941198676396c6d2411582c20f7c1ed83d913361b941ee899702a2092413284fd04ce0cec1de8119022905461ef83d902c205b44bc827b07b205841ef83dd132e0e441b783d902c20f7c0b6897907ba265c000848f0a6605240a8852b0fbe0a1c4d2834b068609fc2618938850f0f640b083df07ba0e3c4cb416d87b205841ef86e507ba265c1ed899b01920f741ec83df071a265a0b0c69302c20a1c18182b302da09261ec89d904910ac643083210e0d0a1e3b0816d8002172c0b6426983ee08941348e0b17bd05b60b681610a72000418183f502aa0ac41de416d82c214ec00083db060605b417c839707720edc17d82ff050d0ede1dc83031d0e0eda1dcc38b073e0eda17dc2fb05661f4c0fb8952872f0f641ed816102da0be41dc83dd135214ec00083970fda180c1a480f4872f0f641ed839687730f641ed816d05f20f744d483910fda0e5e0fb896685f305841ed83dd07b20c0c17c89a9072e260c1c682b2872f0be40b683db07b20e5c4b3826913710e5e0b683970cfe19a417c853507b614ac1ec8caf13710e5e000848f0a6614ac26c829309ad0be617c874e85ff0e2c1a2854485f30e2c17c42698002123c29981490a56119c13442f982c20f6c18182b3077105b60b0830305f20bfc0b642f982c20be429e800107b60f6418189bb09be39f455e42ff85f20f6c2b5896905f636643f742fb872e3a1a0b6c16102da0be61ed83dd07b226a42b589ac82db05b40b0853d00020f6c1ec83031376137c73e898314da0a4c534416d82c20f6c181856b137e0e2c159898706421da20b0c7670d2e0f6c1ec816102da1a5c0b083db07b21d9417c831513050be6181876700020e343af82b1868a117a0b6c261157905863b3830302c20cec17f41618ece0ac40b082fb124205b2158c2b10ece000418183c105f2120c24042f987ae00043b382f906060f0415884818496104a17cc485077a057c0b182f909011d9e34b876187ba0f643b0469786060fcc349c0010b970d2c22f43b787b60f744b081f70fc50db608d8505041d0bf634985f9047504d60f8813484ff0a2c13f8a7884d308f424684d684931d4418d898a82db05b40b383d70606154417e824904d213f217ec36d076e0bf2261c1ef0b95117e22f8e9d1505117e1668e9e8783117c1348300856714f429d8696822b045400b40c9867635f46e483670a86130c0af80c908260acc1e0427b8ece09ec14a89d68ecf2a5413f89dc850f0a1c540828b13b90a1e14a828713a91d7e1b3836502ce152c180474f87ba0f6c4d5831b0ebd15161b4815707e90ee62a283b91309151618a83130ecd0ee618d874e85ff0ee41dd854505fd13f627e8501082500060008a1500020b5456647618ec20c6c4d74abd9372260c190876485f3152c17c836c8003000416982d7141d28e62b583f28cef096474a86768c773a6419a40019d463a840008ac50c76189c003825915360a7e14f82528c773a3419a8341157900064f28e8d1d420f741ec84cd070a3a8c31b8625066a2af431d83471472162c06e800100da286a751ca89059a2b42750c2730512094c544467787ba0f6433b4e9f85a62a22275c2590ae213aa19ac47707b60f7419a4e9d859e2b4219bc009066d3a6e1ee83d901ba0e1c19b8e998c4a18da74bca41066d3a5631c860a9d2703741c3425987be0f7412c4e918c720e1a19bc3db07ba020419b4e8f8052096a746ca2105aa2b52121c423004e17f41218d051b452d9e2b58b669d1715841f74e89846a12f42a84e8783120fd2240c483090215426d4c5f30bee18bc3258ceb1b5237ec2208036897314c426d44b7897212dc2094e85847a)))) (q (q (ReplayFast.packedGroup 6 0x236005808c82df002c2a8411f801605ba053c07f023e029a005c00b04110cbe19784af06bd0e261c0896486b724041b988fe86af040c29940878506021a15ec281010d0ade37b86f306e61bea15ac6ed03ca1bba121c2430cd501ae0358dec82cb059474a8388810f0d6c0b28a41010d05ae0f3892a81430a6401f843b014105961ad862882bb0df41b9898082732c4442840f1804a15ca008c0bb0ebd002e00883e307ce002c15a401187c20f9c1948010809300a43b0401180220b4c1638aa080232aa415e8ab2801710341f183e708220adc4fe801104a6177c13980f100920b4c16f8a0114462814504841b0546285c0058a0c809327f450e82d515660a8c024809706ad03c64fe815d02ca0d441a5813901e22b1c51d8abf143a2a741ad81250a7d03c60b2815d027205ac1f083e505be280450689ed14120d6c07889cd166e151a4fecb3f15160b7c4fe4b3f85b20b6c50e4b3787a214fa591c3cf0cf1068e1e181a296232cdc41d4a4383e6124c342c4510d0904d62ac83d500b604d23b0c35b01ba02041c386370ae2189452143658ec237aa052c1c501b60292065c36501960d9a582c31915ff0f3c6cd4ad38bea2b3e3348acd8aaa11440dc4acb80b62a8a55ec32114e92ad61928478956330240068b68825f040c09744e189c214e45244aaf86f62b3a556c56108e112fe03184be951b11442304a2f879a28ba1dcc17307aa0ee253fc2df1bc919fe1e8867e94fb11640c0843894eb11447374a6d86f612ac0fa8d36805b00bc0164a6380b62d5228ac555092607cc28a8da71c05296e1e781a2934b07cc4d24a518c9e17e40214a4d829e03a251fc3171a9528f60f68bde8b870cec2e18da4945f040c679814509b912fe1918181167d0d961b28a59097e06ba514cdf504b928662aa84510a31164e1c5865b02ae369221cc3cf0b2510de0bc80391a46394a1fec43907fa10da2cdc01b0b35091e0f98e491bc5045612381148193091c064410b848e042a25bc247096d24661238d888a27091c52644d5848e2462061c2470185030612380c0802f091c00b4413848e104a176c3c905d911a6234853109a90bb622b84510aaa13cc17686910a2510c621883b4930705fc11e4693844a260a28ec4590d250b360be82cc84930c0c12444338ab610ca0d2c4f90a3905860c18160817b02f40d242bb8abe0aea4cec56b133928462b28e3680f310a403c4a03875212020cbc183032d27e62b28e5e8003000451749ef800229f24efc0011559274e0008a02937f000455849bb80022ad2342c5590d0926e60bb8d24837f07a40df42bb83ee0aea09ac17b026926b61e78a3e93570854720475b83d61d6a4d4c1f51abd12d65b0864c825f0f3409742058946139a0ebc56108ae344c25a41d5840a07540eb869c934b05fc47649a187a6366a235c46b1a86380a4cfc17f1ca1095e1c18256933b0e741f9499b9a720c9a4cbc4f507920ab46b9498788a2051e0bf814686c70c6c1b1492f863e24ba4c1c3cd0a2d25e618b896787a2366a3f1c7e31ba91d761d084a30a861d724b0c98f10960f344c1495d87a619e24a6c21f11f924e65c38c89024a2f4a490c17702ea05cc3a448ed8ac6351246fc8df16220a1463d48df84f209dc58d483982f634fc4d84251883e0942416c285186915362b2854c902f2c1413b8b0a8fdf09e41488c428fdb09cc19547e399fe18fa3efc56b074e13a23eec15f0fa712f40f144ef89e213bc20547b5885e0a1a3b4cc3716f51d9e5658ba519620b2c5ce45738ae600fa3b2c17b1ca11d862208a188a9b153471b475f82fa330a307c30b0c1d15e620b8579006d17ee11181f30bf51d3e0c08b3c85db18842f68307055a0bb46b046e583ee137234bce330c89051e22b8146868708941a146938ac611c233fc05b0f49145e27985590a2d19c625e81de8b1f043c10545458b1e1512272c5430a721392015c425005519760318657830201d2315c1811b660fba313c181064634f2125c30308f1091e123824b0ba9184e067864907dd183e22b8d408c0735fc53543b980b60ee22f1c37d1aed0e66063839906cd17860c48e708b9715a468b45b199762c8c1428ca48b270c5c2288d3c8b1f08941db4545876e20e451e4535863e0df40f9829a8a6705dc1e38d248a5f0e4430144d98ad638b2167c2cf09b207ac0f388f88937032c24d452b92360c64399451b96b633a227ec3230b61137e3e7821d0f7513663d481e50f95130e113894c859f23743da81f1125909c621484bb04e1099e1338bbb04ce2eb413382cf1731126e25d83688767040c1d9449582ee0f1c1f740678302019a23cc39f1d0d06e618d8de481f311e40dc80f88833131c6b64409884637f219cc0270935097e5288dea801b0b7400682df1825091617889de80773a44305400d84a60b5c16f8c1700760b7c5e182a304e60ce416f8351183e307460d841b00160d1c60c400b86b6108412084cd08ee0914006800b04be182c2b880070cae1964205841909290ce616f8253098614aa122c4770842106c1ad84cd0672189c31282e30ce2184a01dc01f05ae0b7c28d803b068a0d0460b8c1f1836037468584fd182900ee295803b05be306201dc2df09be146c16f803b04a5003e06e8081048a007c0148283001d00ee06e8081048a007c139829d182a00a4007c35b09b2) (ReplayFast.packedGroup 6 0xa4e49c883f108d043614982951635013e086804e92d7206443887270cfe23e22dcc5b9154125361e8873092870cb4517493987960f544b548e799ee005a41fc3c9107d1d464ec8750825304a449c43fb846606aa0acc15907f523961e589bc8253049c0948b48806300c400b47bf8a5a34f23a8ccf506360c5c3a8446f8ab611ba3acc8e511de085c40d430594020c1217bc2a905ee0a9209cc13911ce250c0fd821f027115164ab8993044a2132271c25505dd137e6ef8aee8987137c10a82230f7d0ede27183b70a8a130a271c545129a0eda182c4e30eb20c1c182465188b2194259dce2b0aae15844e3482f842a20ba554c24d0d11283671285fc8a8f098c17b82f10a8d122e245877093470e5c3b249518eae0c6c4c946338c6633aa473caa912b519d64738675044608544a8479d8f3a1eb410c879e91cf239c47b498d88b211822e2c05b00e50d8e22b836280571714015452b934614aa49ec0af1a311e8e1da87a303ee23c249ac871114e07d43c74929815e069a2bbc577199632ac1428cc091b338f44bb4817931a07cc4aa47ef89a2134c5de463d869e14922efc0c1076a23dc0f688da8183177c0f281f3127900c60608030898b13146b845b995ca0c7c3864413926a0ed446c81ed11dd082610484128b63023c0d842b9897618f2052c4cf082e029215ac2b50e4509b62dc8a0d05be0b742d8426b84d609b420682b885170a2c3f788168f8305fc594410b99f604f467c810a8f6739343d947b19bce1ec43e081e712512c0e01c8181167a0b324f6cb3b18de143c633482d905a384c4f683b48e1b1c3472387049543251c550482d97ce2562145cc3d105a2c0a0b3c16705152d3e5a787f396b61fcc3e44b5b83ea07c44b74b47968e2d6c16d82dd18cd2d6e5bf82d916f52d565c58b8318fa0b7c63c41bd837a071c5e04b4f876a23dc0fb87a68fe707cc3f9449d838e12725a5c7f506fa1fea3f5c7eb0fea0dcc3fd4b47987e30ec16f8b6e893b143424e4b4598aa314416f8b74967f2c1c06e8bc684e30c941384b1f85322c7a4d9c1591965104e28184128c0313140ef44ff8c02133427f449f938a0dec4d94499893e100424c4b3785560b923b1c76317012c4e22c8d409447024c108449b835e050424d436d9bb605041b6496d944625b24d1c31b062e1cc24a9ce51047a38844e048e791ce086448f4947928e256c113883a928f088c11088508ed3256c4aa83c512a519d64a3821d12e109a66f08e69120d092633a824904d1138e18d89a284d309a465e82d7172d111e3e283730f99047e2a584468123024408f42d18ad60b42162c54f0a82138a160cc370ed22c4c1608b7285870b0c16282cb05ba2f72597c91b0f520dd44894b2783ee366204ac08f01292c5e15b831b0fcd29be4fa82dd14dd2c4e61b8b6e96232d3c0068bf696170f444284aaf8a5a36aa091cc891756048c5f44943844a250a09bc15b026d0c2e2af830a80230dd4008430b83ee2aba0ebc30b03ad0f060bd83c095db0c8473640a7803e029a50cc3c914311a2e0bb868a80f30c3c6a4402f805e01e20cac18d03290f0622c83c087af154c1eb424d94aa09323f1c31f0fc52ace0f38ab295cb2b945768223044a20820f0c0c303c115be2b78df295df38644224aed91ee089c4204ae590ca25c4110891e93db07c43ec493593da079449a416b82d61ece57287a703ca1eca572c1eb03e2236a3d8cde703ca07c43d8411f8126047a419c2cb18911f9641987e511ee086c4a347e58fca0884473483390821f94419461d8c3a04ca563c8cd1106232c43c816d11252afe2a9849309ad249e10d8926935738a41da494d929a238a261c9ab09852ace498821d124d2aa610b894e9447332451187c09543206c4778225120d1a5e2ab869707dd2a760ba823c95172c5c64a8297190d25865c082df18d112be4b084af10a20f1c4c4428b82be013c061428998720a2414b828b18790a2658182891615029600d80a494a32b941658c72948330c45b682dd184528ee1e88678821700c4085496d8f9225b44b74a2386fa1f3250ec39f01e9136e2ad84da942f211440c81e91051111e2a1844694230f4c71d4447888e1312137cbb3099e2ed2005c00b04dd28365068aef05222e7a506cb9117320a1457640cb8282032a0b5c8f702d61f222efc5df12dd282625681e90ed91c8e39386eb03d61c8a502c95500721f220bec17d0ddd0d9626783648a3725ec28d42c796fe2dcc1638b7a8ec72de42668b7c858b0b145f242c3968a2d2c1618b46898b13142608412856f1d8c15b4a01862e0c6418249fd990a0b324f6c92903d2256247fc8ff0ec303843b049cd939a27b465084d1192927b626784d3193116e62dc8b8f164e09dc59748df873e03ca314c8df0c5231c24e6cc33185e133461540f9899e105c07c492b83860ed247fcaf701be2c5a3b0c0db17a91bb65808e4b185518a66418291162500f601384230079177e0f4892a8aa307b41da4547809e005a288c5110a1e338229fcbc9068e3162299ce95070913fe31c838486b70d6c1da435f86be06ba1adc35b06fa0ddc48844af87a60f1442441138226005a244c31d142110ee1bf8411863e15321f3ca5119f90f9620b8d00805b107c697400b801600b21f1c00b177d06c600581b087c3002c744435f80161222104c00b09fd)) (q (ReplayFast.packedGroup 6 0x147c6c980e28a9f0e7c6ce4549933e36c4177454182fe399a13acb210a820a3413a45418a820a0c1408b248a832c7c653453d8aaa2412048c09d02d1008e01180908017008c00543e380460f8a0d8c02303610236011808c82df008c0b745238646393228fc1791b3d13560bf845700ca14f44cf440395f22cca162c5e3085e0c743b5427b83ee2f7a13cc99b065109ae1d18d9c846b062426a41e1871e12ec6d241a983520782119c2f104d507f66e98870839b062446f41b5804614ec2a1854b042216c20b4caf717b62f6420a8169179e094c5e281b517a60a8c14e8bd50ec22f44269867d00322d0a0dacbdb05a62f5a0b4cbdb05b22f5a0b1c16302d2235c11288e082d3089c110893082c720a440a82231055056e118865081df108c2014087876e021a011c02302d208cc2a0815b02c608d42a780ef027a148c1db8a610f3613a41a582c4836709ec4d84137853209e207cc77d1ba227a43c040a7814e335c4bf40238366008c52289d1046608d407c89f713e627c44fa81b503fa073446a40f9846608d453782dd14ee295c52e80f9036a07f446a40f993a21b3c52e4023826e008c0d989d1142627cc50f89c9052203e44fa413783660b742a085490a3e27441198ad915c2278c53b8291076e04dc6ff8a5d01f229ba065c563153902860658aa881030204013801b01ba028213cc0270ade133413c456f8532166a13ccd1507c908fe11f802904f215ba0cac42303292d7e64d8cef0a1a33b2127c1750325022e0588b650116093a0cfc459033d254e210828108690a3e00e828e80930a0c02445938716164a1fdc3fb02fb0fa40be420383062d7a0eac20303a9110e2218952805700ac7064b9d829a0bea39dc1e50e7513561cf84d497330ec46cb4b4d9a2a166a053c17102e605d4377407f874e28e203dc07f00f6029a57ec7d50de20c8c3eb44678302363c59d440992aa0c8c4ab429f853e2f845fa82d917e10a7e57e829f17e90ce614c84091a2a0ce214fcbf3169a2f345ce8be3053e2fbc5cc80f509ce0a6426980e108ce1f6414e8bec973b105400c82d717da2e6c2938bee9737134c070867c97332fbc5f98bcd01ea139c26980e10fed01061ca804096172c2c1ea83cf10952c2e585898e8f3b130c3ce400d836a070c00645778aee070c31440879856301c5808bf91852021c61249ed93da30cc616850b1861100e2018a4a972f0ed447081ed11f92e4605781851a552dae0878b7d041516866138c8b099e323a1a9cc5516ea309c62b8bc70b4231320b3c32508e5049e1298352823f059c08f81e2800b049c002428f851e0ce2006cb6b001a308201ec06d00792e3e2e885eb04512da65b48b17168d2e2e3a8832b18a506f60de8c0b17992e1615282f105512c5e58b8e550f352c5e6de8b80926b2c5c49a81f303e21e5a5c0ccfb03c52dbe67d87d296d3129c09f4b3b80ea195c1fd413782c604da26bc55f09ad01be0bf806e965b04fc31e8d908b53115c2d441918282376c6ba41598322056257dc37f09112bbe1908ad688eb0e5c4cf42ad855a01e21d8c649029e351a180c0bb06f236820d6c17b06f612ac0fb84748213018c22c81ac81d307dc2ad84ab06f611640318179046202ec1ee8e571b7e17cc2fb85ef0b4e18bc0a985bf01d233c402583b1010a081c019803502110ace2aa84511d0105661c9832504c20acc0ac8300951b115c1838a8c934707dc4d14ad782f200e41c1855f03ee3a1473d45a980ca05e418381f71cae14f623085f70b2a18845c2807483230c94130853d0a960e4c2d440438322010a528c43f033528a6667851c909f062426a45938676164c32d85431ad509d6147827516591df63be884e8ed714c43b54a1188b22bd249fc957109a26141a18992807b119c01e4767920e114448142c38ece28440e382c28eb31d64417c93f044220ba26dcafb09b5121e27d8e788127121c049493f9c4e20ea291c5410a4515460f281f3127d0e462a888dc81e70e4406380f29423294456b49c193822e645dd82d9176d27064e08cbf05b633b24e0c2df05ba32ea4d7c4d319cd03be07b834d01dd1fa647c86791235167642683d513250e5e21783968a13262c4d783771381118e70f8844832f118c284417d832e05f21fdc19707f605e43a443fb832e05f43e4435f94221fa2003c0070b39032e52c80ca812b02541af417d830205f21afc3fb06bd25fe4bf877a91cb079c498407182f201c2432c2231199217e5b788f6822f239442f88650792217207fc17f01fe01ba089c20b022e044a4e2cd8310d60f444e242bd9926303c6488c8119360af46014a2395de0ed225bc4b71b15251641e821b1289003e0078c5893fb2da466948e587a2239228ac3e916750ae62b582b883ab08b40ea4241848228a221bc37f13f906b619084368193088c28a40ad871a032200bc0ad002d04a60d78a230359048e094812296fb023c654848b03552be606f80e115f1024e0d781ad012634425b9c36f0b452c5e58b83b496df060439344999a5212625b4c4d109a6337a5afc1811af52d6e02d8a84967b016c40141df83be077429d8e44963731a462f84cd18c92c5e49a81f70f112bbe40c81f70eed28be47c81f70f51024604881aa9403098458b48e587aa2392086c10d151526f626f83b492731eac3bb484789ee21c241fc52d0145) (q (ReplayFast.packedGroup 6 0x23b42f985ef089e00e42f28b61033e108c0778435123a19640ea806a81d30aec074463b872a28e2126cb1519160a64545400b8b46002a0a0c1410d121a04126463382f618cc0c945998eae263c1c0895b03ee166231cc4570ac22a9a31bc31b1c5d187630e831f06421fc230ec6f9063a1bda30bc8ff0dd9184e4c881f712ad0d5e1ab896889330dbc24784d10931182e1d0841e8bff0f5453145cf8c26171228bc3c90a2d17061d084e68b3f089c2cf453d82e6016c29e45bf862a2b5a2d8c17f0636032429684608293025c0a4414594e605146b145ad8c9a20940ce459f8aae2e746da459b815e121228dc9490a350f7e1ef8c8e8b3305844c944c18982078a28dc8f9043223a226acb9711b207940f9894088cb25ec28d841e88072fe46178b01186200f4613408188060202097c227025d1006191865c860f0c1c26a427b8ac610020d2c4a3034906a600a81a880f705ec13d400987160022022c04500f5065e232819688eb0c8423a4509936a1422086c30302190ffe1ff89508b272abc57a42098b4608222c7c3cf1249161e2ab8cac889b015c226867c8b070c94365457f8eba1482024c04916e113661d384d88acf2c9c3fd81f30f5914f6228853c8abf1cf418e873e8aa31cec3a3454389da1992299cb2b164e1ea40f987f6898334842608e0e87230e4429945378a6e2cc444383b48a6f220443881e9114d14ce49688f903d225ca1c8c5510721143e3838861159a2032286c17502fe1c02285c78503e2211227fc4bd12310ebe3e883af083d0bf62ac82fd0a2d13ae64d82df171902061a8834501ea048c09f87770dce1e0c3bd877508b202043c284a314721e1c53e8780810307cc4d283d9189a2c1c0408bfa87cb0a641f2449989ce24aa245ca0d0cd5100e5998403167d111e101892110811106276836a836314ec2a1854b0ee206c214fc1c303820a7a20fcc610c2e2de201ec019082a0a5c01e440586a20f62143c40d080a1c340fe8ae5050e37ba202ce4d080a20840b98730881b1c9c47c8871050e23da202ce4d10f228a448d41a58ace0692200c55f0ab2271a002c0050a1e12621ffc31506261dca0d7c1ab091606ba0c6c18d11f50f7e64683dd8a1632220e4c7a908a21eb20dec22513410286587825307b20a8c63180dd053a311c0148c6918da09cc2cd85830b0e15c42cf81c918ba30cc00280a103790f661ec8b4087b7103426243d997960b7c5e44393839211044a9438987aa1874539438783ea257a0b8ccd90a1a336a072c17103ea0392054c3251d0d00be05483ab064e1f7c24284e71a4e0d4401782a4870b0e3472e436584aa0a9a19bc55f0a810cd61da882106e6207a16dcc5b188a2c340248bca85b31e143bd81f30eed0a0e039828199fe0daa0adc963088e0dd41c440018002056a0cbc001032d075600081d484ef000434e422f800208ba12fc0010b81096e00085ac82a700040a94259800215fa0a8c0010b31049600085368233000432940ad800216fa01dc37f0a990086134858f154100262c9853b00750006000802105ba09da000c009000209cc129403b8a720462000c00100132a0c14080208003096c00080090042094c14e82a3068a00ec4e789d713b63a5c12c403b815a00ec54a8e9b152500ee1b2803b0c160cdc55b40ad80320f6c1ee8a33145628dc518825f08022e6c513400184b6008400483db07b227bc000813f13be0494056834b1096054442440ad8042277c092800907be0f6c1ee80ad05062154429839302a10a0e01089df024a00241ed83dd02b221641a58150815b04941ef83db07ba0f6442b885d10b60984056425b804200241a8825a85030b7c544425b85b62a2212cc25906ca2782010c009004227ac16c835113f5008601082d913f50086004834b1416274c68589cb007627fa004c021066a096c1c38009140e0d045058d0b13fe0a0450a4009866a094c0108a15066a096c1c3829d0546282c00489ca80770f741ec80dd050600ec1b24009865a0a64004436587be0f747474335866a00844fd433580420b6650d82d9141d096e4e98021804226fc16f89de8043096c16e83350042094a19ac25b05b70b7c541425b84b62b1413b85271511096e12d89e485030f741ec82810809096e16d8a9b070e0f7c1ee83d9050600a412d860b0c720e142668ada85b709dc6858a8884ef0b6c568402184ee0cd4544802115b50cd61398387053a0a8c54d8adb0cee2b1213bc273070e0f741ec83ff053a0a8c1b2800904ee13341c286370ae2096416f8a9684ef0f7c1ee8a9913c200a412d860b0c720d1c13b400987be0f74004860b066a107c54c433587ba0f642668259070a18ec549400987ba0f640048639066a0e142668aba86cb106c1ee8a95158627741b28a6887ff0ffc16e8a8687ff00844ea838708360f741ff8a7906ca29921ffc3870032106c1508a8114ca0ce4523427795860f741ec8e93146d00861ff838700420b7413b8a9a87ff0a841ff82dd15b50ffe1c3802107fe0b74562441f84b600a44f04405899a14cc12c43ff87ba0f6427f4251883e09442e785ff080a0ffa13bc27709d513fe14684ff04a10e1e57189bb070e342c2d84387953e0e1c56f828513cd0e1e4f38a2107be0f74014825b0c1618e44dd83d905ba2a3c2938ac9070e038453845b1951e0b6456a456f8072) (ReplayFast.packedGroup 6 0x31d20e9c73104461dba0e8c23103a2074c22d42b185620c74182428186460a0432b42e39242080c1718446867314cc1908e2e865f10bc1f5431586461d3c1b5430b874a0ed2137c7630fde09ba184cb1b135e33bc2688ce2825b04b40a6862a860b0c7c38442b58e460ad40f881e70e710bf605b82a4836706cc2a8855f063a07943a441b3864206ca0a8c23100c60542171c17f0e0d0afe18a83130e65093e3d181f1070d090e4a1836883b3313c45241cf845a19420e2c2c705be20ca0e1ca01060906ce03684090646079449941a7963a2bac16f8b18829324a45b44145932a16643ed4121973233f202ec05d029e1a6a037c1a5115501b64ab806d131601bc4c287510786366c090895700da1d444c5806f130a0f0c33c832b0ea60514426805b1755051658b857d034d03fe251848680db05144c9856900da0fcc0a4875280db01b44ab80ff109a26440a289930b96387412785f70b2a0c0c3a9805b150a22ba0a4c06d132203fc4268957028a264c2e58e1d049e17cc33d862f0b4e17bc3eb817500de26140818df104560dbc1c5897d017606b415d86330c220cbc73f8259006601942bc414592ae03fc426817500da26440378985079a089417e8493120503fe4ab854f0fae01bc4c28b2d132613cc03689910792240c2498e0081bf05d41a18145044a0b2c529406d94be17843eb895701be01b44c940df873a0812037c0ff132613e4290895701be03fc4c98b2d109a01bc3eb800912fa264415d890281ff01bc06f800912fa03fc52f89570fae26441bd8553017607dc0a481b281ff01bc3eb806d12ad01be06f85e10a9e01bc4ab40df92ae037c07f81219326088c48140ff8ea6262c18c84f90a4226441f387d7172601ba06fc75313160c6472680ff1326037c6a98e550a1103fe3a98b051315037e4b3884c80db2134036817b0ab2141c2a2823b0bee17fc3a9406d82f615642838545047617dc2db864b109a01b4090898b0d160f4c5528133029a037c06e80ff0ea504860368507127e0c0c0bd85590a8a08ec2f9867b0c5e169c2fc86dd0dbe00244be899d1322184c090406d82f615642838545047617dc2f6884d00da261415f8d6280db1d44181875300da070c4ce89908387141c2a2830b001225f2037c06f109904762018b6c815b02e425880ad08fa0762052c34b0a49027e20a8019067102462758c9e810305c41ef400596ea00145d68af104862d5a002c0811762027c5d48b7509a202445a481c515e203745d58005170d020604f8ba9012202045ca4091972a0d441ee8b95175e2e1c04f8ba91762106c5ba84d103862bc405284970ce60b8c5d6809116ad029623b8347174d027e5ca834d172a2d241a58b9517622eb45788341174e02945ba406f80de262c3a8809f12cd01be037809f8442240a037c06f1be21d4c02d8aa3115d01be4c8875300b605d408e86df0dba073c0c985f70bde17c445785b70b2a2d84330806300de240c11085cb132616741dc83891a1a1cd402a809f0a5a13c42d6427780b60c22133c25304cd073e12581cf03ee1f5c12581cf03ee10920e7c75504961f6418d86128233018c08c82770bba073c32642d980b60b6230ec61d15f9157e2af831f064224ea05fc1eb017d194e14c8e7a816f094c2428253075a135a05ac0b5016e15ea328c10102a518de3df86968c5b0edc0b4460190e21e3c04e880283fb373c0fe45eb8192088c41f446d999e11b22edc45112ed1746112848c8b9b1fd472687ce893f1fac4db849e8b7b0e74168425b8072096a288cc8d191610546138c8b162a2e1c00c8b1518020ce4288457d815e2c5a288c34d190d0f76124851106a205c41ee8c8e8a2332341a881708a17094c12441718a2205c2277c05b1041135e1a884e68453011c1144309861215f2266c6370a650b5e5a7853305b224d433f8e2e85ab2d14169c2d305ae0b5463342d396fe0b4c5bd44b383e61f82246c3d50b250e1e1c387a289071f1c3e7447188ce20643bb81eb1029119e233877b03ca1de2233c1f103ce20a216cca2305b207d4285445b82a6176c0cf42f988a20f3c17c440788fe293c203442586361bc2210c4a5076e120c107441789ae12340c944078c021e6a1f2c06508ae2d646b2430d80ca0c3423343b188b2156c238436180d204aa1aec3a709cd0b361d684e6824318cc30880290241096e0c0831f059a0ec421b418f9a6a28d2090c559045639fc67581ad0956105c6fd84210922196417185710b7a13bc01b845b02310436086824c812313341f2408591361534456406b844e0242026c56300d607ac04285f51cd602ec0bf822b00c6096c0ff804c810b018c2b1831b019e1764334851f0c7e067c0dc851d089e03ba026c06b03e21944042862d0b220132042c06b0ac6169c317804d019e16542fa866d024239aa026c22b02fe018c05d81f10ca209640258b61033e186c0c781eb0636147c542863f00b2038401983611b4617242e38d030336013420380790af600ac042835c86c312cc2128360845311445c78a50824308ac0bf8063017601ac0f8865104b2012c5b0819f03d60c6c2b181b9159a14742278a51084617442e685eb1a0e0b8c1148a4b086a0484071c37901c519462b1831b0b1a17bc3318a851cd606e4566805b171e37b2035c31b00c6158c22c817f133e11846df85411cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x13fa04cc5330ce20b3a044ce55076d01d64e2846505be09ba025c043131e012c3ed800b14390096012824e80cf016c2e2854100be018400185728097012c0a2895a80971d5c0bc8067024e037406c807503f600d4036895b133e17d433485ef16c2158c11586e30dc222cc22c80631b7e06e42258259009616b452a8105131101d63ab806d12b6267c2fb894f04d204e4428875700da267c2f7822b0086263c5b6845d00d22624083825880cf019c3ab806d12b6158c1ff82f280cf256c03688b308b21d5c4cf85ef16c219342f985e51b7e158c11881790dc61b841ff88ed08c21054211843f00ce132407780ad10f9019e0368757116636fc0bc845907fe118421f899f0bde2d8432688ed0846105403185f70b2a01d402389070be217cc2b18033006a010c4c786e30dc226540df80e9126e292c4c085c91a0e002420c857b016a102c4c481a10132041419980888087256c02187db00ce05160f88906827316dc0808361039d034653f84008087010c1d280d107d2367458540d19b3a01b42b087570646060437186e112b6366c09c839d1165010e1f48995061a010c1b7815d028a03441828d3110a10c362098067916601b42b087570646060422c806312b619e42a082df08c1010e0e5875700da0c8c4ca80670c9219a4067864316c206044598063033e10041d88077004e292c00c86810b9226042c4895b008600fa182c75700da19fc45942c7858e0c7c19089c285e705ec11e85f30b4e293473d42d987060e5a169c1f706f602ec0d68cf10d3e20e213cc18704f20fe2163c773063a1dba136c7fd1cb221ba109c2130949097e14c8423004e2d3421a4245923e114448d41dd8dfa1fe43fd87f50f6a1e62061c0c303b9062e0c583e280270bcc00941c5848a0714633425787a2173a127c06100ed09160e282c70592312a120c78f1252200a117c5650ca61042103c24f0f4612cc3e141ef84a6270209bc2d91c5d049e5868b0905be2ba201ec137007a149c1a58341069a0d4a01ec03d024d04de20f813705a6003e5a282df06a2342c1a283d9001e310209bc41f082a049c01e8b4505be258418481371a1614fc1c98c40824f0b7c5fe40f796da0b7c6164025804a009c5d0400b873e002a00fc3b5003e1d040f6805b1029002e2f082530b96120423c800b04ea104c5a3400b9b1a14e40c489b3011a168c07b8a67001609142078d2d077e0cfc09341d584da175411982488337002c21484e88137026c095414f949602d42e440a98e4e053c40c817301520ba447c840d00b6066c6dc836311f9066e223814f81520ba439388f9061e053c47e819b14be23dc1948451079e33620cdc0a905d20ed4206819b12521e7c05488f90e4e0024479825711de34e429c8d67146a0aac19d861f00f1066e39388f901520c3c494879f11ee33f4323862f070218e415582e9081a044419d83ba829f1c9c494879f02f202a447c8b2d11ee100c2b0857f076a0e0431c860f05960c32054c8f90e4e0c6c054412586062672054c8f1003e02a473a88f911ee217c438845908720fba054c8f911de395405489290bc20752054c0a90e4e395447e88f914be106a054c72711de1e7c01c88f911ee0dfc204401f803e23bc1da88f90e4e21c40318aed021219b43cf8595125220640b9805b00e9007e00f88f9076a156c47886c10e4e09cc0a7879f02f207bc18288f702b223cc25588710462018c22c83a91bca0ec4216842b045e01dc019819b0152175c2ec862f024a33c4675843d08f609020cdc063046202ec25581790056292c67585c70c6218d43178d030bb2054412f819d009610f4103819a845f1644117858c8753199c331822f8c5e2d841174305876a007c478814f0f3e07bc3cd827319fa191c321862f16c21a04479822f99d600ac054c8f901521c9a0a7c3a910e224a440c88f90e4e2b042b484f711f902a67418870803f23c40a783b501521e7c22d88f710e233f432480cf0c862d84323862f0e4e05e409080330c9e23e447883050ab61b04361806308b210043268477045e02e400f875e88ef09cc47888d7005633ac1c288f288b723c41da814f01521e7c182839b083d0c161c0837b11ee056447940a9829e24a418280a9088f25ac47b40a986de02a2182c305029d109613f8ca30a62136a182c305075323dc494896a860b0ea420f414f876a23e439388ef029e1e7c494830502e620620a7c42f0ab60e0c0a7866f0d0612e4729414f8b2e16ac28f814f1b410c164948819076a23bc18288f90ab61c9c02d842511f211442e588fc860b23e418288f686770cb419d8cf111e510966db88708837211c40c440d8e4e23e447a88f1055a186c331840d056623f2206c72711ea23e447882ad0c36190c32f88f70c46165c596827710310d8e032836288130c540318870880723bc47c88f71caa0ed41be842f08190756438881911ee1c9c19188fd14d6192433480cf0c8617a45b0856110be1b04361845900c632dc576819f0a3e0ed43cf845f11ae13b447183b7020207546ec43ef9caa23f21f5c53111d90f7e05d804487bb07c433c43c98f921bbc3c786a10d461eec2b0839d89da0fba1c4ca050e91037e1e580de84ef05cc13b423f83ee18ca022c1790add007600e823e803f007c0224387862e163a1b4c41b09390d0e1128388860b217c16240a5814a) (ReplayFast.packedGroup 6 0xcac06c8111003621fc4398877079e11441b880470616335202ec05d016a0364054899f0bea19a42fb85950222006c33c856101a102d605480d90222006c591887e80bb02a400d818101b2158408880b50a6214b4229845708b221d449a887f0f12035c3328a7b0c8e18bc2288697091e1704273849910e60cac1c78b0300ba21da06bc3cf003502d600d818101b202d421c8826816b02d4054801b0302036408885231ab217dc2ca80d714fa18fc07087ac81af006c0c080d701b102d600d818101b202d406bc43910fd02d6054801b030203640888001079e1eb42b381eb16de2382000ce8b0c862d84325864f08b234f470385610f4a12fc65b864d045207fc1008151000202d406b84cb03f2179c525411984c20e6206cc52b015203643d4801b0276248c0de8823029635442fb864b0231052e5c8851a827703643d4801b027624a441a81459a22168c31e8d1c8277366c1e889291045046639981810b0d036600d85650e66060406980d9076a046459783f10c9e15342fc80d30aca1ccc16784bd019a21ec0318e6b160601b472a89230a3604e60d488e71b15046606c83b501a6006c1c78119034a0784304892302be055c167895d027a208a08cc0d30036245c1e187e90d020b3a06cc3e7003502b625d8cfb1b49011e1be832e8037246c0888731015205fc00d890102321e9c06c8047076a10bc0568d9d10f22084031851d00b6361a06cc01b12021cc4054817f1236158c11d85f50cd2036472a81390769036648d801b065604441228c8c80371cc4054817f1236158c06c823b0bea19a400d891f159a21e200dc0d9123602a42b1801b02221cc472a8b4f015a367443c8acb1041036600d80d91caa177c5a780ad0105036600d8ae50cea04ec49480d88277006c6ce8b4f025719543b840d987422d3a067c45902fe158c11d8a11145217bc20a80ef096902b61da801b0bbe0e8c1b7891b018a0444480842f1ae224f46de8286810703d406283db098235c429d854b0411006e48d81110e62049c056812b06de21e422c80630152158c0bf846111da150401e801b1202046423a82910f4e0ed4611804792523954572401b9236044443c84590e6202a40bf88ed133e17bc5b0864d024e36fc03185630a82118421180270be618bc20a843f008e02b41ec801b0d8a1b1c06783b501b2035416980831221036639887a7125213ba056c0a90e6221e4031891b08b2049c09d87a7006a05e406c809702221b143638563133e36fc47685410bde011c5b080cf0c9a02b441c80b9029d04ee48d81110e6202bc41080a9133e17dc2ca8b5b10f103663988127120200e43d380d9076a1cc448d80a9133e17d4334813995da21e206cc0b701b104ae20f83d9024e03d406e87a681b303640578e55074a24045728e1b083d036605480cf92361cc4067859b075a208410287ab123d033e30587a70e62246c4cf85f70c42049c1b780cf01ba139c12a83d905de0d444848b850581033e1b784e7024e0bf415287a701ba1012056c3b501a610c406780d90107020c34088da81071cc401a891b022202a44cf85f50cd217dc2ca85f30bca17bc2b1822b02f21b1c635858510f2116403183b1078236fc54280ad02a610b421f80470106063208cc8790e62240448d811101522b5c1da8e5501c5033e054891b0e6205e40698127169e05ac08c80cf0bea356472a8b6f15c9046605487311236044431f8878822314ac08881250769044618d81110e5a14ac007873706060afc228872907363a1c375837b023228b43804119801e1cdc1ea8ce482230c6c2958303001e1cdc2648479071600240548e2f145a1cbc1f983f50e0214ec0ab824280f3003c50184d4809b0134181807e809b003c03c804d0213297c386404d81520e9c22c817f009a114427b846105a2297c238404d81520e9c00784c90f5a0b4447081eb078236fc183804d02b2243a03cc0a90ac6003c22c810900c639ac7378d790bee114402d82cb0c42209c03c84d9064a243a084c6eb0e6e05ec2288a1081c702a42b180e30bc2041e19580b70491038e031845901c604143a881070ece2c0c1224107815205e4083890108723954025410581c6018c22c800f01520414083890709ee297c40d41078642147c34c8e4e820b02a400780e30992018c3b383210a3e16345b082b9196e0136228804d1229038e22c80a91caa05fc3d6843909ee1e9c52f877680930c0c195800f08b20ed42ad804908de19bc2fc80a9130620b421781ee809307240848766801f172c08285250946003c3cd83f702ae36f40f1400f8a4a04141cd80e306060fa420f8127168e0d4414e834507b20b6c007804916ed04161298b470a4a04141298dad06aa128c2e581df0f3504162e5825307161494251810503aa20b2082c253168d03a61cb878281c709242398252808b01144b7874b12e6038c422867f114d038e0888d5d16d1011622e884514aa26ac054894b12e61d2c29e897700b605cc022822d0012172c4b287cd0176027409585b30b5e169c12c806512be059c4ac803901c501164b98a5512960404422854f0f9a03ec0a5814d0e960c6c004896501d2257c2c1895906f204ec04b804481d325cc52a894b0202211459689770aaa176c07d874b06360ba422b82790a720efc1558d4d00f102d622c80630462074408c4015802a)) (q (ReplayFast.packedGroup 6 0x1492014cb17003e1bec1fd86ef032617dc32586f70df2354c0d186f4803f007c00786fd00021be43778a5f0df61144064401f801e1bf437c845114be38bc37d80010dde088c296846b014610bc18186cb0de1007637c86f707f6296a00dc1f302c100060548047003a158c00d802f0052007c000800f133e39ac59381eb074e0b440b14047803a00bc00d8049076a011c2d48054808f17dc2ca80470002003c014801b003a044403b882680ab00bc59383b5003a158c00d8029003e09cc000800700f101262fb8595003600a400f8001001e012441382771cea243a024c01f00020e9c2b585f50cd2006c00e8029008e0acc739881c808f012400ec02f0052007c00d817f0002003c36489231046089402385f30bee18bc2db85950c42186402d83d51bba01541dc814d01f6040c07e88e9122e141400483bd077e244c19682ab19e20ed403f8e750606242c03882eb05c20b9420e801c808f000400789230052208c11285591cd6006a017c01f0002003c03283b50ad6011c01787ac808f011c03283b50052006c49c801f16ce000203cc81f02b22072032c4c90052007c00d8001001e011c08880650f5a209c03c80cb0bee165403bc05b150a21fa032c0470052006c49c80470002007c014806500ee2ad440e40778052007c00d8001060e07b4501881480cb011c024c7ab0035011e014801b0002003c49187a91046089453985f7049617fa014c01f0002160c023400782fe08f42f9867b0c5e169c1bd80bb0c2239fc11f8cf1107200a401a842b04ba001c30640478002153c00780470f5a019448740478002153c03d80471216114403b40478092006c4c380490ab2006c0bf80010a9e01ec1da8a2f047217dc2f685f30c5e007c02388e9132e245c000854f0f5234e40048539031e244a03dc001003e01361d38d54809300042a7801f001e0124485890f08a201dc026887480ef006c485811102fe081c230845910e90126000854f001e01243d680658002003c491801f003616a418383b503d60e9c16888e08093086400d80010a9e007c00780470f3a23a42d48307076a07ac1d3804d05a221b2023cdc10001007e00f8001001e011c02483b50bc2019443f401f80920ed40238001001e006c00f80e300361eac3fe401f8092007c1da40658036041400040498992006c023811102fe0004007804900962b5c21787ad0a9e01940fe845911da017426a40658002003c0248047009610bc023801b02220004007817f145221fa024c047003604440bf804900ca10bc228846c80cb011c00d804910e6158c5698e6a8093132400d8047022205fc000800f044a012440d854f105a1d9c4c6887280930894264801b008e04440bf8001001e2b5c21780490a9e07f422c88ed03da205402ec39f0901012600d80470f120124133404780da011c1da805d0f5216fc00d405d808e01b402e80c50002002c0e6405d8002003c491854f104608941da8559003605fc46e8a3d0bee17c42db85ed0cc2017403289130012245c6b183cd02061464165813080cb006c0bf8001001e248c1128a3d0bee16542f9862f06ee3604594827d0c7e21ea02ec001001e248c2a78823003605fc1128a3d0bee01743e082950bfd0176000854f1046003c491801b052e17fa023c0010bc200040078923003e208c112801b00da1ea401c855902fe21ec0318e6b0bee16540928076803f297c000401b800202a400f817b0e660444007873708a2006c380870d0919006e0008a5f003500be560802e803f006c00085e10dd5006e000800f0e6e007c00d86eb0a9e0f54380401b803e0ed43998001001e1cdc2aa80d3008e02a4717822b00361c0438686e5079a17cc2f7872f0cf60024396837b095639fc6668197192d006e00080a9001e1cdc0c3801b0432343c392401b81520ed403d80d31c5e02a41da87330222006a023c3b50e66011c394842f06de04444d180a8808f0e6c000401f803e02a42868001001e1c3439981110e6e11442c9401f8002153c71786eb01520ed439981110eca006e16c87290002153c375817b001e1cdc3998583151a1caa000c0010036007c380401b8152006c0bb800101b2044402383b507ce1bac02e86790e821c3c22c85e30e520e8c041405d80022532023c0010036036408881bd1caa1cda00fc00101b2006c00f8e550e6e1c3c22c80a9030610e200fc3b50002007c37580d90222006c1f380a8803f0364000870f08b20ed400d80a90306178c13587288003011c0a4801b01b204440548065076a000406b80d108b201740c0867f05be2c4c23083350d02007a06bc3d10ff903462b0845900c610042a082810b2a134c3368aac8003036408880a9003601941da83e7008e1584000805b0f4a09b4096878909f6025c68e8210800302a406c8111003619e453d818100021ff2032ce55008d017602e80d908ae02a400d818102220f9c2f187a110e624a433f881a80bb011c72a80d9022202a400d8181076a017403286390596183a032c01b01b2044405483b500ba0ba41948457030215840328e0705920f92032c36f09a60d942a4405d80ca15842a0828109a6075a023c0a9003603640238d850cfe21fa023c0d1008e0172068c01b030203643fe8827016b116421c40478036060406c8111030a02bc13580f3008e041c22c83b506b6178c3b38b12808f) (q (ReplayFast.packedGroup 6 0x230a05fc1eb01720dd405f83311b9903ee02387950e3a04d400040478a0e011c44280fb010a017446440fb808e117c4424047820a03ec46781ed0a0e0214464854f101e13742f886610be617940e580010926011c34988c30a0a046c00488bd123a068410741058a0e1c740bf806d020a021446788c903da12b42a7880f09ba17c433080010926091c34983771186002445e410580da17842838105101e1c74464831f037904165c8854f0052232207dc71d090a166c04b880f00b60d0a01bc42f092607cc0624029800e00dc4548029042a0002014c037000e22a407d881311a21c8404285231aa20dbc2fb864b020a012c2cd8799005212ec32f88c71b92292427082650a020452082c037115235442fb864b0e422344291836f000e03ec4098afb1b3a1e6207dc8d10e420c8c10b8966806f001c01b80fb0e3a203c18c860281f7080c00380fb020a200c27e8000820b13d408240fb8406001c27a8e3f070d00de00384f501f61c7438a8037020b08641c340fb810a060407d88a50632161c32785f9020a1e546e28000820b0e946ce410383b61a1c6e240fb8302001c27a80fb1c720e1a07dc2191609021604280fa80531c84460837506d5006e34786690d1a19ec217832108d1001e01488970036021444981031002153c3c68899112a156c389888b03ee2bbc446831b0b52114444785eb02b2001c44841038e26225400d88990f56222a00dc8950052225c389800f11260c8c008888b000207cc00d867906de36741e88800805300a472a88988053040c01480008207003c44c810314be2002081c88b112a1eac38940298e26224c014888a81f7000c46940e59caa031e00880c712522042063c8a7018e088400040c7914e25e44674011926a000407d80c7005a040c2ae878f070233f44d486470c8622042d3861b16d2200c30080e500222aac059889f1136131c4528e43071a22742718a588207229c07dc10316d2204407d88ce82072da406383e70f2a1dd407dc001126a28fa063c31900590216016800311522344042801b0001021600188a9005a234419183e70f320dbc1b988c1018e000469881f3147e204a03fc001013a07d420f80d107b100b638f80010e3a1c540f9802d147e1bfa030c37d091100b600181490e41000e001802d006f060c38a402d80061c7c000871d14b6193c2fc85fb0e29000e00188a7000200a61118b048007000c0148795114a0c641f34029800606041f4832300521acc358878f070233f432386430cf6186c0008935141229b41628121084a1db40428881113e10b421585310952350422485bb0b0237a41778385113900a61918181079e114417c8b23099e18da001c003030200b4191802906d6193c2fc803700c214dc0c94061806e00a44408a09000100de05781851cc900b645280af030a00a40168e65110900b60c084ad048e0002014c36f1b39000e00188030a0e07f45824003863206f445283190aae01fc6da800300c2017c02d8dbb07a604b42cf81810b0e191430a86470c5e114417c86270c6e0b9c17280290a5a115401685fd0c0a09442b885750c4a162c2488037055e00fc6758b390765038e3cc87ab0ee9001609b84cd0009023e04780e316f903de0368451009503ce0c8811681e302dc00540ed9c5609ec28a896e81a3034407880d501d903c61cd838b01da03441a682330ba903b61a6824881a30d3406840d7800a314c01e8c5481a3035c000834f01a1035e06b808f16ca06bc071c1b11701038646882231149037e39082230e2903660e9874881af0e8c1a680d700020a2c1a7857681af035c07680d9015e0d3c1cf83a514aa1494257804b16be27b42098aa10396069c601848b18f103662608d6881af0e940578d210002104c06b8d1b105e290206bcd210826008452040d585420caa068cb55001a2d1a065c24b13b102060058081073e385a040c54f001e0edc11a8cf71a2d002e0058a1d0fda002c040834b01e90206040800b01ea09cc1cf83411252032c06880d50ea2048a06ac2b1000a2fac66e8cd119be00641b440d1966a2bcc15840cb81960ac414b8ae6819714940b880d08103002c0d3809101960a5c086834b0a4a04fc04080d1824621ac21788688197069c139809105320a14065839f0655032e6858c7e801709cc00582730656142a064c1a705320242062c3eb082d030e1398b8a81771da41bf84828153210c0518802814b25d445480a380c60c5200fc555063611441ea801e81072cf438a407f8302095a03ec4571a1101a6034825901aa01f4078407b87921f2a03cc2e3108221145a8883c80ef1c2c35786ad0882219a038ca0316ca26640614065801e0caa02ac0f718610126052824c808f233c468889502da2212014c28d05220a0a00fc5ff0cda1a446ab401d8dde007437380290df21bdc18b8a3b05ae007c72a86fc8053003c37e801f803e1bd400e86e701be1bba00fc6f90052007c18b86f6803f0074373801f0dfa000401483030df226743778a430df500a637c801f0dfa1ba400e86e70dde08946ad401f8df2003c37b8317001e1bdc00e86e7034a1bbc0008e2f1a95007600e8e550dfa007c1fd86f70df202d4374401d80021bec01486fd003e1bdc37785fb0bee192c00e4029803e1bdc37d86f90ac22c5c37783fb032617cc33d80290de60adc666802f891e) (ReplayFast.packedGroup 6 0x402387650be619ec01b8025001e00bc37f881110262bbc5368805101205642d48806805f010c0168b27008e1d9401780330e3e1c5c18982d880670094007802d0086011c01988d315de012a019c033004a010c0168b27008e1d942f886610be6169c000831b08a228642f588c51162002418088be805f0094021802d164e011c017871f060e160c45b402f804a003c021802d164e011c0bd802f0e422a342c18718805f0094021802d164e011c000802f0d960c0c22885ea805f00940078043005a2c9c0178046806700940078043005a2c9c000804703fa088c06f88d315de22cc017c3070b0622e2012c043005a034c037804700c21c6c01b880d164e1d942fb85950be617940bd831b006601640298035005e220c0128066805f010c01680d300de1c6c0238b27060e00bc45a4035808600041118149019900ce021802d01a601bc38d8047164e0c1c45a831b006e20343b285f70b2a17cc0008073167600d4019805f005e019c0a48864805f010c01680d300de011c030871b15de22b459387650be619ec0008385117629b40d6802f0199019e021802d01a601bc35d80610cf6179459380011106052425680bd0eb623340ca8abe806f010c0168b27008e1d942fb85950b6e034c037817b0002088404e80370e360c6c02d8d33167500de0218047001e00dc042871e806f003c0168001013a010c59380470eca17cc2d382bb006e1c8446080e71166056418388b8806f00045218046805b010c02380af005a00740378793001e038a016c0af005a026c01b817500cd00de00781fd0002011c37f8813006e201450187ff02da02b40034067815e00b400781fd0002026c05f800f0d7a1afc39080470ac607cc11b85f30cf617dc18d8a6300ce0f2c21988c70012230205fc047015e00b40008a430137003c02180470e3e2044042c7ab11a501f62b18e6b0bea19a42fb86210b2a05fc187814705fe0bbc34a844d00f900b6021802d00c3232c0638084805b02bc17180010086011c0f98061013600b4042816106de0dcc06180c5017e011c021802d064628ec1838806818b011c021802d064628ec40240c3808e202435a86b700cd02fe47582610232347c1a282a481370004057806103e60b8c023871b0d761ae44068067933e17dc2ca85630636019c07e899f0bee16542db82210ac60c6c02d809b00cd01860f982e30086011c2b1842f017e36bc2fb864b00c21c6c19080c5091e00dc29280cc817f1bfc497880c815f00040218047017e153c05780cd01ca07cc070842f0185039607288ca81c3153c5c9800103e609ac3a888ab144a22b2066c085119902be05781850a9e010c28380031cca2e4456340bf8002010c0238935003a1e5c0378793001e1e6422885b0806f05fc190803680df00440424043808e03340c18043063a01bc72a8029172202fc0708e8b0c9e17e400082231b8a29ec00e40e1819a0f3c05fc06f019a39540148b9100861c843cc843b03e20002037c0cd00de03fc05f80e1079e204a070c0cd07a202fe066806f01fe011c021831d017e1c840de86fe817f0334023806f01fe07f453d406f819a39540144043819a02fc023871701c220146c280430946121c3ac8a7b078e01ba070c0bf019a395402583cf017e033472a802917221e44023871706460f7400040cd819a038438d8047017e1c5c18980fb14be1bfa07dc45102ea1742070c0cd008e114405f831b01c20cac00082231919038602380cd0f5602fc0708a5f1009038602380cd1caa297c2f080e30072011c3d5831b02fe11442b1800103fa07c44d382f310160de40048808819b02fc72a8047019a1c84466804b02fe35642f083210bee1e642ca80390b8a297c40940cd9caa233452f8e5503f902fe06680011caa011c05f859b14be1e4c46681f10446114461840bf819a011c070817f1caa07f46ac85f50cd202fc466801f0a1d033602380e102fe3954014832301f6267c2fb864b019a0db40238b230346231a066ce55005212f4066813881f703840238e5500520e8400081f11b2a195407d84bd019a0f8408187991b0a33dc3ba8017027d040e2d18503098903ee00081f103ca038472a80470f1622242cd8d850ffd038672a80e10e36060c3908047020604142cd80fa820b395439080e10e361bfc11289ad008d040e070871b030639543908047091e0b3407dc01d000237142fb864b14b50386070848f06b903861d382d10e2200040f2856b1caa1c840708d390dfd03863428046817f011c2b18e6b0bea19a405f8813056639d440340bf808e158c73585f70b2a1eac13b8e75117102b602385631cd617c4330881314320db44054047808e234472a80ac8173040417d40ad808e234400788c9002202b4494880e815b233c02388d1001e232400880010e3a088429a806d07460c6402388d1001e2324000856503e636bc2fb864b0442125414d88c306e636f42e188bc808f03ec40780ad008e1e542838a5f119e00040708dc5092617cc2f8867b0cc229b445e80090a2e230a056c8c9015a088c00040ad8a0e00a407d880f021e140c00180470f2a156438e80ad110a12f400080cd020601b41d084b70c2e33dc00b40ad8006132407d880f008e1e542ac871d02fe02e40f58641152217cc2fb806d0b4e179432583a101220ff432c8d05017e22f418c8dd7015a)))) (q (q (ReplayFast.packedGroup 6 0x645aa402380322d1a010c0d105520a94486803f005e062a00cc015000a034426b401580020014004813f0742195427384a1002a08443ee820c802b139c72a84c9076e18b40d3809100aa0064094801515b900660db809916223034608844f04bd004e70a822304421e1a004c005075a132413986550b3602dc2d18211011229040d38091008e00242118013198a3454147401398fa027c5c14009980a2ffc16e8b52800b09cc00c800516d2002400180130f3614cc00081cb08b238c4340840700c61b2c1fd80ed0fe60c8c010831507e22c4c13f8643082a2d840cf80ef13fa1684068829e8027001400b8303000a0024001801916d209cc3cd85330002072c22c8e31023e101c34080630556004c1fd80ed0fe6008418a83f1162618e413f8643082a081c5b082f1033e03bc01584cf198d008653e849e8027061c1928b630279002600c80050026005c093841f05521b2c0044013800a004c00bc0d1027d004e0108019000a2da419480130046005c1524023883e0a741a8834713da33ec1b3849e80270064000800516d20f64014801300aa05540dd81c709862ac4109814101420d62010c00500662d1a009cb69005234ac2618054800b0064009800500020064009802105ae0344151800f080e0a7c5aa40218002006400982d70f6e003c1928071080e0a7c4e68617004d004e00982d48013002406b401380260a8c5a340138026047c340841f00060c0c0938019014e008419487e7056e056c5c284590ac6018c2a08461007a23b2009c0010032008401180b10316004c0e2402386520c0c1ec8029004601540dd81c71562024c0508b850585008e011802d1c2a371c33c4023804a2db2010c0030606000400c800f064a0084014890d16ca044c1db805480430074010806316da137c19b8e1480330e8c0208d9d003203d42d18003000200c4011804d1a22013c41b89ab142d013e00081e903e6249c50b404d800226f40f4816280470e443a0800105520c0c07a809704e602440d38023001e177c2b0804709a6010c50b804506ad008e0d380910046134c023cb8918ee0b7464b40319a4206d46b8402380020aa418182730e820e4426a804309ee285a00cc04101ea000c1a880f51b3a129c00c89cd00463a1c6e185108047367407a84a7003202ac1a389b304e60c0c14e80230061006600c89bc8047367406989cd004601d46018c93190205946484023834e00042d189b31b3a06242408d8d0e820e4429c8cf7077a008c15e8293008707940674041874624a402082a9054a290402182550606168c07a841f000224a40558547008e123c1a4804d1a2236f43f28e230a5e013c03c894506e626aa027c221042a1c0c2a48830809b11fc21040478a4a0edc2b685030416109c262809480870aa42d1800f1a4e0c941db851314aa1114108404185aa03d414e805506a2168c494852500820edc4de850304160c2426280f2808303d41a389b31252062442784811b1a023467b81ab010d00fe13887de805300a41ec4037801e03c45504017970a0bdc131804f002d00d611182150e8900ce0c38a2d053a042a017c2f7065100b63fa82270f01009e00e87850fee1fec3e6807d0fc1009600e805b0ef61e1c57f87808043007402d877b0f060c1c3bf401f8002008468d882e8037019407b401988ca09bc16f830880230b3c15a80a302d5002618181c3054d001e1e98009043e001a004c3230ac2018c11883d314d6001c25f862b0c86040402b805100d226e2003c45900c6189c25f87a50cca112400c864316c2067c0ce80271972174c01f4003804a001c4538003001e076400f88a51152155438a80010926002444d842f0022006c120803903ea03aa00dc3d507ad00460128007114e000c00788a90926076400f88a50aaa1c54348801b0b6e0e0c01a82408013009400388a70006003c45480010926007c45285550e2a00443c7893502f22ae444f800902b200b2003c0250e2a229418d8003001e076400f88a90aaa00bc5b3878f02f200040198803010614f41ea8227006a001c0a185b51142066459b85288067000c026802f804a226c0018715003e17843c78033113e0de401785a516ba0094001800f003e22a438a8001006a297c401403580b60f5411381328067000c2b584bb072a18ec32d832702ae010417a865502dd00be0bc80391add00b645082ed1139007e012801f114e1c54008878f02f22294001800f11521554016839b0716226c44f842f007224d4303402d804a007c008878f126a00a620f80dd024d007e00880250006297c3004011804a1c5400180d30482229400788a90002089c00f4003805a00442838029000600bc0198035027e0344095403580060094000878f1006022c0354033805a0044017817d004a1e3c01988a1004a000438a88a50646375c3228b5d025e200c321861b09e60f14001855711021b3444d81e70742141c01481d917461a5c15681c7091e22741f684e5113e38d41308d7d093500ce283836d005100be0128929100600440008227005a00941e9850703b23272008c02d004a00440038715114a22a42b080010292200c10d80b880230094454802d1caa00440128525091e36f40178d71110100be012802d000239540638011114a1c541918181039607a45a8889f09f60cf4106402d91460096021802d164e) (ReplayFast.packedGroup 5 0x39541d786810026007c049852480270014000800300120034618801b02390046002800100060024006801104d2251c6e083fb000a01b4025855500060004134822314aa0c444aa86d30e8e1b443b4839c802303dc618400d80da1ec44168e55009616f400686f114fa1f52006c3fb00da11640f8843912a900260008009001e00340938055002200e40098dc109850046007870d1b8200d43a6821d0e850036004800f0022000c000879b067238c4203868100c60054006800100220ce4718879b0d02000c03180150a661164004800f012210bc3fd8a750f99003614f800d011e004a00acb2703ea00e44b281a703820082004c011000200141fd8009024e015400a8b69002e00741c487cd058a1f2a00ec61d0442110c07c80e90f09005e1fd8039002e25b43a5807f0e09005e110844301f21c2c15883970e11005600481270022005400b8b4b03b900261fd801100060004002879b0a66002419c8e310fe61a0422c80390bc61f443e686a50d4e110472682150f79004600180011caa004415c85bd003a049c02a802300720422011c0130986061c5b58d2a803b395400e802303e22392011c7cf03ca1ee2010c37907bd00761678459056a00740d38091019200e414280210f5e1f146c08acf0c61008615a8abd059d00761138a5f08cd004672a800307f600440938015058e005c00e87cf0fea1fe4031801988b208bc4764017858e00e43b7803b0e9900560028055024e0fec001800104460874188801509860e243e586a10d4601ec011801c802b00e438680d906fe005c20f40119caa000c00080150022006401087cf03ca2dbc3dc4021807207c43a6401980220fec72a80030002001400c801d0c3a0084111821d09860e243e586a10d4601ec011ca5501761102010c0110032000c0028001002a0fec0648021071202d43e54021800a18745b787b2803300440008003002a00e45b782b48023000400180151caa069c0088019003a130c3e787f50ee21f8c1b78654803307c44b8874d06fe0292008c001034e0704001801507f639540028223043a0c4400c89f90022007426187cb00f6018c52a80bb0629004621b837f01661f4c008401996de05aa00ace55002a0b1c01081a7019200642e640218e1a2b9400981c113f2096a00ace55002a008438680390025008672a801507f6024414b8019003a00843e4877b0f960f4c27e807a804300742ac80251545006601c80db056a022c0b44015834e088c3868ae50026089c1bf80a8801314cc3f98e310f6e018c34087d10629001600a80050002034427386550012006401087711c2219c472a8023004e130c0f88ab2804f)) (q (ReplayFast.packedGroup 3 0x18c17185b915ca004c00c8dca801b00244948003000200340078e5505c6032c0058011002a005c0608391142e11643a085e31c52011436b86d508c6150a00bcdbd1ae1005672a800f001224a4001800103e6088441b88631a222dcc03b4011801e01240088628801b002449480030002001400683b714aa005400981890102299c01b83ab0ad6066c13a4013800a0b8c57285b9002500560f981e51bbe117c0b1401393f21c341af8013044e25d436c86db0739004e42186ab0d520e72006c00d010202dc1d58e16801b0034005862918ea004606a8e16801b02dc1d28e168013000c000800500120034008800f16d2) (q (ReplayFast.packedGroup 2 0x104a001c00912520014000800b128e069c025800300da116417180070872205a003c2e3000a01b406984c908be15440d9804312aa1b4c36880071075002e0048929000a003402a8011001e3954005832b051100460c4808114ce00dc1d5856b03360a2a007c005001a01540048929076e295400180010e1a) (ReplayFast.packedGroup 1 0x500020024494800b000601544a38145105d000e0058009000a001c0018e55002e104a003c5e100ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18977 : (runProg 6 (evenMask 217) (s18977,get4 s18977 0) p18977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h82 h84 h86 h88 h106 h110
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u90 := (R u86 (R u84 (R u82 Z901 82) 84) 86)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5090 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1456,(R Z6068 u70 70),Z1456,Z1456⟩,⟨(R u49 Z2511 49),(R (R Z7346 u83 83) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3637⟩,⟨⟨(R u1 Z415 1),(R (R Z5432 u87 87) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1826,Z6551,Z1826,Z1826⟩,⟨(R u113 Z2940 113),(R (R Z7701 u94 94) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩,⟨⟨(R u15 Z621 15),(R Z5547 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2028,(R (R (R Z6818 u68 68) u92 92) u94 94),Z2028,Z2028⟩,(R u127 Z3164 127),(R (R Z4754 u72 72) u90 90)⟩,⟨⟨(R u15 Z767 15),Z5778,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2261,(R (R Z6981 u70 70) u92 92),Z2261,Z2261⟩,Z3331,Z4917⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5111 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1512,(R Z6099 u70 70),Z1512,Z1512⟩,⟨(R u49 Z2597 49),(R Z7632 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3686⟩,⟨⟨(R Z481 u42 42),(R (R Z5459 u87 87) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1849,Z6604,Z1849,Z1849⟩,⟨(R u106 Z2994 106),(R (R Z7731 u94 94) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4077 u96 96)⟩,⟨⟨Z677,(R (R Z5584 u90 90) u120 120),Z677,Z677⟩,⟨Z2049,(R Z6843 u68 68),Z2049,Z2049⟩,(R (R Z3226 u94 94) u110 110),(R (R Z4812 u72 72) u87 87)⟩,⟨⟨Z1235,Z5831,Z1235,Z1235⟩,⟨(R u106 Z2282 106),(R (R Z7012 u70 70) u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3418,(R Z4969 u90 90)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5144 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6246 u83 83) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),(R (R Z7656 u92 92) u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3756⟩,⟨⟨(R u79 Z539 79),(R Z5498 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u38 Z1929 38),(R Z6676 u110 110),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z3057 127),(R Z7767 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4377 u90 90) u96 96)⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z5652,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u106 Z2164 106),(R (R Z6889 u70 70) u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u127 Z3252 127),(R Z4836 u72 72)⟩,⟨⟨Z1300,(R Z5869 u120 120),Z1300,Z1300⟩,⟨Z2347,(R Z7095 u92 92),Z2347,Z2347⟩,Z3467,(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z5187 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1796,(R (R Z6450 u92 92) u94 94),Z1796,Z1796⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7680 u92 92) u118 118),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3823⟩,⟨⟨Z585,(R Z5520 u90 90),Z585,Z585⟩,⟨(R u38 Z1946 38),(R Z6710 u118 118),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z3118 u116 116),(R Z7832 u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4585⟩,⟨⟨(R u79 Z748 79),(R Z5738 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2214,(R (R Z6941 u70 70) u85 85),Z2214,Z2214⟩,(R u63 Z3272 63),(R Z4890 u72 72)⟩,⟨⟨(R Z1390 u92 92),(R (R Z6019 u68 68) u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3563,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5096 u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1470,(R Z6080 u70 70),Z1470,Z1470⟩,⟨(R u49 Z2522 49),(R (R Z7576 u92 92) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3644⟩,⟨⟨Z429,(R Z5442 u87 87),Z429,Z429⟩,⟨Z1830,(R Z6563 u118 118),Z1830,Z1830⟩,⟨(R u113 Z2953 113),(R (R Z7714 u94 94) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩,⟨⟨Z643,(R Z5562 u90 90),Z643,Z643⟩,⟨(R u38 Z2034 38),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3182,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u79 Z791 79),Z5782,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2266 u42 42),(R (R Z6987 u70 70) u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3357,(R (R Z4952 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5116 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1525 u22 22),Z6130,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2634 113),(R (R Z7637 u92 92) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3703⟩,⟨⟨(R Z485 u42 42),(R (R Z5463 u87 87) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z6624 u118 118),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u63 Z3019 63),(R Z7739 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4145 u96 96)⟩,⟨⟨Z691,(R Z5598 u96 96),Z691,Z691⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z6847 u68 68),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,(R u63 Z3234 63),(R (R Z4816 u72 72) u90 90)⟩,⟨⟨Z1273,Z5853,Z1273,Z1273⟩,⟨Z2286,(R Z7017 u70 70),Z2286,Z2286⟩,Z3437,(R (R Z4976 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5152,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6280 u83 83) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R (R Z7663 u92 92) u110 110),Z2755,Z2755⟩,Z3761⟩,⟨⟨(R u79 Z550 79),(R (R Z5503 u87 87) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 Z1933 38),Z6687,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3071,(R (R Z7794 u116 116) u118 118),Z3071,Z3071⟩,(R (R Z4409 u90 90) u120 120)⟩,⟨⟨(R u15 Z730 15),(R (R Z5660 u96 96) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z2172 106),(R Z6894 u70 70),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3256 127),(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R Z1310 u18 18),(R (R Z5954 u68 68) u70 70),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u38 Z2356 38),(R (R Z7114 u92 92) u110 110),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3505,(R Z5008 u96 96)⟩⟩,⟨⟨⟨Z354,(R Z5191 u120 120),Z354,Z354⟩,⟨Z1808,(R Z6475 u92 92),Z1808,Z1808⟩,⟨Z2880,(R (R Z7684 u92 92) u110 110),Z2880,Z2880⟩,Z3829⟩,⟨⟨Z590,(R (R Z5529 u90 90) u120 120),Z590,Z590⟩,⟨Z1977,(R (R (R Z6719 u68 68) u70 70) u92 92),Z1977,Z1977⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z7846 u116 116) u118 118),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R (R Z4736 u72 72) u87 87)⟩,⟨⟨(R u79 Z752 79),(R Z5745 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2238,(R (R Z6959 u70 70) u92 92),Z2238,Z2238⟩,(R u127 Z3293 127),(R Z4896 u72 72)⟩,⟨⟨Z1398,(R Z6030 u70 70),Z1398,Z1398⟩,⟨Z2454,(R Z7154 u110 110),Z2454,Z2454⟩,Z3589,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5100 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z6088 u70 70) u110 110),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z7586 u94 94) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3652⟩,⟨⟨(R u65 Z446 65),(R Z5448 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1834,Z6572,Z1834,Z1834⟩,⟨Z2966,(R (R Z7719 u94 94) u110 110),Z2966,Z2966⟩,Z3878⟩,⟨⟨(R u79 Z648 79),(R Z5573 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z2041 38),(R (R Z6829 u68 68) u94 94),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3197,(R (R Z4800 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5786 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2272 106),(R Z6992 u70 70),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3394,(R Z4956 u87 87)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z5130,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,(R (R (R Z7641 u92 92) u94 94) u118 118),Z2668,Z2668⟩,Z3721⟩,⟨⟨(R (R Z506 u66 66) u90 90),(R Z5471 u87 87),(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨Z1911,(R Z6647 u118 118),Z1911,Z1911⟩,⟨(R u63 Z3031 63),Z7747,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z4325 u87 87) u96 96)⟩,⟨⟨Z695,(R Z5607 u96 96),Z695,Z695⟩,⟨Z2096,(R Z6855 u68 68),Z2096,Z2096⟩,(R u63 Z3241 63),(R (R Z4822 u72 72) u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z5858,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2314,(R Z7021 u70 70),Z2314,Z2314⟩,Z3452,Z4981⟩⟩,⟨⟨⟨Z249,Z5156,Z249,Z249⟩,⟨(R Z1736 u42 42),(R (R Z6306 u85 85) u94 94),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u38 Z2767 38),(R (R Z7669 u92 92) u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3765⟩,⟨⟨(R u79 Z557 79),(R (R Z5507 u87 87) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1937 38),(R (R Z6695 u110 110) u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3087,(R Z7820 u116 116),Z3087,Z3087⟩,(R Z4513 u96 96)⟩,⟨⟨(R u15 Z737 15),Z5704,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z2182 106),(R (R (R Z6920 u70 70) u83 83) u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3263 127),(R Z4864 u72 72)⟩,⟨⟨Z1350,(R (R Z5966 u68 68) u83 83),Z1350,Z1350⟩,⟨(R u38 Z2363 38),(R Z7119 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3522,Z5015⟩⟩,⟨⟨⟨Z375,(R (R (R Z5420 u87 87) u90 90) u96 96),Z375,Z375⟩,⟨Z1817,(R Z6491 u92 92),Z1817,Z1817⟩,⟨(R Z2884 u24 24),(R Z7688 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3842⟩,⟨⟨(R Z613 u68 68),(R (R Z5534 u90 90) u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z2004,(R (R Z6724 u68 68) u70 70),Z2004,Z2004⟩,⟨(R u63 Z3126 63),(R (R Z7852 u116 116) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4741 u72 72)⟩,⟨⟨(R u15 Z759 15),(R Z5749 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2247,(R (R Z6973 u70 70) u92 92),Z2247,Z2247⟩,Z3318,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨Z1406,(R (R Z6042 u70 70) u85 85),Z1406,Z1406⟩,⟨Z2479,(R Z7169 u110 110),Z2479,Z2479⟩,Z3615,(R Z5051 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5104 u90 90) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1504,(R (R Z6094 u70 70) u118 118),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z7619 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3677⟩,⟨⟨Z462,(R Z5453 u87 87),Z462,Z462⟩,⟨Z1838,(R Z6591 u116 116),Z1838,Z1838⟩,⟨(R Z2988 u42 42),(R Z7726 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3883⟩,⟨⟨(R u79 Z659 79),(R Z5579 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z2045 38),(R (R (R Z6835 u68 68) u94 94) u110 110),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3201,(R (R Z4805 u72 72) u87 87)⟩,⟨⟨(R Z1046 u22 22),Z5826,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2277,(R (R Z6998 u70 70) u116 116),Z2277,Z2277⟩,Z3403,(R Z4965 u87 87)⟩⟩,⟨⟨⟨Z159,Z5137,Z159,Z159⟩,⟨Z1629,(R Z6163 u118 118),Z1629,Z1629⟩,⟨(R Z2673 u20 20),(R Z7645 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3729⟩,⟨⟨(R u15 Z518 15),(R Z5487 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1920 u102 102),(R Z6660 u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3049 127),(R Z7760 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4353 u87 87)⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5628,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z2107 u42 42),(R (R (R Z6881 u68 68) u116 116) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3248 127),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z1292,(R Z5863 u120 120),Z1292,Z1292⟩,⟨(R Z2342 u110 110),(R (R (R Z7032 u70 70) u110 110) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3458,Z4990⟩⟩,⟨⟨⟨(R u38 Z260 38),Z5178,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1786,(R (R Z6344 u85 85) u118 118),Z1786,Z1786⟩,⟨(R u63 Z2815 63),(R (R Z7674 u92 92) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3793⟩,⟨⟨Z574,(R Z5511 u90 90),Z574,Z574⟩,⟨(R u38 Z1941 38),(R (R Z6702 u116 116) u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3094,(R (R Z7828 u110 110) u118 118),Z3094,Z3094⟩,(R Z4549 u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z5715 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z2186 106),(R (R (R Z6929 u70 70) u83 83) u116 116),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u63 Z3268 63),(R Z4879 u72 72)⟩,⟨⟨Z1364,(R Z6000 u68 68),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7125 u94 94) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3540,Z5019⟩⟩,⟨⟨⟨(R Z379 u24 24),(R (R Z5427 u87 87) u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1822,Z6535,Z1822,Z1822⟩,⟨(R u49 Z2921 49),(R (R Z7693 u94 94) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R (R Z5539 u90 90) u96 96) u120 120),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z2015,(R Z6741 u68 68),Z2015,Z2015⟩,(R u127 Z3153 127),(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u15 Z763 15),Z5764,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2251,(R (R Z6977 u70 70) u92 92),Z2251,Z2251⟩,Z3324,Z4908⟩,⟨⟨(R Z1418 u20 20),(R Z6062 u70 70),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2504 u110 110),(R (R (R Z7332 u83 83) u92 92) u94 94),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3619,(R Z5055 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5091 u87 87) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1464,(R Z6075 u70 70),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R (R (R Z7349 u83 83) u94 94) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3639⟩,⟨⟨(R u1 Z423 1),(R Z5439 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1827,(R Z6555 u110 110),Z1827,Z1827⟩,⟨(R u113 Z2943 113),(R (R Z7702 u94 94) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩,⟨⟨(R u15 Z622 15),(R (R Z5548 u90 90) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2030,(R (R Z6819 u68 68) u92 92),Z2030,Z2030⟩,(R u127 Z3165 127),(R Z4756 u72 72)⟩,⟨⟨(R u15 Z768 15),Z5779,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2262,(R (R Z6982 u70 70) u94 94),Z2262,Z2262⟩,Z3351,(R Z4918 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5112 u90 90) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1513,(R Z6100 u70 70),Z1513,Z1513⟩,⟨(R u49 Z2598 49),(R (R Z7633 u92 92) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3688⟩,⟨⟨(R Z482 u42 42),(R (R Z5460 u87 87) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1855,Z6608,Z1855,Z1855⟩,⟨(R u106 Z3003 106),Z7736,(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4079 u96 96)⟩,⟨⟨Z688,(R (R Z5585 u90 90) u120 120),Z688,Z688⟩,⟨Z2050,(R (R Z6844 u68 68) u110 110),Z2050,Z2050⟩,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R Z4813 u72 72) u90 90)⟩,⟨⟨Z1236,(R Z5832 u120 120),Z1236,Z1236⟩,⟨(R u106 Z2283 106),(R (R Z7014 u70 70) u118 118),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3420,(R Z4971 u90 90)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5145 u96 96) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6250 u83 83) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7657 u92 92) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨(R u79 Z543 79),(R (R Z5500 u87 87) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u38 Z1930 38),(R Z6679 u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3061 127),(R Z7768 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4379 u90 90) u96 96)⟩,⟨⟨(R u15 Z726 15),(R Z5653 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z2165 106),(R (R Z6890 u70 70) u94 94),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u127 Z3253 127),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1301,(R Z5870 u120 120),Z1301,Z1301⟩,⟨(R u38 Z2350 38),(R Z7103 u110 110),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3498,(R Z5004 u96 96)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5188,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1798,(R Z6454 u92 92),Z1798,Z1798⟩,⟨Z2860,(R Z7681 u92 92),Z2860,Z2860⟩,Z3826⟩,⟨⟨Z587,(R (R Z5521 u90 90) u96 96),Z587,Z587⟩,⟨(R u38 Z1947 38),(R Z6711 u118 118),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7843 u110 110) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z4587⟩,⟨⟨(R u79 Z749 79),(R Z5739 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2235,(R (R (R Z6943 u70 70) u85 85) u116 116),Z2235,Z2235⟩,(R u63 Z3273 63),(R Z4892 u72 72)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),(R (R Z6022 u68 68) u118 118),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7144,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3572,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5097 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6083 u70 70),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2524 49),(R Z7577 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩,⟨⟨(R u65 Z434 65),(R (R Z5443 u87 87) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1831,(R Z6564 u118 118),Z1831,Z1831⟩,⟨(R u113 Z2956 113),(R (R Z7715 u94 94) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩,⟨⟨(R u79 Z645 79),(R (R Z5563 u90 90) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2038,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2038,Z2038⟩,Z3194,(R Z4766 u72 72)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5783 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2269 106),(R (R (R Z6988 u70 70) u94 94) u110 110),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3359,(R Z4953 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5126,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6135,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R (R Z7638 u92 92) u94 94),Z2652,Z2652⟩,Z3706⟩,⟨⟨(R u106 Z489 106),(R Z5468 u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1871,Z6628,Z1871,Z1871⟩,⟨(R u63 Z3024 63),Z7740,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4147 u96 96)⟩,⟨⟨Z692,(R Z5604 u96 96),Z692,Z692⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6851 u68 68),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,(R u63 Z3235 63),(R (R Z4818 u72 72) u90 90)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5854 u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2287,(R (R Z7018 u70 70) u110 110),Z2287,Z2287⟩,Z3439,(R Z4977 u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5153,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6286 u83 83) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2756 38),(R (R Z7665 u92 92) u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3762⟩,⟨⟨(R u79 Z551 79),(R Z5504 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 Z1934 38),Z6688,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3080,(R Z7795 u116 116),Z3080,Z3080⟩,(R Z4413 u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z5661 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z2176 106),(R (R Z6899 u70 70) u118 118),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 Z3257 127),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨Z1341,(R (R Z5955 u68 68) u70 70),Z1341,Z1341⟩,⟨(R u38 Z2357 38),(R (R Z7116 u92 92) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3517,(R (R Z5009 u96 96) u120 120)⟩⟩,⟨⟨⟨Z360,Z5192,Z360,Z360⟩,⟨Z1812,(R Z6476 u92 92),Z1812,Z1812⟩,⟨(R Z2881 u24 24),(R (R (R Z7685 u92 92) u116 116) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3830⟩,⟨⟨Z591,(R Z5530 u90 90),Z591,Z591⟩,⟨Z1999,(R (R (R Z6720 u68 68) u70 70) u94 94),Z1999,Z1999⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7848 u118 118),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R (R Z4737 u72 72) u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z5746 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2240,(R Z6970 u70 70),Z2240,Z2240⟩,(R u127 Z3296 127),(R (R Z4898 u72 72) u120 120)⟩,⟨⟨Z1400,(R Z6031 u70 70),Z1400,Z1400⟩,⟨Z2475,(R Z7155 u116 116),Z2475,Z2475⟩,Z3602,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5101 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1499 u85 85),(R (R Z6090 u70 70) u116 116),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7593 u110 110),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3661⟩,⟨⟨(R u65 Z449 65),(R Z5450 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1835,Z6579,Z1835,Z1835⟩,⟨Z2978,(R (R Z7723 u94 94) u110 110),Z2978,Z2978⟩,Z3879⟩,⟨⟨(R u79 Z656 79),(R (R Z5574 u90 90) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z2042 38),(R (R Z6830 u68 68) u94 94),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3198,(R (R Z4801 u72 72) u87 87)⟩,⟨⟨Z935,(R Z5787 u120 120),Z935,Z935⟩,⟨Z2273,(R Z6993 u70 70),Z2273,Z2273⟩,Z3395,(R Z4962 u87 87)⟩⟩,⟨⟨⟨Z146,Z5134,Z146,Z146⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6151,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u20 20),(R (R Z7642 u92 92) u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3722⟩,⟨⟨Z512,(R Z5472 u87 87),Z512,Z512⟩,⟨Z1917,(R Z6648 u118 118),Z1917,Z1917⟩,⟨(R u63 Z3035 63),(R Z7750 u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4327 u87 87) u96 96)⟩,⟨⟨Z696,Z5613,Z696,Z696⟩,⟨Z2102,(R Z6864 u68 68),Z2102,Z2102⟩,(R u63 Z3242 63),(R (R (R Z4823 u72 72) u90 90) u120 120)⟩,⟨⟨(R Z1287 u81 81),Z5859,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2318,(R (R Z7028 u70 70) u116 116),Z2318,Z2318⟩,Z3454,Z4987⟩⟩,⟨⟨⟨(R u38 Z251 38),Z5166,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),(R Z6310 u85 85),(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨Z2806,(R (R Z7670 u92 92) u116 116),Z2806,Z2806⟩,Z3767⟩,⟨⟨Z565,(R Z5508 u87 87),Z565,Z565⟩,⟨(R u38 Z1938 38),(R (R Z6696 u110 110) u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z3091,(R Z7824 u116 116),Z3091,Z3091⟩,(R Z4515 u96 96)⟩,⟨⟨(R u15 Z741 15),(R Z5712 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R (R Z6921 u70 70) u83 83) u94 94),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u63 Z3265 63),(R (R Z4865 u72 72) u120 120)⟩,⟨⟨Z1351,(R Z5990 u68 68),Z1351,Z1351⟩,⟨Z2364,(R Z7121 u94 94),Z2364,Z2364⟩,Z3524,Z5016⟩⟩,⟨⟨⟨(R Z376 u24 24),(R (R Z5421 u87 87) u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1818,(R Z6492 u92 92),Z1818,Z1818⟩,⟨(R Z2885 u24 24),(R Z7689 u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3843⟩,⟨⟨(R Z614 u92 92),(R (R Z5536 u90 90) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z2007,(R (R (R Z6727 u68 68) u70 70) u110 110),Z2007,Z2007⟩,(R u63 Z3127 63),(R Z4745 u72 72)⟩,⟨⟨(R u15 Z760 15),(R (R Z5750 u96 96) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2248,(R (R Z6974 u70 70) u92 92),Z2248,Z2248⟩,Z3319,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨Z1407,(R Z6050 u70 70),Z1407,Z1407⟩,⟨(R Z2501 u110 110),(R Z7171 u116 116),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3616,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5105 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1506,(R (R Z6095 u70 70) u118 118),Z1506,Z1506⟩,⟨(R u49 Z2546 49),(R Z7623 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3680⟩,⟨⟨Z465,(R (R Z5454 u87 87) u96 96),Z465,Z465⟩,⟨Z1843,(R Z6595 u118 118),Z1843,Z1843⟩,⟨(R Z2989 u42 42),(R (R (R Z7727 u94 94) u110 110) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3884⟩,⟨⟨(R u79 Z660 79),(R (R Z5581 u90 90) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z2046 38),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3203,(R (R Z4809 u72 72) u87 87)⟩,⟨⟨(R Z1048 u22 22),Z5828,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2279 106),(R (R Z6999 u70 70) u118 118),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3412,(R Z4966 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z5138 u96 96),Z163,Z163⟩,⟨(R Z1630 u24 24),(R Z6164 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R (R Z7648 u92 92) u110 110),Z2700,Z2700⟩,Z3732⟩,⟨⟨(R u15 Z519 15),(R Z5495 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1923,(R Z6663 u116 116),Z1923,Z1923⟩,⟨(R u127 Z3050 127),(R (R Z7763 u110 110) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4355 u87 87)⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z5647 u120 120),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u106 Z2110 106),(R (R Z6882 u68 68) u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3249 127),(R Z4828 u72 72)⟩,⟨⟨Z1294,Z5864,Z1294,Z1294⟩,⟨(R Z2343 u110 110),(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3460,(R Z4991 u96 96)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z5179,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1787,Z6410,Z1787,Z1787⟩,⟨(R u63 Z2820 63),(R (R Z7676 u92 92) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3794⟩,⟨⟨Z579,(R Z5517 u90 90),Z579,Z579⟩,⟨(R u38 Z1942 38),(R (R Z6703 u116 116) u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3096,(R Z7829 u110 110),Z3096,Z3096⟩,(R Z4551 u96 96)⟩,⟨⟨(R u79 Z745 79),(R Z5716 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2191,(R (R (R Z6930 u70 70) u83 83) u118 118),Z2191,Z2191⟩,(R u63 Z3269 63),(R (R Z4880 u72 72) u120 120)⟩,⟨⟨Z1366,(R Z6007 u68 68),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7126 u94 94) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3542,Z5020⟩⟩,⟨⟨⟨Z406,(R (R (R Z5428 u87 87) u90 90) u120 120),Z406,Z406⟩,⟨Z1823,Z6540,Z1823,Z1823⟩,⟨(R u49 Z2929 49),(R (R Z7694 u94 94) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3860⟩,⟨⟨Z618,(R (R Z5540 u90 90) u96 96),Z618,Z618⟩,⟨Z2019,(R (R Z6744 u68 68) u110 110),Z2019,Z2019⟩,(R u127 Z3154 127),(R Z4749 u72 72)⟩,⟨⟨(R u15 Z764 15),Z5775,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2252,(R (R (R Z6978 u70 70) u92 92) u110 110),Z2252,Z2252⟩,Z3325,(R Z4910 u96 96)⟩,⟨⟨Z1447,(R Z6063 u70 70),Z1447,Z1447⟩,⟨Z2505,(R (R Z7336 u83 83) u92 92),Z2505,Z2505⟩,Z3620,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5092 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1465,(R Z6076 u70 70),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R (R (R Z7351 u83 83) u94 94) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3641⟩,⟨⟨(R u1 Z424 1),(R (R Z5440 u87 87) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1828,(R Z6556 u110 110),Z1828,Z1828⟩,⟨(R u113 Z2946 113),(R (R Z7710 u94 94) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩,⟨⟨(R u15 Z631 15),(R Z5549 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u38 Z2032 38),(R (R Z6820 u68 68) u92 92),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z3166 127),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u79 Z785 79),(R Z5780 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2263 u42 42),(R (R Z6984 u70 70) u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3352,Z4919⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5113 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1516,(R Z6106 u83 83),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R (R Z7634 u92 92) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3697⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6612,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7737 u110 110),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z4113⟩,⟨⟨Z689,(R Z5586 u90 90),Z689,Z689⟩,⟨Z2061,(R (R Z6845 u68 68) u116 116),Z2061,Z2061⟩,(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R Z4814 u72 72) u90 90)⟩,⟨⟨Z1238,Z5833,Z1238,Z1238⟩,⟨(R u106 Z2284 106),(R Z7015 u70 70),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3433,(R Z4973 u90 90)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5146 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6254 u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7658 u92 92) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3759⟩,⟨⟨(R u79 Z544 79),(R Z5501 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u38 Z1931 38),(R Z6683 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3062 127),(R Z7788 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4405 u90 90)⟩,⟨⟨(R u15 Z727 15),(R Z5657 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z2170 106),(R Z6891 u70 70),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3254 127),(R Z4848 u72 72)⟩,⟨⟨Z1304,Z5871,Z1304,Z1304⟩,⟨Z2351,(R (R Z7107 u92 92) u94 94),Z2351,Z2351⟩,Z3500,(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5189,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1799,(R Z6455 u92 92),Z1799,Z1799⟩,⟨Z2870,(R (R (R Z7682 u92 92) u110 110) u116 116),Z2870,Z2870⟩,Z3827⟩,⟨⟨Z588,(R Z5522 u90 90),Z588,Z588⟩,⟨(R u38 Z1948 38),(R Z6712 u118 118),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z3120 u92 92),(R (R Z7844 u110 110) u118 118),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4636⟩,⟨⟨(R u79 Z750 79),(R Z5741 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2236,(R (R (R Z6944 u70 70) u85 85) u118 118),Z2236,Z2236⟩,(R u63 Z3274 63),(R Z4894 u72 72)⟩,⟨⟨Z1395,(R (R Z6023 u68 68) u118 118),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7150 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5098 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6084 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2530 113),(R Z7583 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3649⟩,⟨⟨(R u65 Z437 65),(R Z5444 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1832,Z6566,Z1832,Z1832⟩,⟨(R u113 Z2958 113),(R (R Z7716 u94 94) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3876⟩,⟨⟨(R u79 Z646 79),(R Z5564 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2039,(R (R (R Z6827 u68 68) u92 92) u118 118),Z2039,Z2039⟩,Z3195,(R Z4767 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5784,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2270 106),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3392,(R Z4954 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5127 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6140,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R (R (R Z7639 u92 92) u94 94) u110 110),Z2658,Z2658⟩,Z3716⟩,⟨⟨(R u106 Z492 106),(R Z5469 u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u38 Z1873 38),(R Z6639 u110 110),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z3025 63),(R Z7744 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4181⟩,⟨⟨Z693,(R (R Z5605 u96 96) u120 120),Z693,Z693⟩,⟨Z2083,(R (R Z6853 u68 68) u116 116),Z2083,Z2083⟩,(R u63 Z3238 63),(R (R Z4820 u72 72) u90 90)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z5855,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2288,(R (R Z7019 u70 70) u116 116),Z2288,Z2288⟩,Z3445,(R Z4978 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5154 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6288 u83 83) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,(R Z7667 u92 92),Z2764,Z2764⟩,Z3763⟩,⟨⟨(R u79 Z555 79),(R Z5505 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1935 38),(R (R Z6691 u110 110) u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z3085,(R (R Z7813 u110 110) u118 118),Z3085,Z3085⟩,(R Z4415 u90 90)⟩,⟨⟨(R u15 Z732 15),(R Z5662 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z2177 106),(R Z6900 u70 70),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3258 127),(R (R Z4858 u72 72) u96 96)⟩,⟨⟨Z1343,(R (R Z5956 u68 68) u70 70),Z1343,Z1343⟩,⟨Z2358,(R Z7117 u92 92),Z2358,Z2358⟩,Z3519,(R Z5010 u96 96)⟩⟩,⟨⟨⟨Z366,(R (R Z5418 u87 87) u90 90),Z366,Z366⟩,⟨Z1813,(R (R Z6483 u92 92) u116 116),Z1813,Z1813⟩,⟨(R Z2882 u24 24),(R (R Z7686 u92 92) u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3831⟩,⟨⟨Z595,(R Z5531 u90 90),Z595,Z595⟩,⟨Z2001,(R (R Z6721 u68 68) u70 70),Z2001,Z2001⟩,⟨Z3124,(R (R (R Z7849 u110 110) u116 116) u118 118),Z3124,Z3124⟩,(R Z4738 u72 72)⟩,⟨⟨(R u79 Z754 79),(R (R Z5747 u96 96) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2241,(R (R (R Z6971 u70 70) u92 92) u94 94),Z2241,Z2241⟩,(R (R Z3316 u96 96) u120 120),(R Z4899 u72 72)⟩,⟨⟨Z1401,(R Z6032 u70 70),Z1401,Z1401⟩,⟨Z2477,Z7157,Z2477,Z2477⟩,Z3613,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5102 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1501,(R (R Z6091 u70 70) u116 116),Z1501,Z1501⟩,⟨(R u49 Z2542 49),(R Z7601 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3672⟩,⟨⟨(R u65 Z452 65),(R (R Z5451 u87 87) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1836,Z6583,Z1836,Z1836⟩,⟨(R Z2986 u42 42),(R (R Z7724 u94 94) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3880⟩,⟨⟨(R u79 Z657 79),(R Z5576 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z2043 38),(R (R Z6832 u68 68) u94 94),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3199,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩,⟨⟨(R Z940 u20 20),Z5788,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2274,(R Z6994 u70 70),Z2274,Z2274⟩,Z3397,(R (R Z4963 u87 87) u120 120)⟩⟩,⟨⟨⟨Z152,(R Z5135 u120 120),Z152,Z152⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6156 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u20 20),(R Z7643 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3724⟩,⟨⟨(R u15 Z513 15),(R Z5484 u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1918 u102 102),Z6651,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3037 63),(R Z7751 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4345 u87 87)⟩,⟨⟨Z697,Z5615,Z697,Z697⟩,⟨(R Z2104 u42 42),(R (R Z6866 u68 68) u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3244 63),(R (R Z4824 u72 72) u90 90)⟩,⟨⟨Z1289,(R Z5860 u120 120),Z1289,Z1289⟩,⟨Z2319,(R Z7030 u70 70),Z2319,Z2319⟩,Z3455,(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z5167,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1765,(R Z6326 u85 85),Z1765,Z1765⟩,⟨(R u63 Z2808 63),(R (R Z7671 u92 92) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3769⟩,⟨⟨Z567,(R Z5509 u90 90),Z567,Z567⟩,⟨(R u38 Z1939 38),(R Z6699 u110 110),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z3092,(R Z7825 u118 118),Z3092,Z3092⟩,(R Z4545 u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z5713 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6922 u70 70) u83 83),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u63 Z3266 63),(R Z4866 u72 72)⟩,⟨⟨Z1355,(R Z5991 u68 68),Z1355,Z1355⟩,⟨(R u38 Z2368 38),(R Z7123 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3536,Z5017⟩⟩,⟨⟨⟨(R Z377 u24 24),(R (R Z5423 u87 87) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1820,(R Z6494 u94 94),Z1820,Z1820⟩,⟨Z2912,(R Z7690 u94 94),Z2912,Z2912⟩,Z3847⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z5537 u90 90) u96 96),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z2009,(R (R (R Z6728 u68 68) u70 70) u116 116),Z2009,Z2009⟩,(R u63 Z3128 63),(R Z4746 u72 72)⟩,⟨⟨(R u15 Z761 15),(R (R Z5751 u96 96) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2249,(R (R Z6975 u70 70) u92 92),Z2249,Z2249⟩,Z3320,(R Z4906 u87 87)⟩,⟨⟨Z1410,(R (R Z6054 u70 70) u92 92),Z1410,Z1410⟩,⟨(R Z2502 u110 110),(R Z7172 u118 118),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3617,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5107 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1507,(R (R Z6096 u70 70) u118 118),Z1507,Z1507⟩,⟨(R u49 Z2547 49),(R (R Z7627 u110 110) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3682⟩,⟨⟨Z471,(R (R Z5456 u87 87) u96 96),Z471,Z471⟩,⟨Z1845,(R Z6596 u118 118),Z1845,Z1845⟩,⟨(R Z2990 u42 42),(R (R (R Z7728 u94 94) u110 110) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3885⟩,⟨⟨Z671,(R Z5582 u90 90),Z671,Z671⟩,⟨Z2047,(R (R (R Z6837 u68 68) u94 94) u118 118),Z2047,Z2047⟩,(R (R Z3224 u110 110) u118 118),(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R Z1153 u24 24),(R Z5829 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2280 106),(R Z7000 u70 70),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3413,(R Z4967 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5142 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1631 u24 24),(R (R Z6234 u83 83) u85 85),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2705 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3735⟩,⟨⟨(R u15 Z524 15),(R (R Z5496 u87 87) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u38 Z1926 38),(R Z6667 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z3051 127),(R (R Z7764 u110 110) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4365 u87 87)⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z5648,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R u106 Z2112 106),(R (R Z6885 u70 70) u83 83),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3250 127),(R Z4834 u72 72)⟩,⟨⟨Z1295,Z5865,Z1295,Z1295⟩,⟨(R Z2344 u110 110),(R (R Z7035 u70 70) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3464,Z5000⟩⟩,⟨⟨⟨Z300,Z5183,Z300,Z300⟩,⟨Z1788,(R Z6442 u118 118),Z1788,Z1788⟩,⟨(R u63 Z2826 63),(R Z7677 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3797⟩,⟨⟨Z580,(R (R Z5518 u90 90) u120 120),Z580,Z580⟩,⟨(R u38 Z1943 38),(R (R Z6704 u116 116) u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3097,(R (R Z7830 u116 116) u118 118),Z3097,Z3097⟩,(R Z4577 u120 120)⟩,⟨⟨(R u79 Z746 79),(R Z5727 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2211,(R (R Z6931 u70 70) u83 83),Z2211,Z2211⟩,(R u63 Z3270 63),(R Z4881 u72 72)⟩,⟨⟨(R (R Z1388 u83 83) u92 92),(R Z6011 u68 68),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7129,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3543,Z5031⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5429 u87 87) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1824,Z6543,Z1824,Z1824⟩,⟨(R u49 Z2930 49),(R (R Z7695 u94 94) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩,⟨⟨(R u15 Z619 15),(R (R Z5541 u90 90) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2024,(R Z6747 u68 68),Z2024,Z2024⟩,(R u127 Z3162 127),(R Z4750 u72 72)⟩,⟨⟨(R u15 Z765 15),(R Z5776 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2259,(R (R (R Z6979 u70 70) u92 92) u116 116),Z2259,Z2259⟩,Z3326,Z4911⟩,⟨⟨Z1452,(R Z6064 u70 70),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3632,(R (R Z5088 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5094 u87 87),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1467,(R Z6079 u70 70),Z1467,Z1467⟩,⟨(R u49 Z2519 49),(R (R Z7567 u92 92) u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3642⟩,⟨⟨(R u1 Z426 1),(R Z5441 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1829,(R Z6559 u116 116),Z1829,Z1829⟩,⟨(R u113 Z2947 113),(R Z7713 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩,⟨⟨(R u15 Z634 15),(R Z5550 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z2033 38),(R (R Z6822 u68 68) u92 92),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3177,(R Z4764 u72 72)⟩,⟨⟨(R u79 Z788 79),Z5781,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2264 u42 42),(R (R Z6985 u70 70) u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3355,Z4920⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5114 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1519,(R Z6123 u92 92),Z1519,Z1519⟩,⟨(R u113 Z2632 113),(R (R Z7636 u92 92) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3699⟩,⟨⟨(R Z484 u42 42),(R (R Z5462 u87 87) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z6616 u110 110),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z3018,(R Z7738 u116 116),Z3018,Z3018⟩,Z4115⟩,⟨⟨Z690,(R Z5587 u96 96),Z690,Z690⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R Z6846 u68 68) u118 118),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z4815 u72 72) u90 90) u96 96)⟩,⟨⟨Z1259,(R Z5835 u120 120),Z1259,Z1259⟩,⟨Z2285,(R Z7016 u70 70),Z2285,Z2285⟩,Z3434,(R Z4975 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5147 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6255 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7659 u92 92),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3760⟩,⟨⟨(R u79 Z545 79),(R Z5502 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u38 Z1932 38),(R Z6684 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z3063 127),Z7790,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4407 u90 90)⟩,⟨⟨(R u15 Z728 15),(R Z5659 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z2171 106),(R Z6893 u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3255 127),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z1307,(R Z5872 u120 120),Z1307,Z1307⟩,⟨Z2352,(R Z7111 u92 92),Z2352,Z2352⟩,Z3501,(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),(R Z5190 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1800,(R Z6468 u92 92),Z1800,Z1800⟩,⟨Z2871,(R (R (R Z7683 u92 92) u110 110) u118 118),Z2871,Z2871⟩,Z3828⟩,⟨⟨Z589,(R Z5528 u90 90),Z589,Z589⟩,⟨(R u38 Z1950 38),(R (R Z6713 u68 68) u70 70),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7845 u110 110),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,(R Z4733 u72 72)⟩,⟨⟨(R u79 Z751 79),(R Z5743 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2237,(R (R Z6945 u70 70) u85 85),Z2237,Z2237⟩,(R u127 Z3291 127),(R (R Z4895 u72 72) u120 120)⟩,⟨⟨Z1397,(R Z6027 u68 68),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7153,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3581,(R Z5044 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5099 u87 87) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1496 u94 94),(R (R Z6087 u70 70) u110 110),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z7584 u94 94) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3651⟩,⟨⟨(R u65 Z440 65),(R Z5446 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1833,Z6567,Z1833,Z1833⟩,⟨Z2965,(R Z7717 u94 94),Z2965,Z2965⟩,Z3877⟩,⟨⟨(R u79 Z647 79),(R Z5565 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2040,(R (R Z6828 u68 68) u92 92),Z2040,Z2040⟩,Z3196,(R (R (R Z4799 u72 72) u87 87) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5785,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2271 106),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3393,(R (R Z4955 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5128,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6143,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,(R (R (R Z7640 u92 92) u94 94) u116 116),Z2664,Z2664⟩,Z3719⟩,⟨⟨(R u106 Z498 106),(R (R Z5470 u87 87) u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1897,(R Z6640 u110 110),Z1897,Z1897⟩,⟨(R u63 Z3030 63),(R Z7746 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4183⟩,⟨⟨Z694,(R Z5606 u96 96),Z694,Z694⟩,⟨Z2095,(R (R Z6854 u68 68) u118 118),Z2095,Z2095⟩,(R u63 Z3239 63),(R (R Z4821 u72 72) u90 90)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z5857 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2293,(R (R Z7020 u70 70) u118 118),Z2293,Z2293⟩,Z3451,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5155,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1712,(R Z6290 u83 83),Z1712,Z1712⟩,⟨(R u38 Z2765 38),(R Z7668 u92 92),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3764⟩,⟨⟨(R u79 Z556 79),(R (R Z5506 u87 87) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1936 38),(R (R Z6692 u110 110) u116 116),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3086,(R Z7817 u118 118),Z3086,Z3086⟩,(R Z4419 u90 90)⟩,⟨⟨(R u15 Z735 15),Z5671,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z2178 106),(R (R Z6919 u70 70) u83 83),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3259 127),(R Z4863 u72 72)⟩,⟨⟨Z1349,(R Z5959 u68 68),Z1349,Z1349⟩,⟨(R u38 Z2362 38),(R Z7118 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3521,(R Z5011 u96 96)⟩⟩,⟨⟨⟨(R Z374 u24 24),(R (R Z5419 u87 87) u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1815,(R (R Z6486 u92 92) u118 118),Z1815,Z1815⟩,⟨(R Z2883 u24 24),(R (R Z7687 u92 92) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3832⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5532 u90 90) u96 96),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z2002,(R (R Z6722 u68 68) u70 70),Z2002,Z2002⟩,⟨(R u63 Z3125 63),(R (R Z7850 u110 110) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u79 Z757 79),(R Z5748 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2242,(R (R Z6972 u70 70) u92 92),Z2242,Z2242⟩,Z3317,(R Z4900 u72 72)⟩,⟨⟨Z1404,(R (R Z6038 u70 70) u83 83),Z1404,Z1404⟩,⟨Z2478,Z7166,Z2478,Z2478⟩,Z3614,Z5049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z5103 u90 90),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1503,(R (R Z6092 u70 70) u116 116),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z7614 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3675⟩,⟨⟨Z459,(R Z5452 u87 87),Z459,Z459⟩,⟨Z1837,(R Z6587 u110 110),Z1837,Z1837⟩,⟨Z2987,(R (R Z7725 u94 94) u118 118),Z2987,Z2987⟩,Z3881⟩,⟨⟨(R u79 Z658 79),(R (R Z5578 u90 90) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z2044 38),(R (R Z6834 u68 68) u94 94),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3200,(R (R Z4803 u72 72) u87 87)⟩,⟨⟨(R Z941 u20 20),Z5824,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2275,(R (R Z6997 u70 70) u110 110),Z2275,Z2275⟩,Z3399,(R Z4964 u87 87)⟩⟩,⟨⟨⟨Z154,Z5136,Z154,Z154⟩,⟨(R Z1628 u24 24),(R Z6159 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2672 u20 20),(R Z7644 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3725⟩,⟨⟨(R u15 Z517 15),(R Z5486 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1919 u102 102),Z6655,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3045 127),(R Z7752 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4347 u87 87)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5616,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z2105 u42 42),(R (R Z6875 u68 68) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3247 63),(R (R Z4825 u72 72) u90 90)⟩,⟨⟨Z1291,Z5862,Z1291,Z1291⟩,⟨Z2338,(R (R (R Z7031 u70 70) u110 110) u116 116),Z2338,Z2338⟩,Z3456,Z4989⟩⟩,⟨⟨⟨Z258,Z5168,Z258,Z258⟩,⟨Z1770,(R (R Z6342 u85 85) u118 118),Z1770,Z1770⟩,⟨(R u63 Z2814 63),(R Z7672 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨Z573,(R (R Z5510 u90 90) u96 96),Z573,Z573⟩,⟨(R u38 Z1940 38),(R Z6700 u110 110),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3093,Z7826,Z3093,Z3093⟩,(R Z4547 u96 96)⟩,⟨⟨(R u79 Z743 79),(R (R Z5714 u96 96) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6925 u70 70) u83 83),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u63 Z3267 63),(R Z4867 u72 72)⟩,⟨⟨Z1356,(R Z5995 u68 68),Z1356,Z1356⟩,⟨Z2401,(R (R Z7124 u94 94) u110 110),Z2401,Z2401⟩,Z3539,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R Z378 u24 24),(R (R Z5425 u87 87) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1821,(R (R Z6526 u94 94) u118 118),Z1821,Z1821⟩,⟨(R u49 Z2920 49),(R Z7692 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z5538 u90 90) u96 96),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z2010,(R (R Z6737 u68 68) u94 94),Z2010,Z2010⟩,(R u63 Z3140 63),(R Z4747 u72 72)⟩,⟨⟨(R u15 Z762 15),(R Z5752 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2250,(R (R Z6976 u70 70) u92 92),Z2250,Z2250⟩,Z3321,(R Z4907 u90 90)⟩,⟨⟨Z1413,(R (R Z6058 u70 70) u94 94),Z1413,Z1413⟩,⟨(R Z2503 u110 110),(R (R Z7330 u83 83) u118 118),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3618,(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5109 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1510,(R Z6098 u70 70),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z7629 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3684⟩,⟨⟨Z476,(R (R Z5458 u87 87) u96 96),Z476,Z476⟩,⟨Z1846,Z6599,Z1846,Z1846⟩,⟨(R Z2991 u42 42),(R (R (R Z7730 u94 94) u116 116) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3886⟩,⟨⟨Z676,(R Z5583 u90 90),Z676,Z676⟩,⟨Z2048,(R Z6839 u68 68),Z2048,Z2048⟩,(R (R Z3225 u94 94) u118 118),(R (R Z4811 u72 72) u87 87)⟩,⟨⟨(R Z1154 u24 24),Z5830,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2281 106),(R (R Z7006 u70 70) u116 116),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3417,(R (R Z4968 u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5143 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6242 u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7650 u92 92) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩,⟨⟨(R u15 Z531 15),(R Z5497 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z1928 38),(R Z6668 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z3056 127),(R (R Z7766 u116 116) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4367 u87 87)⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R Z5650 u120 120),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z2135,(R (R Z6886 u70 70) u85 85),Z2135,Z2135⟩,(R u127 Z3251 127),(R (R Z4835 u72 72) u120 120)⟩,⟨⟨Z1298,(R Z5866 u120 120),Z1298,Z1298⟩,⟨(R Z2345 u110 110),(R (R Z7036 u70 70) u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3465,Z5001⟩⟩,⟨⟨⟨(R u15 Z302 15),Z5186,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1789,(R Z6444 u118 118),Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R (R Z7678 u92 92) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩,⟨⟨Z581,(R Z5519 u90 90),Z581,Z581⟩,⟨(R u38 Z1944 38),(R Z6707 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3109,(R Z7831 u116 116),Z3109,Z3109⟩,(R Z4579 u120 120)⟩,⟨⟨(R u79 Z747 79),(R Z5730 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2212,(R (R Z6936 u70 70) u85 85),Z2212,Z2212⟩,(R u63 Z3271 63),(R Z4889 u72 72)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R (R Z6016 u68 68) u110 110),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7135 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3553,Z5032⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z5430 u87 87) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1825,Z6546,Z1825,Z1825⟩,⟨(R u49 Z2932 49),(R Z7700 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3862⟩,⟨⟨(R u15 Z620 15),(R Z5545 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2027,(R (R Z6814 u68 68) u110 110),Z2027,Z2027⟩,(R u127 Z3163 127),(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R u15 Z766 15),Z5777,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2260,(R (R (R Z6980 u70 70) u92 92) u118 118),Z2260,Z2260⟩,Z3327,Z4913⟩,⟨⟨Z1455,(R Z6067 u70 70),Z1455,Z1455⟩,⟨(R u49 Z2510 49),(R (R Z7343 u83 83) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3633,(R Z5089 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18977 ok18977)
