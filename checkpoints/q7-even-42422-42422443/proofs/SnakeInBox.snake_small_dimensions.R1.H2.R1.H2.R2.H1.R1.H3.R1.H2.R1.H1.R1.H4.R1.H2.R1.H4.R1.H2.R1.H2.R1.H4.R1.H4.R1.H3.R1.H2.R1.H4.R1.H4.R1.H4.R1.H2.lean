import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s14215 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135019264605519936) (lf 90119) (lf 90119)) (lf 1035941177349128326) (lf 16980599029) (lf 1008923977362178134)) (node (node (lf 1220629) (lf 81371108990996) (lf 1220629) (lf 1220629)) (lf 7584096337) (lf 3490079) (lf 138546787516432)) (node (node (lf 1319067) (lf 107756703023112) (lf 1319067) (lf 1319067)) (lf 15101173917) (lf 3228003) (lf 85769423536156)) (node (node (lf 93696104730988573316399126) (lf 81369766494228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16040943823) (lf 85766202220572) (lf 1117004865827602478))) (node (node (node (lf 2617319431) (lf 963883577471844430) (lf 2617319431) (lf 2617319431)) (lf 7047094281) (lf 2056383) (lf 981868287690473488)) (node (node (lf 10268893319) (lf 882803389875388466) (lf 10268893319) (lf 10268893319)) (lf 8929206034056095482002) (lf 3162419) (lf 1134990677302951960)) (node (node (lf 4362346521) (lf 107756703416328) (lf 4362346521) (lf 4362346521)) (lf 12987084341976450662480) (lf 3309941) (lf 8264979100320919928860)) (node (node (lf 33539064487979) (lf 936856480001851448) (lf 33539064487979) (lf 33539064487979)) (lf 16309182643) (lf 7516741678) (lf 1135007169977434164))) (node (node (node (lf 13624270987) (lf 6376062984) (lf 13624270987) (lf 13624270987)) (lf 44535388872717) (lf 17249018081) (lf 112155286683664)) (node (node (lf 87971199107220) (lf 107759119622212) (lf 87971199107220) (lf 87971199107220)) (lf 999917328870719638) (lf 3227973) (lf 7527109335172172431384)) (node (node (lf 10994736874783047434250) (lf 114356457701384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7047258181) (lf 3506559) (lf 9150593952646429409308)) (node (node (lf 68723570860061) (lf 114356189265980) (lf 68723570860061) (lf 68723570860061)) (lf 16712130803) (lf 1008913531129298998) (lf 1117004865827602484))) (node (node (node (lf 10035389073414974177288) (lf 115455096930316) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 8781650092016033906830) (lf 3375377) (lf 123151745286160)) (node (node (lf 14698373275) (lf 122609505992784) (lf 14698373275) (lf 14698373275)) (lf 14698569931) (lf 3277139) (lf 8265105198911463276568)) (node (node (lf 31339638579221) (lf 909835981346619404) (lf 31339638579221) (lf 31339638579221)) (lf 8255283307) (lf 918817891967852568) (lf 102258876825646)) (node (node (lf 11806492703664705568800) (lf 107759388131396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 140754200477940) (lf 136347495456832) (lf 1116992771199598646)))) (node (node (node (node (lf 1204359) (lf 1135030259721961536) (lf 1204359) (lf 1204359)) (lf 4765294601) (lf 1056863) (lf 1008926176385433690)) (node (node (lf 10182836931262867980292) (lf 12818284582) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 123709085573325) (lf 3227943) (lf 702645109048705048)) (node (node (lf 1826977) (lf 81367618715656) (lf 1826977) (lf 1826977)) (lf 2072733) (lf 3244397) (lf 837755296490618908)) (node (node (lf 35737953558581) (lf 81369766526996) (lf 35737953558581) (lf 35737953558581)) (lf 13577380161132323242064) (lf 918820090991370268) (lf 123152819290158))) (node (node (node (lf 13355901063) (lf 1008923971792142422) (lf 13355901063) (lf 13355901063)) (lf 99739700883462732043010058) (lf 9445859000902036996286) (lf 1134990677302771728)) (node (node (lf 12282159239) (lf 107758515421240) (lf 12282159239) (lf 12282159239)) (lf 2007237) (lf 3178809) (lf 918817891967991832)) (node (node (lf 6510092321) (lf 891820483057057800) (lf 6510092321) (lf 6510092321)) (lf 17248821457) (lf 3539321) (lf 1008892084880932892)) (node (node (lf 67623924949035) (lf 108858631045176) (lf 67623924949035) (lf 67623924949035)) (lf 13724918087124272316468) (lf 4496818228) (lf 102262098051124))) (node (node (node (lf 42332338626571) (lf 7248535560) (lf 42332338626571) (lf 42332338626571)) (lf 114912724082885) (lf 3219847) (lf 138546786975760)) (node (node (lf 10738671766) (lf 108858027212870) (lf 10738671766) (lf 10738671766)) (lf 6510288983) (lf 3211591) (lf 963853888912883736)) (node (node (lf 11142328850567594819598) (lf 134148204068872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892455) (lf 13086752784) (lf 100059182432302)) (node (node (lf 68723570810909) (lf 891820484265033796) (lf 68723570810909) (lf 68723570810909)) (lf 16577880247) (lf 107214866481210) (lf 1135024762163740724))) (node (node (node (lf 1204243) (lf 12818677772) (lf 1204243) (lf 1204243)) (lf 6510223439) (lf 3522833) (lf 981896874993221648)) (node (node (lf 10477894764999764770828) (lf 122609640210514) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224371956382669815962) (lf 3359067) (lf 1008889886931681304)) (node (node (lf 33538930286613) (lf 111057654333452) (lf 33538930286613) (lf 33538930286613)) (lf 16040943819) (lf 963877532842246168) (lf 1116994970222805038)) (node (node (lf 680003) (lf 945866979670638666) (lf 680003) (lf 680003)) (lf 2056315) (lf 138551552344128) (lf 9298276005921082507318)))) (node (node (node (node (lf 1597587) (lf 7896134317226884448332) (lf 1597587) (lf 1597587)) (lf 5973352517) (lf 974959) (lf 136352529055856)) (node (node (lf 1237015) (lf 12818677798) (lf 1237015) (lf 1237015)) (lf 15034097868) (lf 3195179) (lf 9150287705672744402968)) (node (node (lf 1564823) (lf 4026990600) (lf 1564823) (lf 1564823)) (lf 778331) (lf 3408241) (lf 85769423585308)) (node (node (lf 66524816023607) (lf 1098959680724336660) (lf 66524816023607) (lf 66524816023607)) (lf 7852679251) (lf 1116999920441557020) (lf 138546787516462))) (node (node (node (lf 13745036271621) (lf 1117015860944175200) (lf 13745036271621) (lf 13745036271621)) (lf 8634058124478226456770) (lf 8658067521) (lf 918820090991050768)) (node (node (lf 31337759285257) (lf 12818513980) (lf 31337759285257) (lf 31337759285257)) (lf 134154513055892) (lf 3375425) (lf 1134990677303001112)) (node (node (lf 319523) (lf 107759119400968) (lf 319523) (lf 319523)) (lf 106994141370981130044981282) (lf 3391869) (lf 8043699236229295472668)) (node (node (lf 137451705688242) (lf 891820483057057852) (lf 137451705688242) (lf 137451705688242)) (lf 138555110105330) (lf 136347495333923) (lf 113254932676660))) (node (node (node (lf 9887797112474035109892) (lf 81370235961356) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1695823) (lf 3326211) (lf 119852807651344)) (node (node (lf 3959660571) (lf 945866978798223434) (lf 3959660571) (lf 3959660571)) (lf 5973401625) (lf 3293515) (lf 1116976278525181976)) (node (node (lf 92487031319405306755432466) (lf 114354578489356) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6912794663) (lf 878287699444989976) (lf 117653515960366)) (node (node (lf 516155) (lf 909834882774548548) (lf 516155) (lf 516155)) (lf 66528440295481) (lf 112155286831139) (lf 1117015860944044084))) (node (node (node (lf 10134659219) (lf 882810540257738772) (lf 10134659219) (lf 10134659219)) (lf 53331750412305) (lf 3424537) (lf 1008919572671741968)) (node (node (lf 270363) (lf 7248535640) (lf 270363) (lf 270363)) (lf 1794253) (lf 3375457) (lf 1134990677303492632)) (node (node (lf 1499191) (lf 1098992666072973324) (lf 1499191) (lf 1499191)) (lf 68727060930637) (lf 1116976278524944408) (lf 119852807749678)) (node (node (lf 1728707) (lf 114356457766992) (lf 1728707) (lf 1728707)) (lf 16980598971) (lf 1008918479804039244) (lf 1116994970222854202)))) (node (node (node (node (lf 1409392645) (lf 9298140910026889052236) (lf 1409392645) (lf 1409392645)) (lf 5973254153) (lf 2105591) (lf 83566373568528)) (node (node (lf 5838675991) (lf 107758515421226) (lf 5838675991) (lf 5838675991)) (lf 12470512453668972421186) (lf 3326251) (lf 918817891967942680)) (node (node (lf 2214830097) (lf 5906038792) (lf 2214830097) (lf 2214830097)) (lf 1827035) (lf 3506545) (lf 7527091322972686172188)) (node (node (lf 66524279119897) (lf 9002920932959310135346) (lf 66524279119897) (lf 66524279119897)) (lf 16577880275) (lf 13086752814) (lf 918834384642424884))) (node (node (node (lf 5033271307) (lf 12818104328) (lf 5033271307) (lf 5033271307)) (lf 59928551710789) (lf 8657969249) (lf 1134992876326060048)) (node (node (lf 84626873552489231146975240) (lf 945863686705791044) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 65426781003799) (lf 3506497) (lf 819738702581776408)) (node (node (lf 56628003266567) (lf 108858631045128) (lf 56628003266567) (lf 56628003266567)) (lf 1925315) (lf 3539325) (lf 9298077833243826683932)) (node (node (lf 35738222026781) (lf 909835981346619452) (lf 35738222026781) (lf 35738222026781)) (lf 7986896951) (lf 138551552344116) (lf 136347495432244))) (node (node (node (lf 3154239499) (lf 107764957872140) (lf 3154239499) (lf 3154239499)) (lf 131405666967755) (lf 3178765) (lf 138546787024912)) (node (node (lf 6107389979) (lf 945870277333106768) (lf 6107389979) (lf 6107389979)) (lf 8120901657) (lf 3490127) (lf 9150503878454858579992)) (node (node (lf 133053390700723) (lf 936856480001851404) (lf 133053390700723) (lf 133053390700723)) (lf 66528037642341) (lf 878304192119652376) (lf 138546787024942)) (node (node (lf 1564855) (lf 945863681135755332) (lf 1564855) (lf 1564855)) (lf 113643749955258445950812216) (lf 119859854393408) (lf 1135043453861691444))) (node (node (node (lf 14161207443) (lf 936830092729516052) (lf 14161207443) (lf 14161207443)) (lf 5436448785) (lf 3522845) (lf 1008926169741606928)) (node (node (lf 221199) (lf 14966161512) (lf 221199) (lf 221199)) (lf 1843405) (lf 3490145) (lf 85766202310684)) (node (node (lf 65424767508503) (lf 81367887446036) (lf 65424767508503) (lf 65424767508503)) (lf 7584211023) (lf 85765396914204) (lf 138546787123246)) (node (lf 1630279) (lf 14020102025499227619436) (lf 963883583041880142) (lf 981896874993221696))))) (node (node (node (node (node (lf 155659) (lf 1117010363385823296) (lf 155659) (lf 155659)) (lf 1035945575395639430) (lf 17249050869) (lf 117660831318102)) (node (node (lf 29139004465171) (lf 12818137126) (lf 29139004465171) (lf 29139004465171)) (lf 6510223377) (lf 3522847) (lf 702645107840745496)) (node (node (lf 1319063) (lf 111055640559624) (lf 1319063) (lf 1319063)) (lf 16980385949) (lf 3309923) (lf 1116978477548290076)) (node (node (lf 135252682399922) (lf 81370840236052) (lf 135252682399922) (lf 135252682399922)) (lf 16040911055) (lf 85766403784732) (lf 1135019264605519918))) (node (node (node (lf 2617368583) (lf 8265123242996786741326) (lf 2617368583) (lf 2617368583)) (lf 7047159817) (lf 2023663) (lf 1008889885857349648)) (node (node (lf 12282175639) (lf 105015306551346) (lf 12282175639) (lf 12282175639)) (lf 1728709) (lf 3359031) (lf 819738698689445912)) (node (node (lf 6509830169) (lf 114354578489352) (lf 6509830169) (lf 6509830169)) (lf 12987084341976450662432) (lf 3252619) (lf 9150422815860589019164)) (node (node (lf 33539064422427) (lf 107758045659192) (lf 33539064422427) (lf 33539064422427)) (lf 2007157) (lf 136352529055790) (lf 102258876825652))) (node (node (node (lf 13624369291) (lf 12818645000) (lf 13624369291) (lf 13624369291)) (lf 59928820162573) (lf 3162371) (lf 123151745138704)) (node (node (lf 87971199107220) (lf 122608700686404) (lf 87971199107220) (lf 87971199107220)) (lf 1108007568553951382) (lf 3260741) (lf 9150422813661565763608)) (node (node (lf 10994736881380117200906) (lf 1098992666072973320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7852630117) (lf 3539327) (lf 9298167905236374257692)) (node (node (lf 35738221977629) (lf 114356457701436) (lf 35738221977629) (lf 35738221977629)) (lf 16712130791) (lf 107214598438966) (lf 1135019264605519924))) (node (node (node (lf 10035389081661512728588) (lf 12818513932) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1712209) (lf 3440913) (lf 7516717072)) (node (node (lf 1286173) (lf 114356457824336) (lf 1286173) (lf 1286173)) (lf 16846119115) (lf 3342675) (lf 9150548914451132366872)) (node (node (lf 33538661834773) (lf 108858899480588) (lf 33538661834773) (lf 33538661834773)) (lf 7315742795) (lf 918817891968114712) (lf 918836583665713198)) (node (node (lf 565315) (lf 1098986069003403332) (lf 565315) (lf 565315)) (lf 16712122612) (lf 136352529055808) (lf 1135007169977516086)))) (node (node (node (node (lf 1597575) (lf 136347495825472) (lf 1597575) (lf 1597575)) (lf 7047159879) (lf 1007735) (lf 1117012567442522202)) (node (node (lf 10268876947) (lf 107764957872166) (lf 10268876947) (lf 10268876947)) (lf 123159329751244) (lf 3309863) (lf 7526974227183351070744)) (node (node (lf 1269911) (lf 81367887151112) (lf 1269911) (lf 1269911)) (lf 16980222109) (lf 3342701) (lf 85766202359836)) (node (node (lf 31339772813337) (lf 81370840268820) (lf 31339772813337) (lf 31339772813337)) (lf 13577380161132323209296) (lf 918841536836894748) (lf 1117015860944044078))) (node (node (node (lf 108861718642823) (lf 9150593984532266614870) (lf 108861718642823) (lf 108861718642823)) (lf 99740291179273090748661770) (lf 8658067577) (lf 85764994203664)) (node (node (lf 14429905047) (lf 107764957872188) (lf 14429905047) (lf 14429905047)) (lf 1613973) (lf 3359035) (lf 1008889885857579032)) (node (node (lf 10805813401) (lf 909834881834975240) (lf 10805813401) (lf 10805813401)) (lf 15101206689) (lf 3187075) (lf 85769423683612)) (node (node (lf 94905178124558541550665754) (lf 114355115524152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13724936101522781798452) (lf 112163272884276) (lf 1116994970222805044))) (node (node (node (lf 15944059559941) (lf 134148203995144) (lf 15944059559941) (lf 15944059559941)) (lf 14027432139) (lf 3285391) (lf 100059182432272)) (node (node (lf 10738671764) (lf 122608834904134) (lf 10738671764) (lf 10738671764)) (lf 66526963769431) (lf 3162443) (lf 981868287690801176)) (node (node (lf 1466419) (lf 936830091722391564) (lf 1466419) (lf 1466419)) (lf 7047274535) (lf 112163272884240) (lf 102258474123310)) (node (node (lf 11658900734477227950108) (lf 891820485338775620) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16577781943) (lf 963877535123947578) (lf 119854284357684))) (node (node (node (lf 3422724115) (lf 7248535564) (lf 3422724115) (lf 3422724115)) (lf 7583965263) (lf 3178773) (lf 1008918473160097808)) (node (node (lf 10478020867438799962132) (lf 6980100184) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1843419) (lf 3391835) (lf 9150593950447406153752)) (node (node (lf 64325524332597) (lf 945870276460675084) (lf 64325524332597) (lf 64325524332597)) (lf 16846250187) (lf 981891931351760920) (lf 1135009369000722478)) (node (node (lf 1614019) (lf 111057922883658) (lf 1614019) (lf 1614019)) (lf 8389615707) (lf 927853686511222860) (lf 918836583665762362)))) (node (node (node (node (lf 106662426919046) (lf 8043708269816829296716) (lf 106662426919046) (lf 106662426919046)) (lf 7047094341) (lf 909407) (lf 1135043458626453624)) (node (node (lf 1677910035) (lf 134153237332006) (lf 1677910035) (lf 1677910035)) (lf 1728595) (lf 3244331) (lf 9297861658262689251352)) (node (node (lf 1826967) (lf 107756703383560) (lf 1826967) (lf 1826967)) (lf 778327) (lf 3441009) (lf 1116978477548339228)) (node (node (lf 66524279136281) (lf 97860561862706) (lf 66524279136281) (lf 66524279136281)) (lf 7852679219) (lf 1135014318951071772) (lf 1135043453861691438))) (node (node (node (lf 1140924421) (lf 1135030259722092640) (lf 1140924421) (lf 1140924421)) (lf 8043708269824413548682) (lf 8658034801) (lf 1008892084880637968)) (node (node (lf 48929945329673) (lf 891820484734795844) (lf 48929945329673) (lf 48929945329673)) (lf 1761367) (lf 3408193) (lf 819738699360550936)) (node (node (lf 352291) (lf 107759387836424) (lf 352291) (lf 352291)) (lf 1990887) (lf 3416479) (lf 8265060165114212745244)) (node (node (lf 1126004372998078618) (lf 945863679390810172) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2023543) (lf 136347495456820) (lf 119852807749684))) (node (node (node (lf 1171471) (lf 12818104332) (lf 1171471) (lf 1171471)) (lf 100949364644900102929465358) (lf 3350935) (lf 123151745187856)) (node (node (lf 6107144219) (lf 111057050468426) (lf 6107144219) (lf 6107144219)) (lf 8120967257) (lf 3391821) (lf 1134990677303099416)) (node (node (lf 102816619585683) (lf 115454224334860) (lf 102816619585683) (lf 102816619585683)) (lf 16040911047) (lf 107212584632344) (lf 123151745187886)) (node (node (lf 516151) (lf 909834883848290372) (lf 516151) (lf 516151)) (lf 66528305946681) (lf 112155286855744) (lf 1135030259721961524))) (node (node (node (lf 10403094675) (lf 882786897200971796) (lf 10403094675) (lf 10403094675)) (lf 62127843434513) (lf 3490073) (lf 113257214492688)) (node (node (lf 270351) (lf 134153237332056) (lf 270351) (lf 270351)) (lf 2072795) (lf 3408225) (lf 9298275989428408090648)) (node (node (lf 31339772796967) (lf 115455969345548) (lf 31339772796967) (lf 31339772796967)) (lf 13429734148749317144652) (lf 1116976278525206552) (lf 123151745286190)) (node (node (lf 1613893) (lf 134148204068952) (lf 1613893) (lf 1613893)) (lf 16846119099) (lf 112163273179212) (lf 1135009369000771642)))) (node (node (node (node (lf 4630618117) (lf 1008918474234003532) (lf 4630618117) (lf 4630618117)) (lf 7046995977) (lf 2105567) (lf 819738698689216528)) (node (node (lf 3691175955) (lf 115461539381290) (lf 3691175955) (lf 3691175955)) (lf 12470404365078690807826) (lf 3359023) (lf 1008889885857529880)) (node (node (lf 4362346525) (lf 6979780616) (lf 4362346525) (lf 4362346525)) (lf 1827031) (lf 3539313) (lf 9297978754052024352796)) (node (node (lf 66524816023577) (lf 107756703416376) (lf 66524816023577) (lf 66524816023577)) (lf 16577880243) (lf 112163272884270) (lf 1008906378532012084))) (node (node (node (lf 2885804043) (lf 107764957872136) (lf 2885804043) (lf 2885804043)) (lf 42336231399437) (lf 8657969217) (lf 3490037776)) (node (node (lf 84628054144109948558278664) (lf 945863680263340100) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 103367511432038939215052822) (lf 3522881) (lf 9150404799263056248856)) (node (node (lf 10847144907794593103878) (lf 111057922768904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1990851) (lf 3359103) (lf 8043744272225569259548)) (node (node (lf 68723839311931) (lf 108858631045180) (lf 68723839311931) (lf 68723839311931)) (lf 7986798679) (lf 107214598045750) (lf 138546787123252))) (node (node (node (lf 3154239495) (lf 107758515421196) (lf 3154239495) (lf 3154239495)) (lf 114912858300559) (lf 3244301) (lf 100059853537296)) (node (node (lf 12550643867) (lf 114355585351760) (lf 12550643867) (lf 12550643867)) (lf 12765696389844703002698) (lf 3539279) (lf 9298077831044803428376)) (node (node (lf 133053122240658) (lf 945863679390810124) (lf 133053122240658) (lf 133053122240658)) (lf 7584161893) (lf 83567178965016) (lf 100059853537326)) (node (node (lf 11806492703664705601592) (lf 107759119564868) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 113643749955258445145505848) (lf 123158389325888) (lf 918834384642506806))) (node (node (node (lf 12013756563) (lf 105013293285396) (lf 12013756563) (lf 12013756563)) (lf 62128917192781) (lf 3359007) (lf 119854284357648)) (node (node (lf 188431) (lf 134148204068959) (lf 188431) (lf 188431)) (lf 2072801) (lf 3514795) (lf 918820090991198236)) (node (node (lf 30239992635415) (lf 882786895388934164) (lf 30239992635415) (lf 30239992635415)) (lf 7584210991) (lf 85766403686428) (lf 981896874993221678)) (node (lf 98531217821735768159698950) (lf 14020102025499227619388) (lf 1008919579315667022) (lf 1008918473160097856))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123152819290176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 5973270597) (lf 140754468946164) (lf 1117010368419266646)) (node (node (lf 29139004497941) (lf 105015306240038) (lf 29139004497941) (lf 29139004497941)) (lf 7583965201) (lf 3162407) (lf 702645108243398680)) (node (node (lf 1319055) (lf 114354578096136) (lf 1319055) (lf 1319055)) (lf 2072781) (lf 3342691) (lf 1134992876326207516)) (node (node (lf 1107989974220161174) (lf 891794094777925652) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 131407344877774) (lf 107212853215260) (lf 1008926169741606958))) (node (node (node (lf 4765048839) (lf 1008919573745631310) (lf 4765048839) (lf 4765048839)) (lf 50033081294923) (lf 2023647) (lf 83570400100368)) (node (node (lf 14429659287) (lf 122607492726834) (lf 14429659287) (lf 14429659287)) (lf 2007251) (lf 3424567) (lf 837753097467363352)) (node (node (lf 4362346513) (lf 5906071560) (lf 4362346513) (lf 4362346513)) (lf 12987084341976450596896) (lf 3424633) (lf 9297996768450533867548)) (node (node (lf 67624059232299) (lf 107759119401016) (lf 67624059232299) (lf 67624059232299)) (lf 68727597867061) (lf 107214866432052) (lf 918836583665713204))) (node (node (node (lf 111061010333835) (lf 6980100104) (lf 111061010333835) (lf 111061010333835)) (lf 59928551661581) (lf 3187075) (lf 7516569616)) (node (node (lf 87971199107220) (lf 1098986074036666436) (lf 87971199107220) (lf 87971199107220)) (lf 1108007568553853078) (lf 3293509) (lf 9297996766251510611992)) (node (node (lf 11142328850567594852390) (lf 6980042760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7315693637) (lf 107212584452112) (lf 1134992876326748188)) (node (node (lf 68723839311925) (lf 6980042812) (lf 68723839311925) (lf 68723839311925)) (lf 16712130775) (lf 1116999922186387510) (lf 1117005965339246644))) (node (node (node (lf 10035389081661512728584) (lf 6376062988) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 53331750412365) (lf 3457297) (lf 136347495432208)) (node (node (lf 33537051025429) (lf 115461539430482) (lf 33537051025429) (lf 33537051025429)) (lf 14698504347) (lf 3424599) (lf 8265123213309972791320)) (node (node (lf 64325524299827) (lf 945866977925742604) (lf 64325524299827) (lf 64325524299827)) (lf 7315742763) (lf 918841536568459288) (lf 1008908577555300398)) (node (node (lf 581699) (lf 909835983628353606) (lf 581699) (lf 581699)) (lf 17181909238) (lf 138546787123235) (lf 9150593966940080570422)))) (node (node (node (node (lf 1204363) (lf 138546787516480) (lf 1204363) (lf 1204363)) (lf 5973270537) (lf 1007727) (lf 1117015865977405536)) (node (node (lf 10537345173) (lf 107758515421222) (lf 10537345173) (lf 10537345173)) (lf 14027440332) (lf 3326247) (lf 8264843990133075312664)) (node (node (lf 1564827) (lf 1098959680723648520) (lf 1564827) (lf 1564827)) (lf 1135030266031079580) (lf 3285391) (lf 918820090991247388)) (node (node (lf 66524279136309) (lf 936830093601931284) (lf 66524279136309) (lf 66524279136309)) (lf 13577380161132188991568) (lf 963877533110681628) (lf 1135030259721961518))) (node (node (node (lf 13745036271623) (lf 1008926170815397978) (lf 13745036271623) (lf 13745036271623)) (lf 129206509478091) (lf 8658067569) (lf 85765396856848)) (node (node (lf 1253401) (lf 107758515421244) (lf 1253401) (lf 1253401)) (lf 2007189) (lf 3277117) (lf 83570400329752)) (node (node (lf 15100813469) (lf 936856480001851400) (lf 15100813469) (lf 15100813469)) (lf 1153045214564843680) (lf 3219847) (lf 1116978477548437532)) (node (node (lf 94905178124558541550600218) (lf 114356189265976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16980549875) (lf 117660831105076) (lf 1135009369000722484))) (node (node (node (lf 42332338626565) (lf 134155384815624) (lf 42332338626565) (lf 42332338626565)) (lf 13758980293) (lf 3293443) (lf 4295393296)) (node (node (lf 1269787) (lf 108858899685446) (lf 1269787) (lf 1269787)) (lf 53332287348761) (lf 3244363) (lf 1008889885857677336)) (node (node (lf 32439284441139) (lf 114354578456588) (lf 32439284441139) (lf 32439284441139)) (lf 7449927719) (lf 117660831105040) (lf 4295393326)) (node (node (lf 1564735) (lf 891820485607211076) (lf 1564735) (lf 1564735)) (lf 16577650871) (lf 1008913531397734458) (lf 1117012562409111604))) (node (node (node (lf 5570207763) (lf 134153237331980) (lf 5570207763) (lf 5570207763)) (lf 5436465169) (lf 3293461) (lf 112157702848528)) (node (node (lf 10478020867438799962124) (lf 14966128728) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 15101288653) (lf 3490139) (lf 9298167903037351002136)) (node (node (lf 64325255864341) (lf 114355115524108) (lf 64325255864341) (lf 64325255864341)) (lf 137454927306954) (lf 1008913529116033048) (lf 112155286831150)) (node (node (lf 1630403) (lf 111057923014730) (lf 1630403) (lf 1630403)) (lf 8389615675) (lf 963882483530252364) (lf 1008908577555349562)))) (node (node (node (node (lf 872488965) (lf 8265123241897275113548) (lf 872488965) (lf 872488965)) (lf 5436383241) (lf 115457138689183988937637950) (lf 702645106632753168)) (node (node (lf 1677910023) (lf 12818284586) (lf 1677910023) (lf 1677910023)) (lf 63228026216531) (lf 3260715) (lf 83566373748760)) (node (node (lf 8191210140627507527822) (lf 114354578456584) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 778319) (lf 3457393) (lf 1134992876326256668)) (node (node (lf 35737953542169) (lf 891810587452342322) (lf 35737953542169) (lf 35737953542169)) (lf 7986896947) (lf 107214597963822) (lf 837769590141796404))) (node (node (node (lf 1677860873) (lf 12818571352) (lf 1677860873) (lf 1677860873)) (lf 8634058123378647646346) (lf 8658034785) (lf 85769423388688)) (node (node (lf 48932092846101) (lf 909834883244310596) (lf 48932092846101) (lf 48932092846101)) (lf 48934106587207) (lf 3440961) (lf 7527091320773662916632)) (node (node (lf 417827) (lf 1098986069003108360) (lf 417827) (lf 417827)) (lf 1892547) (lf 3441021) (lf 918820093407363100)) (node (node (lf 137451705688218) (lf 107758045659196) (lf 137451705688218) (lf 137451705688218)) (lf 8121147479) (lf 138546787024931) (lf 123151745286196))) (node (node (node (lf 3154255887) (lf 12818251788) (lf 3154255887) (lf 3154255887)) (lf 100949364644900102929432590) (lf 3482023) (lf 7516618768)) (node (node (lf 3959644179) (lf 122609103339594) (lf 3959644179) (lf 3959644179)) (lf 6510288921) (lf 3359055) (lf 8265060162915189489688)) (node (node (lf 133603213631667) (lf 5906071564) (lf 133603213631667) (lf 133603213631667)) (lf 16577781959) (lf 107212584681496) (lf 7516618798)) (node (node (lf 516143) (lf 936856480538820676) (lf 516143) (lf 516143)) (lf 113643749955258445950943320) (lf 112163272884288) (lf 136347495825460))) (node (node (node (lf 12013707411) (lf 891794096455729172) (lf 12013707411) (lf 12013707411)) (lf 6510223437) (lf 3391773) (lf 1008923970718318608)) (node (node (lf 778273) (lf 134148203995224) (lf 778273) (lf 778273)) (lf 1794205) (lf 3440993) (lf 85765397004316)) (node (node (lf 31339772698647) (lf 7248478220) (lf 31339772698647) (lf 31339772698647)) (lf 13429788191944845590604) (lf 1116999920173121560) (lf 7516717102)) (node (lf 11953940561512599404548) (lf 2072701) (lf 1117004870861127756) (lf 9298167921729048674362)))) (node (node (node (node (lf 4630683653) (lf 1135019264605814860) (lf 4630683653) (lf 4630683653)) (lf 7047159889) (lf 2105535) (lf 83567178874896)) (node (node (lf 5838921751) (lf 12818513962) (lf 5838921751) (lf 5838921751)) (lf 12470512453668770955282) (lf 3506479) (lf 83570400280600)) (node (node (lf 6509830173) (lf 7248216072) (lf 6509830173) (lf 6509830173)) (lf 1827023) (lf 3178869) (lf 837755296893321244)) (node (node (lf 11511308765289750364184) (lf 5906071608) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 16846315731) (lf 117660831105070) (lf 100063074762804))) (node (node (node (lf 2885902347) (lf 107758515421192) (lf 2885902347) (lf 2885902347)) (lf 59928551710733) (lf 8657838145) (lf 102258474074128)) (node (node (lf 84628054252200188107210760) (lf 107758515585092) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 135804116164759) (lf 3547567) (lf 9297978751853001097240)) (node (node (lf 10847144912192639614982) (lf 114355115524104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 133056612319426) (lf 3383707) (lf 8265123215508996046876)) (node (node (lf 33539064504349) (lf 945866977925742652) (lf 33539064504349) (lf 33539064504349)) (lf 7986798647) (lf 918841538581725238) (lf 1008918473160097844))) (node (node (node (lf 5301985295) (lf 111057050353676) (lf 5301985295) (lf 5301985295)) (lf 131405666967695) (lf 3293453) (lf 1116992771199516688)) (node (node (lf 12550627475) (lf 122609505861712) (lf 12550627475) (lf 12550627475)) (lf 12765696389844703002650) (lf 3195219) (lf 8265069170114444247064)) (node (node (lf 1089973376620322962) (lf 107758045659148) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 8121098345) (lf 83567380529176) (lf 100063074762798)) (node (node (lf 96718788228421268288241696) (lf 107759388000324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140754200477940) (lf 13087146048) (lf 1008906378532094006))) (node (node (node (lf 14161240211) (lf 81370236518420) (lf 14161240211) (lf 14161240211)) (lf 53331750395921) (lf 3408159) (lf 123152819290128)) (node (node (lf 778255) (lf 134155384815720) (lf 778255) (lf 778255)) (lf 1843357) (lf 3539297) (lf 981870486713909276)) (node (node (lf 65424633258023) (lf 909808493555810324) (lf 65424633258023) (lf 65424633258023)) (lf 7449927727) (lf 107212853116956) (lf 1008918473160097838)) (node (lf 1035945575865442498) (lf 14020102025499227553852) (lf 1117005970372755534) (lf 112157702848576))))) (node (node (node (node (node (lf 1138823) (lf 1117015860944044096) (lf 1138823) (lf 1138823)) (lf 7047012421) (lf 1056879) (lf 1135024766928781398)) (node (node (lf 10182836929063844724740) (lf 12818251814) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 62128917192721) (lf 3211559) (lf 6715317487938654404632)) (node (node (lf 1564833) (lf 7247855624) (lf 1564833) (lf 1564833)) (lf 1679517) (lf 3178861) (lf 819740897712701468)) (node (node (lf 135252682399894) (lf 945837291111677972) (lf 135252682399894) (lf 135252682399894)) (lf 13577312605488510992464) (lf 918820090991108124) (lf 119854284357678))) (node (node (node (lf 13355835527) (lf 9298140915524447191126) (lf 13355835527) (lf 13355835527)) (lf 99740291233317385855918146) (lf 2023615) (lf 1116976278524854288)) (node (node (lf 12282159251) (lf 107764957872184) (lf 12282159251) (lf 12282159251)) (lf 1728661) (lf 3506487) (lf 83567179104280)) (node (node (lf 6509830161) (lf 6979813384) (lf 6509830161) (lf 6509830161)) (lf 106390194929471083827036192) (lf 3449251) (lf 918820090991345692)) (node (node (lf 32439015923739) (lf 108857557303352) (lf 32439015923739) (lf 32439015923739)) (lf 112434676557187077582389300) (lf 4295393315) (lf 1008908577555300404))) (node (node (node (lf 15944059559947) (lf 14966128648) (lf 15944059559947) (lf 15944059559947)) (lf 12249124497688531337228) (lf 3195139) (lf 136347495284752)) (node (node (lf 10268885140) (lf 945864779774967878) (lf 10268885140) (lf 10268885140)) (lf 9076798001593970114710) (lf 3342661) (lf 918817891968090136)) (node (node (lf 11142328850567594852366) (lf 134148203937800) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7852564549) (lf 107214597963792) (lf 9298275991627431346204)) (node (node (lf 68723839311901) (lf 7453376426261984362564) (lf 68723839311901) (lf 68723839311901)) (lf 16712130743) (lf 1135014320695902262) (lf 117655261069364))) (node (node (node (lf 10035389081661512712200) (lf 14966128652) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 44535523155985) (lf 3490065) (lf 138546787123216)) (node (node (lf 33537050976269) (lf 115455096979538) (lf 33537050976269) (lf 33537050976269)) (lf 120410684874907) (lf 3473751) (lf 9150566928849641881624)) (node (node (lf 64324987412501) (lf 111056580591628) (lf 64324987412501) (lf 64324987412501)) (lf 7181262891) (lf 927848735823216664) (lf 102262098051118)) (node (node (lf 614467) (lf 108858631192646) (lf 614467) (lf 614467)) (lf 17181909236) (lf 138546787147840) (lf 1116992771199991862)))) (node (node (node (node (lf 1597579) (lf 1135043453861691456) (lf 1597579) (lf 1597579)) (lf 7047012361) (lf 1007711) (lf 1135030264486920288)) (node (node (lf 85772108734610) (lf 14966128678) (lf 85772108734610) (lf 85772108734610)) (lf 15034097870) (lf 3162411) (lf 702645112269930520)) (node (node (lf 1237135) (lf 3758440456) (lf 1237135) (lf 1237135)) (lf 794719) (lf 3375473) (lf 1008892084880834588)) (node (node (lf 35737953558553) (lf 1098959680724205588) (lf 35737953558553) (lf 35737953558553)) (lf 1990771) (lf 1008913529384468508) (lf 136347495825454))) (node (node (node (lf 1140924423) (lf 9298167939321234718810) (lf 1140924423) (lf 1140924423)) (lf 113813212455051) (lf 8658067553) (lf 85766202163216)) (node (node (lf 31337759301641) (lf 111057050353724) (lf 31337759301641) (lf 31337759301641)) (lf 16443285653) (lf 3350935) (lf 1116976278525083672)) (node (node (lf 15100813465) (lf 107758045659144) (lf 15100813465) (lf 15100813465)) (lf 942187) (lf 3375485) (lf 1134992876326354972)) (node (node (lf 104466155454618) (lf 6980042808) (lf 104466155454618) (lf 104466155454618)) (lf 16980582645) (lf 123158389325876) (lf 112155286831156))) (node (node (node (lf 42333143965709) (lf 105013292728332) (lf 42333143965709) (lf 42333143965709)) (lf 14027432133) (lf 3318163) (lf 112155286732816)) (node (node (lf 1946378259) (lf 936859779543466058) (lf 1946378259) (lf 1946378259)) (lf 8120901719) (lf 3260747) (lf 83570400428056)) (node (node (lf 92487031301390908245950482) (lf 108856349261836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7986798631) (lf 136352529055760) (lf 112155286732846)) (node (node (lf 532543) (lf 7748542345840383574084) (lf 532543) (lf 532543)) (lf 2039929) (lf 1116999922454822970) (lf 123152819290164))) (node (node (node (lf 5570453523) (lf 105013292875796) (lf 5570453523) (lf 5570453523)) (lf 62128917192783) (lf 3326229) (lf 963883575726948368)) (node (node (lf 87971467575444) (lf 12818677848) (lf 87971467575444) (lf 87971467575444)) (lf 15101288605) (lf 3318163) (lf 1116976278525575192)) (node (node (lf 64325524299797) (lf 114356457701388) (lf 64325524299797) (lf 64325524299797)) (lf 62129722712141) (lf 107212585173016) (lf 117653516058670)) (node (node (lf 1663171) (lf 114356189331536) (lf 1663171) (lf 1663171)) (lf 8255135803) (lf 981896882039767116) (lf 102262098100282)))) (node (node (node (node (lf 1409359877) (lf 981896876469731404) (lf 1409359877) (lf 1409359877)) (lf 7047159877) (lf 2105595) (lf 83565970915344)) (node (node (lf 3691192343) (lf 107764957872170) (lf 3691192343) (lf 3691192343)) (lf 50033618214931) (lf 3309867) (lf 83567179055128)) (node (node (lf 2214830105) (lf 115454224302088) (lf 2214830105) (lf 2214830105)) (lf 1843423) (lf 3482023) (lf 819740898383806492)) (node (node (lf 66524816023605) (lf 945853783786094642) (lf 66524816023605) (lf 66524816023605)) (lf 16443662515) (lf 4496818222) (lf 100059853537332))) (node (node (node (lf 2885787659) (lf 6375440392) (lf 2885787659) (lf 2885787659)) (lf 1679437) (lf 8658034753) (lf 1116978477548142608)) (node (node (lf 48932092846089) (lf 936856481008582724) (lf 48932092846089) (lf 48932092846089)) (lf 65426915254355) (lf 3473729) (lf 8264961083723387158552)) (node (node (lf 56628540203047) (lf 108857557303304) (lf 56628540203047) (lf 56628540203047)) (lf 1990891) (lf 3506557) (lf 9150503880653881835548)) (node (node (lf 35738222026805) (lf 107759119401020) (lf 35738222026805) (lf 35738222026805)) (lf 8121147447) (lf 138546787147828) (lf 7516717108))) (node (node (node (lf 5301739535) (lf 12818284556) (lf 5301739535) (lf 5301739535)) (lf 114912858300615) (lf 3383707) (lf 136347495333904)) (node (node (lf 6107127827) (lf 111057922941002) (lf 6107127827) (lf 6107127827)) (lf 66526963769369) (lf 3457359) (lf 918817894384107544)) (node (node (lf 102266796662930) (lf 891820483057057804) (lf 102266796662930) (lf 102266796662930)) (lf 66528037642343) (lf 878301993096364056) (lf 136347495333934)) (node (node (lf 1564859) (lf 936856481612562500) (lf 1564859) (lf 1564859)) (lf 113643749955258445950943288) (lf 117660831105088) (lf 138546787516468))) (node (node (node (lf 12013723795) (lf 909808494965243924) (lf 12013723795) (lf 12013723795)) (lf 7583965261) (lf 3490077) (lf 117655261069328)) (node (node (lf 221207) (lf 7248609375) (lf 221207) (lf 221207)) (lf 16980336797) (lf 3473761) (lf 837755296490569756)) (node (node (lf 65424767508519) (lf 7248609292) (lf 65424767508519) (lf 65424767508519)) (lf 7584211047) (lf 1135014318682636312) (lf 136347495432238)) (node (lf 13691822274) (lf 68727329366077) (lf 1135019269370642508) (lf 963882476215304256)))) (node (node (node (node (lf 1105927) (lf 8265105228598277226574) (lf 1105927) (lf 1105927)) (lf 5973352457) (lf 2056439) (lf 918817891967762448)) (node (node (lf 10268893331) (lf 882810542271004722) (lf 10268893331) (lf 10268893331)) (lf 14698602707) (lf 3522863) (lf 1116976278525034520)) (node (node (lf 2214797329) (lf 134148203675656) (lf 2214797329) (lf 2214797329)) (lf 1843297) (lf 3277173) (lf 7527109337371195686940)) (node (node (lf 1531963) (lf 891820483057057848) (lf 1531963) (lf 1531963)) (lf 16846315699) (lf 7516569635) (lf 1116992771199516724))) (node (node (node (lf 5033517067) (lf 122608700391432) (lf 5033517067) (lf 5033517067)) (lf 59928820162629) (lf 17249050873) (lf 4295344144)) (node (node (lf 84628054252200188107194376) (lf 122608700555332) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1108007568553951430) (lf 3178821) (lf 837753097870065688)) (node (node (lf 58827831894059) (lf 114356189265928) (lf 58827831894059) (lf 58827831894059)) (lf 7315726437) (lf 3441023) (lf 1008892085954936860)) (node (node (lf 68723570860085) (lf 114355115524156) (lf 68723570860085) (lf 68723570860085)) (lf 7986667575) (lf 963877534855512118) (lf 112157702848564))) (node (node (node (lf 10035172900632860393480) (lf 114355585286156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 8781650092566125265038) (lf 3326221) (lf 112155286831120)) (node (node (lf 12550627467) (lf 114356189388880) (lf 12550627467) (lf 12550627467)) (lf 12765696389844702937114) (lf 3227987) (lf 9150512885654113337368)) (node (node (lf 33538930286643) (lf 107759119400972) (lf 33538930286643) (lf 33538930286643)) (lf 1925227) (lf 107212584779800) (lf 1116992771199516718)) (node (node (lf 11806492703664705601568) (lf 1098986069003272260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 140754200477940) (lf 136347495432227) (lf 100063074844726))) (node (node (node (lf 14161436819) (lf 122605479460884) (lf 14161436819) (lf 14161436819)) (lf 62127843418129) (lf 3473695) (lf 1135030259721961488)) (node (node (lf 86441664369572614215221262) (lf 3758194696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 16980385997) (lf 3162467) (lf 1008892084880785436)) (node (node (lf 93696104730989123407855638) (lf 936830091722686484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449731119) (lf 878301993364799516) (lf 112157702848558)) (node (lf 963883583311200390) (lf 14020102025498824900668) (lf 981902379597906006) (lf 1117004865827602496))))))
set_option maxRecDepth 524288 in
private def p14215 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdce1f680d103a210bc08e830f09e213cc2558a170a3e06b40d580eb01da0ff41fd84ed006e0d941c9806b009e0dcc28384c90196120c0a0814f077a0df427f4a49850e28ba515c37914551f1614487c506f2291e02b8255041e0e2a522c0551487077c51a806294830dec51d8a11071128fe50b847c88f311e429c4a3d8146061a299c53303cd284e50980ec880f28d40ef438d8862077a1c3c38d080e0e1a51dc11b147310ec0ef4a3787fa10341c44a3588ce12e2519c43d03bd11ae221846b010d28c627c849c945f10f40ef8a2d941a079a515c05704a528a60538064944314541c54a1981da28640f34a118976146a507c543064d11ce23984b893eb079c2a1c4f90a31150627d80648a7f019427d838a8a7b112c261453b821e0322299c3fd0a63147c279452b940e149e054806489031134240452381fe140a28bc063071213ee234851a87cf0fac1f344ef8f8a015c03243ff8a3e0ffa276c3fb06860ff204dc1d701351236187848c872b04c41ca40e9823a03a225ec1cf141d1226122848888a707542294457839e28820fac1e303e90f9e1888a10864b00741f341e1839e07820a3c1d5028d050e0998142828304cc0a0422b824a115a0f3c30f064904f6098813c827704c409d414983aa05220c0c1e7045505460e98180828b07540a24135826a05420fdc1cf13e907760e781dc83b7073c0ed41e583ca07ea14cc1e905310a6e0f4829a85bf0c4416f4253862a094a16dc31105b511ee25e847a897712f425d449f897a127a234c4bd08d103fe27d80fe88ef13ec23b44d989f61362257c4fb09d9119e27d846688e713ec2394005895e001222fc4af08bd1136277844c88bb13bc22e45158a2e145226bc51709ad139629384e48a3f14cc29844eb8a6613aa269c53309a513fe29e84fe88a314f422844e98a7a13a226ac53d09a912ae29e84aa894714f4251450d8a1a147a256c50d0959133629184cc88b7148c22d44838a56120a221c52b088510562a184148a07150420a45018a7e105227fc53b08290cc62808330890713fc19844818a060cc207fc48101fd11fe23f80fe88f7120c07f445188f603fa002c451000911362268004888f111c00244438886001223ac11d061e0c94279853308ea0344075853107da0fec278853d0956059c0d5c1d1035506b60e881ac85bb0c4416e42bb86260aea12ac31504a908a60f38228844f079c1134323861e0c8a190c30f06411abe09486ae8363075c0d84a07824e281a505c43d1415287e1d08a1e93f7078c4fd4261863a09820fbc1eb03ed08ce0f78232846307bc118425f863a097a0c1c1d90305061e0ec8186835f075c0d742a183e20a82101c1ed04050b1e18d82c6858b0c6c16242c386360b0a0c2c1d9030908060f6820083fb07b40fe41ff83da07fa11ac1ef04690afe18d82be85830c6c16042e986320ba2296c31b0a59289e299853107f5289627a84718a4e11c223ec47d01fd129629384a493ef036c077446d88da14824f3c3e90a4127260ec83c701460612357c30f087a0c8a351c0df13ed149608e84fd01d611e625e847883630fc40d84327861e0c9a282c4f5098b149c292449b83e207ac15841b383ae06ca24cc4af0931053e09a814e88a701540a44395869e0e540be8331027a114c28241b583ae06d2249c1d707e206d2227c133006e050a104c20913b6083c4e44209843608244f3403f806e08f401f44178d76105c227879703361e7a227c18f03261ee220bc6bb0d5e1a8c0c886a686cf107c20b83e4807f079c1b3844f007d122600d81f488df040408580c2807f04cc01f814283eb0d140fa4445848a0d141b281e3026600dc00d844488db13bc26244658202042c06443e989de11b2066c4af08dd026e143812708720c3c1bd81d500aa067c27884f70a7a145c23d849b0a76119428a8a230292018c032838907160d2c0108037002a0d9419f8143092e124c2778523089a14042448005066204f404d83b901fe105406683e90369288e1bd81d500aa051a510c43103b9281e1878439050e0c92250c343140d032e29584a0818f031c08180ca943f01fc150417f83a605fa505c1cf141528764ea824512d9286e29e849a81d30c3c19280e9143313cc50bc53308e9285605280c8942703e40314a1181a60b7a4a0c92d128209144824a0f861e04a45058325141b12e427cc4fb09f1282e09481e094130e8403f815a87cf059c035808887c70f9c20c83e2940f0fdc1ba4a0586c60dca501c1e303e928061ba89ff89821426291850893fb081c4d1448f87ee0eaa222c143091e111425f81f48997132c29584be93f70d1c00e81f493f301b4044452d879a02ac161448d823a03fc191847b0a7a13c214ec1e9072201b414e432d862e0cb2039c07300e20452229c4530919138620a838b0a7614f428744d18a56132a264c52b091d112e22584e088931124264444f8456113c24b44878a5a121a227c44f09a1121629584848953121429584a88fc3148c24940a989ee029e28b8464814302a40538012813f028404f801288af015403241df839e077a22ac37b04f610e41888055024e0c9427884f708ae115427484650a2a0b7c031823d07111aee35d87e10332063435947e18d761f840c586d08d77065c0c481950d7524de103821b042e24da4fbc41d082e06d24fac12903b9) (q (ReplayFast.packedGroup 6 0x10f40f08a0d0d5d0a3e12781f684df0a3c46e401f908e09bc461801f055623b4059887e852b14141ed401f803e09bc461401f8556007c0898109018509be37388ec83fb08ec501401f91da19dc137831b063a207c0f582ab05520a8c126887f11fa1b94474886711f2235414a81e9052e0ad400c803906c60d0c46581fd03fe223c1a4801f0262120214ac31b06320a541c988e9143e229240fc8c30dcf0864423467784de0c5c33b86d5059223b233bc67703ee230a372c31706321b94137841b084a23b41ee82cb0dcd09be18b831d051e09ba3d6c11d0e8309c40f3467790ce091447c46758a520782337c439050e281c138c543071509be470831706360c74137881f105209cc33a426f91c20c6c18e827104de0a1c337427186360c7441082710ced14a651084b68a4304a421e83eb038a27ac52c83fa8a3701d4047448f84fe013c08c842d038e290c53244478576083c1ed43d98a0a0f620c0c03906c606021f4c16f091e039c29083e913f10e9e1a5851a871f121c2234181847a0602163c3cd058d0d1e06f81ae851b0b643a0413782362992001c003026900ee25d8528804710dc0f04005826200ec01180048113095c1464069892e21b41f7849710d207640eb815902ae2154427838f00d20d1c1d08421083a101409b88971136022444a413782da0d9409b83f710ad04de060813103b21d643dd87a10b6e04dc0c884830a3a0e9a044c01d03ae05bc1fb848f0f5a1eec29081b90111125e0eb81d911210fbe0eb81d907dd0d1e24b834710b1125e0eb81d9112221b2247c391091d117624b845d1469220e0d0889690df00dc44b4853866e0ec2044c3e9011112f621e84bc90730c5402e80fe8d4b28bc07543a183ae076403fc07f074205720b1c08713ce0ea2060c0c11072005442940c1910621bc44481630222075c083810d1072030444380b10d4e1a940dc80ef0d09058e0eb81d902de058c449888511230e5c0ac488b83721eb2441c89103b2075c1f788851116220c449842103ae1074444840502ca0fdc0d087ac946b00dc028488b91222934157888b03ea28d425f4a4d855e222c1228852946b1324429888903b2075c1f7888511060684227c365089d28ce07780e70e131c2c38481bb0e29284e1bd838893d7071422b482b83a20fb427f439b873e0e6a1eac3b5059e0f5216fc37b050a0e2a129c05d04a503c627c84af03ce03c416f43bd87d610bc08e8a5f03920ef23ecc43f075e0f8205fc123006a0a0c05f47d5946a07823e8c3ed03551f3621e87c1824e0a0c19346e18f821bac16786e08f830b4416c882a8dc70b54169869080fb0b5403e42c781560b1a03ec2d305921b8a03cc07d00f204523dcc9eb12ea08ec4ee47ab82420714218819503b91e7e21883eb14b51d5e06d81b48e2700d4537430b813a0c2a32ec1291465195e0c4865c8b670464216804f14d116c608c846708ee284a299c04f023209f452f85318152018a045c08b0025146e010813c817b00d405e44ef810a045c07544d787d60ff222ac4d709ed0fbe03a8156858b02ac16243bd8a620fea1a7c42f0a650c2e1df817e85ff027c06442f788f203b2177c1430042113424b408381060ef2024c2ef05ee1f0402487d504f60bf43e842f7860e0bbe17b865700920bbc3e0827d14990bbe02482ff05de1f4217bc7d90cae0bdc3e887130f72046c1c684b908ee071c17c87c1009e03b406982eb0f990bde02482ef850e1f5206bc0a30189013627284f480931f54277865700920c2c3e083030fa20bdc3e6804d0f56036c249404d87de036422a875680931f643ea84ef14ce1f4418087c105de1f341f5831106e21ee42188657024a073c2d985b10eae01541bd8a690712013402485190a1e146c2338a1b09fe12ec115814907660d3c0f0802102ee1e7c09e81870916024422680d708a129960ef80ed145f11dc25c495180ae018a277c4ef0fb225443e08a2f149b0bec3e84a2f8cae2994389495189de1f6438987d50eae0bfc3e887b90cae04642d985b1145e06e453087aa89df1ee4389865702320e3425c84f914be1f440e384ef12a2013c5264a6986e229a2537c097017913be53782fd09dd29c6095808d018902fe1938a25017d29be53787d90fa21f5432b84ef0eae29c453a87c094ef018c05384f7140d29d62d985b105ee281c3e6809b0f5629ce06c83ef08a929c618587d888bf117c2854a6f8fa2299e3ea86570eae1ee409385b30b62281c517809b14cd29b6112825386fe094a1cdc39b085129ae25c84f9064d299e0dd87aa89df299c2778a6b05f61f62535c7d50cae1c4c3e0804f023210b41b8875714d301541bd8516871b071c1c64a678cae1c4c27787c10fa229963ea804f0232281c27b80a700c601543ab437383820dca531c05500c513be277871294bf10bc0f344ef8cae297c3dc87d5023210ec2778a39038e0bfc3ec4a5f8cae1f443dc85b30b621f5452f81b914c61eaa525c1c71495298e3ab8a618136281a52fc6570faa292c3e84a5d8862296e0ef83fd14b3147c25947c5806a0192277c4b70a2a12e426c846705121f142774a57811a031a52ac129145d283e507838894a711c42314a4381f2290a528c3ef044a0b7a239c1dd08e602f2527c0a1030d293617c87c09497046c52443f387e60ba21dec0cf01d50df61df809d0575) (ReplayFast.packedGroup 6 0xeac06881a9022e206a037c06911460e4c0378139058a218a09cc365068a078c0608131097e13242418863006e050409c801b088501a61b2834503e6078c060813107de0e84034887b11ca006c01b82c500da0e4425f84430992120c09c814082bb05344c940f387360572033c39100da058a030c06101e6019a1edc433096a12dc262851513de0f6a3cac1d3012e11ea09bc43101a604da36cc27d11d1150e1438543140d03de0df80f68acb0f1c1f2446b85aa0c9a138c37b087227ac1438270871f1594009423f847e14bc36c423f832e066c35441738d8e1f6c0c587ae82bf2874121823f12b904ee1e3818480ff0e3c09d40218042227c06088a702e6075c0ec807f1156057c3ca40218042229a03fc8831155008606081d703b201fc034849707de22e443788c510e207a4036801902da20ec0988021016211aa50cc01901ce014250ac121024a188a508c36506e9283e099803708850e0e13d89f481ef0e941f6842b029a063407b8382894704bc06240f7894612ac07b484193d6283444b4823862a0c4418782f510450bde17b83fa8e7f1cfc142863283bf14e425d81de87e70fcc42082f103ed0fce1f98a0e90832104475821111810fce17c83f3062209dc142866887e70c4440b82790cf5038607083f2941f0c44187882d050a19e2501c29f102527f622582989083088410e884090c30a8c4304229862a0c44114429987220c4418982988a7b0c44189839103ea14f414c4227862a0c441b18226845300e4114429b86220c4c036829a93f3132401e814301aa110a026c81f009a0aea4fac43903cd0e761cd815887330e741cc84288fab066c14b40bd83c203ec25a847101790e261bc82730711019609287d500c902f608f80bc93d710e44f549ef88220e2a4f5c127050e0c9a4f3c19b14150d561aa842893c304944bc49d586f60ffa289c12503bd0f561ae837b0a260f52203c125087619bc0ef43ff88660ffa02fc125080e017a289c513071526de1b58230927b10cc140893c935b10dc0948a0b05a629aa4d3c12f08820cb23d6c4390f59223e21c842f10190fa600c83e8879b10cc44740ab879a02aa436c12310d9268621c89f50711221e444888692f328e4508893692ef06e44bb474188721d0248ac9a1122a086c4d64529887614a451d497781a204da49ec81f06ba09c21ffc35d07150e161c283fe912f10ec0f04385912e066c1c2493788760e222a1c543070d23f621c8a0e91f304a421e8327141a1972476c0b312f1224e5088a3887fb0fb406883fc88f30fac06982dc87fb11e41fe43ff912615d21ecc1c507fe0cda135c43507b109661b48259046103de13580f7035523a6093804f1431238633381c90c991fbe0e287ee8e5f06f40df872e91bb1eec0c687e291ab1de43a681bf0ec1232e09483268fdf06fc3f743f98a3e0fe2461c8c30cc5216621e8858918709ec32f48299052189e313866503321872313c195032e189a414c0490c9a066c30c4749832e06443a4475f83121d7a32bc6571052199232bc657032e064432546578cae0122452c28704fa1ff20f2c02503c9095621782548c7318e40e281c70c5918e631c81c30cb1226e3b683710ef1225e1c281910aad22564d389fd135d224e2f1818f0b891fc60de87f083bb10dc0ee489186e20d3a1cbc39702b5223e21a843710092226444821704462482444c9b70432249a443c9c5136a086c4924885927a275410d89ee904320843db402b800e028401546e18d120724369407d80fa1b82392c1b703860714392460590fe1814306487f85a621fa302c2c90c0921fe16786008e8f070c0e287468e47070c0db87228e8b1bd40e38758891b070c0e2870488e7070c0e28744888f066c223445781a612321c2c55f032616ea19bc11b03860772199c333066e0e12223c099076a0b640908437038e115c23984b509ca1314223452f832a01221c1c52f07f50e061c1838090db289405d42bf83e207b415f4869823a18ba42cc12903862162433c3eb01a60fec23cc47901d5149629281e690b328b40fd481f88720c9a104c209103d0ffe1ff84b283cb0d440f24857847207d2055c0ab030d1f0616a87c090ab27b44bb823b13c1213e08d81c708ad211e27584b29073034c17b84d68173021405c4475885e11d2414c65b031a1932412c43708e520863678199101511ce0908472852b10d414a43d9874a0f64193481f928a24dc497481b88561c4e1db80970a451b9e21a812305ae0c9a372c07502b50a8603c82a0852b0b4c14a83268a271314289466f850a19ba1f4c34307d102fe16a80be8d5f047c38945b384fe16ca33ec43b148119ce0928a4488eb06fc23a4505824e14120fec01b03f919c60ea883880bb017453640d981b22942336c12514c519ae0938a48871b046c1c64489823a297a22ac12f14290b160f1848883f710f40fd4141806e0d940a0426d879a0b12135c3b702fd09560f3845504a907fe01481fe84d309a4135826d050a2092135c2690ce209ac33e426985060a041348672804f009c08a42758cd60a0c14082750cd919ae357867d04ee19aa357c28504f2206a2b4c569067919de0db81b90e1d19be1bc8057097212dc23384d90a2a291c032438187020cf2282c055050e29da240c3790cdd0d2627e84bb1415053e1c9814e86330e5c1d842978252))) (q (ReplayFast.packedGroup 6 0x12bc06c400f87360e442ba81ed03e20b1c15f82c1070a042c20f849700160cec008815b0aaa06cc2ac814d01ee12fc2bb83090aa1002e00580f10c02003c27f81ed0327085c10289ba801f002c0c9860f001e17c4183858f039216ba007c00b01e2003c3004193801603c43008305001e17c2078c00b03da07bc0f882bf05820e441cd8497083e108c085810f0c1a15b40c982e904c218242fd82650be203c4112860f0612163c2b6801103de16bc047808512f9099611b825304c903c61fa800b03da0afc21181ef03e20b0408782610bf6107c08582e90c120e4430682c7067600442f8830d044a038c07885af02b60ec41d2899880170bf417d82f900160adc1cd82b2856f002c17c82fb05fa0cec008808f09360ec41c882b38a4a1632005c00b05f20bec17b84d104b60be417d85f705d617bc09782b30b560d341d182ad01ae0adc185434d85f20bec17582fd08b90bde298800f09b10b3e21d838a801f07ac0f681f1001e0bdc1a6823d06fe256a007c1ed03e2003c29a823b12e60ad44b142b782960b3c17e82f905d6162c2fa85ef0bee27242de854b013a074c1f580d30232166c2f9837b00aa10b415b437f856a255a1a6c1eb03da07bc0f8850c85ef091411c82f6801f07ac0f681f113b20ad44e6400b85fa0bec17c800b05a215bc2a885770aa616cc2a2400b8022002c00782d1071d0bde0f681ef03e2258415a896484cb0b5c183858e84a7094c17b839b0022002c007826505f20e3a132c49705f2045c0f682bf084607bc0f882c1021e0984085841f05d2074c1c885f50bde17ac2fb831101a610ac1f585f30a960d3402b871284a70bec1cd80110016003c1298305071d094e1c883050be20b5c2fa40f183da0afc21181ef03e20b0408782610216107c174849703a60ecc1cd839104a615b42a885750ad6159c1d0843506120994112857707d603c4281837f0aa5094e0f681f10582042c15f841f092e052c12982d70b5e05340d985cc84a707b415f842303de07c4160810f04c2042c20f82e9072218342c8860b0bfa131c132822509e2135412985a285ef0e4424182d505b21832121c1890b7d0386091842f03de07c404288670bfe038417885cb0bda03441f6847507fa090c17b44eb85fa180418486070b5a096c0e284ea8a6b07b40f781f10a6914c617c82fd05f614c229ac9e9056a2792298c5930b16134412d81c50af9136622285f689a3134426c823b09fd14962f686070b3a15342d98602861716f40c4830a8a4307b40f88985056a261a286c9cf056a271a27fc1eb03da07c44d982b5136113ae2a6866b0c0513660f681f1129e0ad44a9447d809e141215bc31101fe11f428184eb056d13460f681ef03e226e415a89bc865b0e440f681f10582043c0f782bf084609842fe810b083e0ba4305839b0aea0ecc048849702fe129c26c84f902061064263860d065a0c0413185f500ba168a263c123060e0c242fa861304ca297a25fc39b05ae07b40f882c1021e07bc15f842304c2159c085841f05d215ac1d98091092e05fc253811d01a619c42a9449783da07c41cd8391058e155c2e282d70b820bf417c82fb0b86151c2bf85bd0b8e16cc2ca448387360e442ba82d30ad903ae08d80d301d50c2e29083fb0a6a14e425284bb0616213c30082fd0b190fee1f5843107f50e6e0f681f1073511760f581f10b1617bc2fb82b10236034c1c680810d49115e1e3818283fb134425f81fc83c706e42d241d783c6075a221c7b90886274411e895c888b071c12d4443847209144b3442183d607b4104434d86f6166a192c3df05bb107c202425b84b60b742ed425b8bba15242cc85050a92096c2f4830506121754027858485bb096c17d85e88573049c031425b8572096c2c283070baa0dc42ee42b7856e0b7215cc2b90bb90c8e093853103cd0ae615c85db0b320dec2a48127050e268215cc25b05fa161212dc42104b60be42ed425b88860ae42f1842b069a16640ea81ef03e20c3c08e8325064613c427c85031056096a221c4830b310ae622e84430bb610bc22285d907d60c9406983910bae0474187859903aa0c8c22b84f109d20b7415c84ff09070dec2ee445d8b3201542a4444585e21082221c2f9084317542ee85990b6615221f7c2d7059a17f41c885f88753025c0e98a3f09dd0e860f681f106260c542b3839b0bf10dce244847506e50e6e05282c087230f1415f434d83da07c41db83b50b760b1c2eb432583e20b4c16a82c90bc6157c09c85d685c70b4c49e425b8b920fac07085d883ff09ec1b889a083c7071c03441d780d21c9444541cd823a14920b1c3c70fb105060a08163031e062c3db41a1850e11d20b3c6d3037e1afa0b1c6ad03121b3a0a7c1c90fe505063ce86b9032a1f7a001c1a10006050a09cc0a5078a0b0a09ac27f1425043622e844e8183095c0ff406f8082096c119406b85c626da00ec3c714790016458801d000901a638487250e5e1c72002c8f308421074202800510f605bc002887b03ae041c0868a3310c5001600282ab0041007600282a900410016477800511e6007424b88a2803b218c44e88b103421112002c89d000a0a9c03788e4800b0d941a288350182073443d8863058a001403488a2800b059c0358393003a078c09884bf098e130c0658483019a0014286814f026a0d3419280870752) (q (ReplayFast.packedGroup 6 0xff61f0819b0d290e7e385819b0d090c863db819b0d5906a60d48078843f046413f804f0a2d084e2d9874c8353087410f892682cf059c32a82830f9d059e14282810ca505560aa816682db05b41904167868e02820acc21302b2059c10b82231259059e0ac89d7043224fa0a7c167036e07143624069835201a40eb814e8353075c0d4806886db275c496822304250cce1bd850284bb1ebc39381bd0fd5084617d8290804300840028219042e210a0acc21f042208744984115873e1d5a03bc157022a056403b825d066507b61b681ed038a06dc3fa436d86da1ed21fcc04f00c10fbe11d824513d90f863a6877703321a5a1eec8dd101d0f6618d80490f6a06443cd431b863606240cb87e487ab0614141839c878b0f141f2437f86fe0e421d8c8f907610f3601a81270a4e0b1a1cec63911c218ba087c39d11fd0116087804487970f2c1e0c3cd07821b321e6c199032a201a1e5c0490f6a066c35543c1832e1baa1b5c6ed05a61bca16bc3ad05ad08561118928820b041429d4213910a08544a28213125d0856110821513b5060e1b5818287330dec47e4395872a0e620f0c89703c20f34418436d8f4e06ec3e941ed8fda06fc404410b82161ebc38681c70f85042e085880103921c9a085c1c303d903be08580ee80f7108c1b6407780ee01ea1b4c4410ac90bde17b8894822708c41b481128767066c29742f785ee269410289a885ef082c10b899e84bf103452e416585ee097a081c36b001503be08180ee8007059400143a9850a2752120c2731455045e08b83a880ff04c403f4133826627e20afc15f13ba25d412089f0830b0ecc1e081c5038e1c3a050c0a103090f063da81c90e510ece3a1880903861f4a137c26f07630ec435581890d6d0ec60c781950f3501ee03d810887431ffc1d28800873b244c122891c83d707ac1ce87b5037a1fb21cec67703861e9a0f5c7290cee1c820d4c1eb0f45053e0d4814e872b0b541ca412382461b1a1cdc39b120608e4483439b848a08ec49d4011885e00440f342b1808608ca03cc925138a08844df4045821601140504073922a01cc1108215134901ce48982131235019e03980790561005e00b806687331b3416c8806872b0b4c36843938e5a1c2c0c6871686db107c1b6836a8407007c101426f8f6a09bc366431b8636201a135c3b7031a09aa1c8c64d0c32063c325438f806a1b321c2c1230c3908060d6820086d70f2c1e482d682270dac089438190da0b1a05ac0b5016e0e0205ac90b016a24921c0c0b113110cd648888ed13390c7621f8404863706343ee40dd83220122009c0df01ba004a18bc3e10782056a17fc2d505430a0c0a641d983b2028c0844269866a1b9a05cc12f014b029406240278236065405c401f803e009a0d6c01f05fd045600f839c81e7007c0794079803e01e2039c01f00e5044e00f84288213007c08a40c3803e0e64150401f803e0c5c18e81ac803f007c1c083a30226106c18b831b02121094134883f0556030c1ee807c84d307cc1344381909a0aa413441cd81a6073200fc223003d09a600f821704d10dfe30d81890c3909be0c587dc84d322fc111883e835b09a413740cd819a142a0b6c4f7014e0ae2065c197074a0dc40d6400387260d0c1fb83650756147426480cb0005019e0b680b100cd00a6143802886ab10b41b8813486a7116451a434d878a0f821a4c0d309dd0cf6186820f09010cee02a830c8053049c21c8a2c804f00a40134339809e16c219ac4fd0976279a196c27b10b107760c881dc861b0a1c093852a8617047c01a854107fd0bfe1a983548017002c527402b801600aa17bc00b0701022e005808a85d3002c17f40a18016028204fc00b013d004e005801285af002c19e41f1886207c2167c1c707f50b361bd82ce858f048c23542c18252210215fc12914290ade21e888e856b0fcc43c42b387e622da14fc3f311bd09961f9885e84c30fcc471425b87e6233a129c3f311b1090e1f988da835b10c41ec41ab833620920d4c1b70e5d05f616b87d482bb06dc0ae413f835604fc0d6415d8312057209fc13f072905ee0d4817b02fa148a0fdc125112d07c60dd851283df0a0c4d641ed838a1ce20f5c1c10f75078e08e811b023219820d8c29f0271064e21d867482ff00d4032414d887a05320b1c3c7030d05861ae8270829b0d244654137860a0a4207bc43307a903860e2819703f50366093852680230fe4279400b80161082007c1c7026d002e005831f001e21fc008800f01b213ac2c640d98592002a008c00b01b20044024854f04b618440e1866a80230cec008815b02c6007407040f1855a0f8a070c0e3001e002c008808f09360e8c164833b06720cd42d680e10ad10366071800f0016004407880d901ee023c24d83a3075e053416685ad01c3181c0e480e0829b0044071808f06760ce419a81ed03e215a42aa814d0a4205844cb82b5132903de4e4825b0592090c2d640f181ee003c00581b101e20b2430340f181ee06c40bf81c901e105fe2dc844501e105360718011011e155424d81c9075e15da07bc25b01e2070c0f140f183d607b40c9899a81b3003c005831f0c09003e005833b002207b40f781f1058e0afc16083910736125c1d9841f08460244085810f05d20e14130800f05ae0fbc305815b009206cc2e7814d065a05fc2c884a704a6) (ReplayFast.packedGroup 6 0xc41540b980061402047c00308fd01be00180fe80d7000c2284067800611ea021c003082900e616a814c803f0f7c1e3815a800700e4001806f00ce081c47540038186010c001832b04960ca412b82b100d6007c100406f9192019e01c8217011d010e00182eb008600e4033806f0476091446b406f80de00e41f98413062203d407e8409102e19a410b82190a7d01be17c800280cf010c01c801b11a6019c47840038172000c03740b98186044c0798043049602e2001c311061e03cc089873d0086039c00183a3081e10240b78109060a06044178a270a210606188830f02260fcc2098409071620b20b7c03900860d0410b81fd11a5044e178810880df01bc0218039003621dc033888082130a4406140f3860e208c17a80c30072010c188830f102a08ec12288d704ae233410288f08187000c06182ad0569030e00180c3054a094a061c04300720a6c22584c3058a098205cc311061e205439e804f0cf100e601c883d1182088c45e406f855a000a021c04300730aa4001c00300de21841988311000602e4428829d09be133401c81f700dd00e6001886b00de00e411b8249044e217205cc2ab00dd023e10c884480df000c021c04310b5019e11c84cb10ad010e41b821910c900e6132800380060cc4130824300720acc10b829e807300e41518252807300e4159804304b609340fb4043862a06044fe84ce8073006c19f400386620ccc1a180030036091429e81fd0072234412588e700860bac1484043862a0c44409820504ae231a01cc00306620ccc1a1824503fa00e402182a710ed010e125822904ae0a9c43a820510f900e61988333000600e41fb8343048a07f44578311061e092c1708229102a095c17e8731102e010c10b82071191010e1f984130a52082201cc24506220c3c01c824b05c2206417d881480730d0c12281fd011e05bc4574003851e00e419888b5008622ec14c84dd0892092c001828b04ae22cc0f2888c80070bac1998331008622ec14c84e3093200e445a824b1132113c0cf806f01720cac194831106260bf417d80670006209c39d83710695000e125889904b214b407988a1000622b205cc33104960c4417d82eb10320fdc4564043807222d412580430516095c45e820b1165010e01c88b504960b8412c806f06520cac06182a70086095c13688a901720d3420b40438086044c15e81088697013c33d420b8416230201cc33106660c540c084cf051e112c14c88bb054e21cc01c88ac867f091429e41e5862a0c4c0f2433391e2212411188f684530c541888313140620420fec23b03fa08a2198c8fb1096088c47a42398472089a10ac035064e294c05d420d85d61fe2104c3110ff20c3c17587fa80ef082403b8217081501de03b820d041624c203bc21513950016002807680cf00140334113800a044a101c00504050806002820081870014061401f800a007a0d6c005035903ce00280f282130014084432f850e23e2193c11f0f890c3648c80c70556268c10d89ae852b0b8c1ae828105290b6e08c811b0cbd0afe35481890d690a3620f8172846b04bc1744153941e0d4a050c153014107063a2874c8223262c48582231311041e08381110f2e071c3d041118392070c3f141078e2e1c1c0e2871a8043075419940058042041c08880c903ee107421382a305f200141f281c084671b8c146868c807308f401c413b847a281201cc3630072128422f8a18811f023c19783da811f0d0c1d5846d058901c6047851b00e204ea0a4c37b029107a61318049134e059a062c0c5047a08e4098895e818b25a40628131846e07da06fc0df03650176193831f057d010e0218232807f281c2788a1b1446141427b8515087204d4539844f0fc20dbc1bd827b07160cfc2298131069612442438055061a0e9c0ea830f09f2140c1dc84d500ba00fc27482db03d20cc20d3c129083505ee0d3817a83c3282c0f0423181f21b62020c235008208c2161c2c3087610c440e42c38ffa10b4400416d850605b212ec90d1322088c4c741c1858601f20d7c0490f4206443dd40db811a04ac4fb407581b601d40d740138026124a03dc25d00f61c7c0db870c80f706e40e187a4808b011403d818680a300dc3f0845b0a12113c02881c1142110962128949126a085c4a34425884a086410d89f2884b278c11189de87fb125425681ca87c30ff41f08197032a1a7a210ca311445106621087fa85bb106416e4241886e0f5a112c22504810e2627b80fb1451045602a837b0229066e2168371071102f608f803505b210dc0cd80bd00c9108e1b281428247224c166412182461fec09086d4824704a4091441f831e06543cc440b8432081449c429588220a521f7c37b12f101fe39a82810e650096012807e873f0d2c09e439b87360e7a18ec3f106390f6e1a1837513fe27ea172c189032e1f9a06ec0dd0f390ac617282b0818b0fbc11e89d2813f027c04580c4870b0d741ed42bf857e0e12193c2bf064e047c3304327857e0e1436642e7885e0c9a119c2e704650f164b7898d01ce270a1cfc933125608f44804385824e0e121c0c18b0fc50c2e20f87b482cb0e7c0244041808205920e8c441078904fe205813e82f707440bd415785aa0e0208ac285061501d603a86e5022a055a210c8a511850ff61fe8048883f049c326441b824e21a2202c04f0df1)))) (q (q (ReplayFast.packedGroup 6 0x288c2298365006e01ac099806306a501ae073806b074e024c245406380aa018a02bc29100ad018e06880cf0461015e3fe876d06f610643fd80570ffa1db432f805501b209c410d81f706d9015e3fd87fd0872106432f812705c60b243ff87f7026a295c06381b100f6020408581de807f00fc128805705f20bac07e40578f6a1934031870b02321edc01f837904e6015c0a687bb067a0952031c03f04a20c1c17a80fc807f1edc326803f050e1ed413f819a807f1ec403187b7026a045452b80ff026a023c175803e822b045432681350f761edc17e82f90e16084c3d741158c9a1a9c01a87b70f6a0b5411e406380921edc326874d00aa0dec1d481150a321a9c2338a570e16046417180630f6a013c0cdc2f90f5d00fe3d7864d0f6e1eec01f82130e1500fe3d787b70f661eec1f5864d033600fc3a6419b85fa1ed207ec7af0c9a1edc3d987b1044a135428780fd03361eea07ec64d0f661edc3d787b1044a13542788a070f6a136c234830301fa1c2a11ec0d900aa1d32026c28705960ed402680fb004105363db87b5026a0124169835d029903fe3a6870b0f6a193414387bb091213dc28a80a709e212ac50d84390616169c2d4837b00aa288c1d48149064e0124353801d0f2e026c3d1806901a203fc3e841e38822064a04cc09903c504d61d78134846f1b3430e86970ab6157435f8439042b026c0f34205871e198207ec11901f9078e08f8214834f09ec448419f8ca6071433f4179833e0e6a0bbc2f9024101be0ea817702f201ba0c0c73f05020812010c28700420ae2098c1e3034e04c40c041d983b20a14140866081f307f4142882881b30a1c06c89ea81d303a407c8322840b0a0c31a418b87220dfc0ca818b0cb50766102866280cf075402a80668263049431940b591361dd203cc1d9124201e41278131055602d4063812082630764098892083b305d410b8924839b0abc44341a9875e0c72007c11b001e08dc0e3823d0f3d05d6443828f0352270200bc90512da08644b7895902ea25c44b6894d07a609044a589050686005c151896a82eb0aa44ac40fd809e076204fc3eb01a6010e02a804301fa127c0ba845280cb07240e6400d84460192004c00d0012027a04ac2ab018d024e0498095089902163a68697010a1be20e0c48d0381095e0e28a548113022403b425391260e1a126c1c70411092637688f90da50316062885484870dc4104417f806a05fa120c2ab06d902ee01b80bb021908ee3568a570e210766133895081530f2c0fe80a907c211f4414416582ca1a240c4868682cb06540c5871681530594054819903b101be037849d0291063e13d818e839f0dc42a141cb86e2063e183812083070c6442981828077090401d80228307060c20b417f824e0a0c163838902ad01e60d48078826b10fc192408f8512269a01ec43b026a12dc2898099024a073c02a808f034600f209ac05504fe029c193403d807a118c09a403d887611c409a80a708ce12dc28c803d0a2504d602a827f064d03961dd8351057502ee1b883fd084500f60e7812500aa02640bf8195047601ac01e8a1b0292063c13f843b026a0d541668423092a1244256848703960e9c07282d1017508ee21d827f08c212c4287866d0a2604d41aa804f07fa113a0bfc27f00aa10ec0bf407992462704111807884071194101423984720a0c14286e8847318941408622816b02d419a4229839208a2084c279017904162328105021108de1c6884707cd08c622982ef028d08a621782310a65089e3f787b703761ea20d7c1af07ba06240cb87e8843b088c0ad420b83920d22050c00d014106a613181a882ab0f240aa420984be25e2103c42f0f81048610582090db61b1c10e81bb0d821a6410381210daa1b5c2b0856313ea026c30f421d8d8e081c36a86d70cd6187a103c6c705fa081a105c6d7050a187a104c6c70612081e30f86d7050a07dc03d86a9038628ec25b85150972119c21d869905be08ac111821b13690816141880483fb20841d986ad032e1bba06ec0dd03f9080610087490ebe0122100c75b0e9a06343bb41fd8fbe1edc0c6880a81bb0b9406e41e58ffa0a1432f41df8ff607343fc417382e60a3415f41d98d22065439641ab824a06aa005c3c7001506ae21881df07f5067e11184428303069c0f1872882f7026c4f5416f82d605a412e415b923226bc11089ab04360a3c4d1414d8c9a1edc3a682710f69045e3df87af02461d3a089c1c714a901fe03f897f02260a3c4bd4113921208644c0407f84c6260c4bf821d130101ee03d872702de01ec08987330e4e01fc4d641138e4e056c03dc72702261cd431885870b12045c3e6832f029a01ea08bc1130e6e0b5408b868a82271cd439b87330c621bec089868b006a0a14393843b00aa01940c783690e31044e089872682b7056c0b7c1970e19056e39a84370c6207ec25a84b7098a145414283ff06ba10441eb82fb0e720e9438641178e6a044c399811709fa12ec318843b0a2601ec2c38589029b026c37d41178c62281c3994113803a1c643868189134e098c39a863103f612e425b84670a2a1bec11582cd04460c32066c7b703561ab2043c0cd010d042609781d881531a4434481970d0901860308021815227aa001c003004103fe001817a81fb000c29140f58006045a079c00309c1039e00187948187) (q (ReplayFast.packedGroup 6 0x7041bd8193020a06ba016c019002a0d7400a801101ce000417d812502461d6200cc0150022039c092801906ba094c1b88011002a04940738029022d00660e38011002a039c092800105f602f41ae801905fa07041bd8193032204143834019838e023c000401580020bec3eb801500920064356802d0f8e111c0218710805b1ab416c8011006a000401682fd0e21010e0008011060204243df402d8d5a0c8400082fb0fae071c42780cd09720bac04b84af0f961e7423c82930a59006600a800100320be4051800100c6128a014c2f90001006600082fb0fae0bf438881c7015a01242188011024a1e740ee84b9096611dc257851f05d61f2c1f583e701a611e426b84ed01d603b4036813b0032021a00ac00105f61f5c00883cf00520bf40f480f30e220e3425c8339002900a600082fb0fae000c38881c700221ab401a84310eaa015402f804f002b0be43df401180020bec17e80ce80070bf4000c00100fe04a401f400181660004008862d0c760dec1848659000601fa008c03f00fe047400080b30022012431d837b05c50046000807f0166039c08981350cb1000e0ff83070c9d000600883090166039c01f807f0052012413480110872000c0008505018a03a434a83f1010211bc0da40018052012400a801107ea00fc05980e700fe013c000874e805304d40084015860a0042000c127140e03dc33584bd09e213dc27c80150372064450d85150001004601f807f024e02cc0088a4b0eb20dec02180b300fe00fc0088a4b00b21d62008c003005a0042001c03f00fe049c059843901ce1bd40148513000607ea016c07f024e02cc095808d060e029401680c106f6010e1718048805b0a4405980e700fe1d643a7875106e20b244f84011802200fc05980e7097a01fa008c07f024e02cc073802d081a0dec1f087590dea0c1c3a7837100220e8c1f1402d80fe049c05980430dea1c5434281ff005a02dc19d4043808600fc03f866b0165010e03f81270166010c3ac81ff060e1d3a021c07f024e02cc0738002805b02cc073807f0af615e401686f4802b13dc05385150456088c166400393ea13c450d84f909fa0dec4d087410872141419d8a2308a6005405d81a3034a019c0018043015e0f440ce84a9074d016603f811d0166039c4fa80e3007e29540898135073a16dc2da809b03ad000621c837b059a0e641ac83d100060d841ba85070992121402d8143000201641cf814880b7051c0a2805b027903de1ab83770f5902ce0b3803f01661ab403f80fd0fae044c38880ff0cba12e427c80f681ff04ac04689f7044d03f6059807f0caa03f427b80a70eaa19b411d804f060a1efa07ec43d0caa049c0f340f78caa049c52f40f3826a1f5c0e3822701b61c42059c07f087a19543aa8055079901fe05986530f9e039c03f80f307b21d4c0518049007e0494538835d024607ac0c280f588ca124a079c3e301e6073406340f3826a061406d81ec80ff01fc3298051006a1aac07980490ca61f3c01f81fb096e14541d4875281e7025407a40b381e61aaa03fc15b00fe014406380b30d5503d60468135030a22240ad40f38ea6194c3e780e7007e02f40248135006a047c11580c9014e12dc51c83070309033e17c8659007e0bac31680cf0c9d039e0b382f9050a059c17d86590c9e00fc17e862d05d6033e0078650819300fc21d80c9008203061e781e9007e049402a843b06f60a4406780c1126e087c28c84f914ae1c5452f870e819f1ef43e18a4b005207c403d80db0f49030602a80c1012a0db41228322819301541bd80c9007a09d406783cd01821ef2067c0cf007d00f6064805506f600fc01e80cf850a0c9c27d8936807b00fc21d82fb01920154142832708c2029c50d84b703a2288c289803d05fa042a01ec371007a1f22064c12106f600fc09a81250d6207fc2d986ab011f0bf43424077839220e2037c3850d1d010e1bd805503aa01bc021404185f201da00dc01b05060a14419401b8d020a0433f4017860a0bcc17d80c907ea01041af82ad05520c2413a801706da006c067807b011e0f12067c27506da057c10c8940808303242008403075a0b5c0d680408193092c10840c58dea25dc3a540c18fa60dc43e7409f82421bb41b886e8812718a437886f30dda0584350408f868a28040fa407780c6031a035c69714ae1be2006c43d001a0a82028c05112260aa40288913055601fc48f80511226247447f82a3122e0fa403c4051923a07cc48788ff1226006c1a2810f058a1304028807880c70bec17e806303ee042c4434063855604bc064806308aa01dc06081790189018e155815880af00c417d80378ffa015c0f28037074200fa01bc0570ffe00dc3fb80f70ed9015e018844100ae0f0c1f240578eda00c402b87fd06f6197c09a82c3006e1fdc00e87db077e074c17e807b05b60254097880104060bdc04f820c80af197c01b87f702420b440f280570fb61db402a832708c611c40b986ae80af0da40184037815600c417e87fd03ca00dc17d8030806f015c01b807b0ff2034c01884410cbe1db402a87db007e042c07a812102720a941a6405780621ffc10687db076e0b0c400876d06f6074c1f5835d01e500de17580318eda1fec02b81210cbe174c2e887fd08320b54016c37b00aa0754093881f01b20e64138802109e213f401680311436) (ReplayFast.packedGroup 6 0x129427281270b2e00040e48083141204e43b7809d077e0544164809d12aa0df4072804700960092004c347036604041744007800a000c003806d0c7e1dd43bc843900020c2437c81bd01a21b641828056800f000c3bc8003000e0c14184804300ad001e002800300121d6c00380ab0edd001e09a808d0006008c00387750c7e049c165804d004207e4029802b011611bc2494009800a04d4001800100461dd431f8127031a0a52002c773000700a40018027000a0bec0e080010c561c141d2800900f60bb40d586fc800b00a400182fb03820004013803b00fe0bec32480050876065c00c81da8077001421d802900060bec0e08001004e065c0ed84b30a3e032c1d282cf05f20bac3bd402785f6009c00286470e061e4c24782f90f01000e013803b0f16008c001403b800200a40cb800506ba00ec0e18174807718ac0f786fe8053009c17e80290612000c3c6402985fa00040138005002a1e2c3218125050a00ea013c005004e04a414080290612004c06d806313ea13f425d8001038a1eac335800e80c700a401383090026036c32486a105fe06540004029804e00a40d480050502018c32481130c55018e0138005005206a40e0866a8053009c09a8012804f009c0148063060e1df2031c2fd004f00a4033802705f201ea013c067000a023c09281350002123451c84b908ce12d42388285004e010400282f900c5009e01a832701f6009a033c1350002123404780050dfe00a43be8125147212e423b806705e21e14105869b01d60204063408f8052190417c86428053019c0478643000a09dc014837102360932047c067000a0dc4092827f000207141044067826a001403386490f1a023c0928a3900820a1425c86a108ce00d41fc82fd0e09023e03f878c80cf04d4033878c80ff0be43c1406785fa04d40e0402985fa18aa00cc4b904fe0ce2004c00504fe04941218704800b00143c88135000a1e4400483090e0100263c780050f220bec3c48645003209f40044019800a1e4417d8789000210f40cb8337097213e4322812503cd001600c870105fa1e24002869d0862191404b80008033001434e8645071a12e427c8019040e1e2200cc38d0972071c32282f90efe09e419c400980ce1dfa002c3f5000a1d740048003020a1e22004c005003a1d72002c3f5000a000c3c7878903220bf4380884f0966147c00083a5059e0bac3c340058052110409789a7001201b40b88001000a0572004c12f088205c41b382350012006406f402987ea01fc380864500521e2203fc0db05fa004c3c4406785f2019c182879080cf1e24322830700521c0201dc35d074a065c01d401380da004c3bc8067036e0002033c0130ef21e443358648802701b403f80130c8a167c2d0870105060dca009c06d00ce004c37c81a10001019e31f80670c5501fe03683ed011e191431f807f0376069c1838640811f049c0478775060e1dfc13e8a5f09fa12ec52b869d0f56000204bc7c1141a1eaa047c12700da0fb418f8307002600c446a81a6802706ec33540038006004a036c08f0ed201b400180970ec901b63b3808f0ed218f417d8765050e01b43b0408f811e04d43b5408f812e023c000409785f61dac04b82fd0ded025e31e87670ec2123c17c8762811f1d9c31e8765050e095c3b04013802a1e4a003c0070025008e01183090e05008e3bb802303860002011c777004619ac3c7408d87c20234011808f086a1a5c1848085017d023e3bb808d811a0f8425e408d804609f414383050efd000e01180150ef21e4416980030001021e0cc815a8047191c00a86490002191431f8197004618ac19683050c81008e00a83090c91005600a807f0046190404383070c55021e00a863f00cf071c0338a5480ff04a431f4023802a191c0008645070613f425d80e10c7d005600a878f0eee00040e2866a802b0054011869d02fa1dd2011c015024e0f8414a4015802a049c03f828705a627ac27e84bb010e02341008022811b021c169875b04d60002043c08d0256035a03fc775011a04ac169807f01ae1d7203fc191052d005600a87030e020a1c37c806d935a065c0004015802a1dd4014c2830225005600a8a4b00ae292c3bb8001074a0bc43ba80290ee1005613e81130eea09f4027812714be13cc2698371039e0054123406785021912031c6a10d06123c0904061833e198202fc079044605d201dc1e30075016e39580490df1016640687790093015406c4011885a09fc1b880108087101431f403f884227aa01ec2370d9d00b601a86d1080e1b7a014c287077900661cb8316802b085c10d806080230ce428c8537146d003e30e8011002a006409086250c4609ec25e80a9001e04d4314401585f618a4007c0190242005431080110c2a003c30e40198c3a004430a83050c52071c17c86230472295200ac625002a0bac311827b05e2048200ac62505e618a430b80110c2a0054311861d038e19f41b882ed02410056179862900221854089861c80230bd400880150396189200ac2fd0c4618940c7862107d60bf431180010c3a01740e2834e80230c243144003832e0b02000c03f0052000c00082fb002a00640248041005a1d62001c0190092005400082fb0022000c06480110e9e123c37a402d802200f40004019879e004400a80e7024a000417d8019017a0d7435882fd005a))) (q (q (ReplayFast.packedGroup 5 0x66401a880300f205a400a400b800a000402e800f00a2001c00583090022004c10286d1052a1b3a009c23903860784119806f0d21004602e803500220e5404386648023070c0f082330c6e06041c286348017003c02880050016004c1b58092801f017400280030002105c0fe801101f2189c1e080ab06f600d4171807d0da215c42b9817b11f206dc36140058006000409a800503a20da40078051000e006401a801b85fa0e7200cc009029e04b403a89f6801f04d40078019032a0e0200cc6d303121af200ac2d10131003e0a0837b03160754216800f00f205d402f8035041e005435986c9077e0df427384e50a2a02e41aa83eb00ae0bb43654015831601e401a8141050a27841b88176801f072417e8164800b04d4001805d000a0144005801b0026003c36986ed0de20154006c37b001a064a009c01b006a19fc01c86668017001c028805d000600040e281bf03b200f40e2805d006a0e74030800b0cc5001e028821d02e9001609a80030002001c0028013002a1b4c0c486bd078e061c07880ee802b00d40ca8666802701740008013047200540e281bf007900560028013001e00bc019800300aa08e4000800701c6017409a817500be005410286cf0aba0adc173816d06f607fc1ad803f073213c40868153143612ac06180d5027e052200ac23900ba04d400188f90dd20fbc183809e802700140008003000e017401a81950cc61984005c37b03fe0c1c01840058002000c003813500f200140058021029d002e0ca88090cce0b5402c4005800201e40b48003000e017409a81c5037e076400582b7007a055c16a809102c60012005c26f0fda0f1c005818708ae02840aa86a301de0ab400f4007826a001c00d801300f2017c00a824880270e740c2800902d20adc0bf4007826a004c003839d006a0022003c135002601740ba805f0442005400780070d9a1a2436781a10079001e007805d086223e41d886730a261ba40058045000e19bc11786dc802b00d4058818b00e20442009c079038a0e740c2800903920b5402d401183fa0f0431386bb00aa02ac03e80d880131b840e281c30d25001e0078121009e1a2452a868c800b05040c5804904dd000e0088001000a000c004805705f61de43ba863f000e01aa008c0010006002402b800505f602d43ba8779085a18fc08f82fd05d61be402180770ee1002617c8004800f07240084005800a001c1fa8013002a002400c802186ce1d5a00cc3f50006000431f8775050e10bc37c80850452019401b82f10ee100260028007002a00740028007002a000c3ad83f500260d9c004814b14ae1be43ba863f050e12242798a1709ea) (ReplayFast.packedGroup 3 0x177c5304011947a011400b82dc801f04d40028a570002065c07a87228013001452b800300020024034800f0082002e098818507aa002a007c19703121d1c00e810680170adc1ce800b039220342f285e70429002e39585830b020852004c095110d0016000800b05f600140288007001e00d417e8008801f0bec00d400580160bec00280010306003c0b5816f05561092007c0110002001407c8627082e02ac0018055001e07f41bd804500160bec0ba835d0de61b4401689e106e208fc117822d02050046000800501f2189c20b80ab00060154007804500160bec0c1807902d605bc004894305560c04044400f8766)) (q (ReplayFast.packedGroup 1 0x1a40018001073a015409883d5030a002c00684728013001452b80030002002417d813502620254443800f00220c6c06e839306f6195c17187f10bc2) (ReplayFast.packedGroup 0 0x1400480410002025409b807280030024003800514ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14215 : (runProg 6 (evenMask 217) (s14215,get4 s14215 0) p14215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h82 h84 h86 h88 h106 h108 h110
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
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
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s14215 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5724 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1814 u100 100),(R u110 Z3209 110),Z4680⟩,⟨⟨Z459,(R Z6163 u118 118),Z459,Z459⟩,(R u36 Z2047 36),Z3465,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨(R u79 Z742 79),(R (R Z6721 u68 68) u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u110 Z2389 110),Z3769,(R (R Z5099 u87 87) u120 120)⟩,⟨⟨Z1367,(R (R Z7113 u92 92) u108 108),Z1367,Z1367⟩,(R u127 Z2846 127),(R Z4145 u96 96),(R Z5479 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5825 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u36 Z1837 36),(R u127 Z3256 127),(R Z4746 u72 72)⟩,⟨⟨(R u79 Z543 79),Z6411,(R u79 Z543 79),(R u79 Z543 79)⟩,Z2135,Z3553,(R Z4965 u87 87)⟩,⟨⟨(R u15 Z764 15),(R (R Z6829 u68 68) u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2475 u46 46),Z3848,Z5134⟩,⟨⟨Z1452,(R Z7645 u92 92),Z1452,Z1452⟩,(R u113 Z2958 113),(R (R Z4359 u87 87) u120 120),(R Z5520 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6011 u68 68) u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1937,(R u127 Z3296 127),(R (R Z4804 u72 72) u87 87)⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z6559 u116 116),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,(R Z2237 u108 108),Z3635,Z4993⟩,⟨⟨(R Z1046 u22 22),(R (R Z6867 u68 68) u118 118),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2544 49),Z3885,Z5188⟩,⟨⟨Z1510,(R (R Z7715 u94 94) u116 116),Z1510,Z1510⟩,(R u127 Z3045 127),Z4456,(R Z5557 u90 90)⟩⟩,⟨⟨⟨(R Z376 u24 24),(R Z6079 u70 70),(R Z376 u24 24),(R Z376 u24 24)⟩,Z2029,Z3392,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R u79 Z660 79),(R Z6644 u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u110 Z2326 110),Z3703,Z5043⟩,⟨⟨Z1291,(R Z7001 u70 70),Z1291,Z1291⟩,(R u49 Z2705 49),Z4085,(R (R Z5443 u87 87) u96 96)⟩,⟨⟨(R Z1631 u24 24),(R (R Z7766 u116 116) u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z3120 u92 92) u108 108),(R Z4547 u96 96),(R Z5606 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5749 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u36 Z1822 36),(R u63 Z3235 63),Z4696⟩,⟨⟨(R Z484 u42 42),(R (R Z6250 u83 83) u94 94),(R Z484 u42 42),(R Z484 u42 42)⟩,Z2058,Z3501,(R Z4910 u96 96)⟩,⟨⟨(R u79 Z746 79),(R (R Z6736 u68 68) u92 92),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u110 (R u106 Z2393 106) 110),Z3813,(R Z5103 u90 90)⟩,⟨⟨Z1395,(R (R Z7123 u94 94) u108 108),Z1395,Z1395⟩,(R Z2883 u24 24),Z4155,(R (R Z5503 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5857 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1893,(R u127 Z3263 127),(R Z4750 u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z6455 u92 92),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u110 (R u106 Z2179 106) 110),Z3581,(R Z4970 u90 90)⟩,⟨⟨(R u15 Z768 15),(R Z6839 u68 68),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u110 Z2494 110),Z3864,(R Z5144 u96 96)⟩,⟨⟨Z1465,(R (R Z7657 u92 92) u116 116),Z1465,Z1465⟩,(R Z2989 u42 42),(R (R Z4379 u90 90) u96 96),(R (R Z5529 u90 90) u120 120)⟩⟩,⟨⟨⟨Z251,(R (R Z6023 u68 68) u118 118),Z251,Z251⟩,Z1951,Z3320,(R (R Z4812 u72 72) u87 87)⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z6583 u108 108),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,(R u36 Z2247 36),Z3644,(R Z5006 u96 96)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6882 u68 68) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2594,(R (R Z4008 u72 72) u96 96),(R (R Z5418 u87 87) u90 90)⟩,⟨⟨Z1519,(R Z7736 u108 108),Z1519,Z1519⟩,(R u127 Z3057 127),(R Z4472 u96 96),(R Z5576 u90 90)⟩⟩,⟨⟨⟨Z406,(R (R Z6094 u70 70) u118 118),Z406,Z406⟩,(R u36 Z2035 36),Z3399,(R Z4871 u72 72)⟩,⟨⟨(R Z693 u46 46),(R Z6664 u116 116),(R Z693 u46 46),(R Z693 u46 46)⟩,Z2347,Z3733,(R Z5051 u120 120)⟩,⟨⟨Z1300,(R (R Z7013 u70 70) u116 116),Z1300,Z1300⟩,(R u113 Z2738 113),Z4100,(R Z5452 u87 87)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z7806 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3124,(R Z4552 u96 96),Z5652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5790,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u36 Z1829 36),(R u63 Z3241 63),(R Z4724 u120 120)⟩,⟨⟨Z512,(R (R Z6286 u83 83) u118 118),Z512,Z512⟩,(R (R (R Z2082 u72 72) u100 100) u120 120),Z3519,Z4919⟩,⟨⟨(R u79 Z752 79),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3827,(R (R Z5112 u90 90) u120 120)⟩,⟨⟨Z1401,(R Z7171 u116 116),Z1401,Z1401⟩,(R u49 Z2920 49),Z4184,(R (R Z5507 u87 87) u120 120)⟩⟩,⟨⟨⟨Z152,(R Z5869 u120 120),Z152,Z152⟩,Z1918,(R u63 Z3268 63),(R Z4759 u72 72)⟩,⟨⟨Z579,(R (R Z6514 u94 94) u108 108),Z579,Z579⟩,(R (R u106 Z2186 106) u108 108),Z3614,(R Z4978 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6845 u68 68) u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2524 49),Z3874,Z5160⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z7688 u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R (R Z3013 u90 90) u114 114),(R Z4413 u90 90),(R (R Z5534 u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z6031 u70 70),(R Z272 u22 22),(R Z272 u22 22)⟩,Z1977,Z3327,(R (R Z4821 u72 72) u90 90)⟩,⟨⟨(R u15 Z621 15),Z6607,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u36 Z2251 36),Z3668,(R Z5010 u96 96)⟩,⟨⟨Z1260,(R (R Z6985 u70 70) u94 94),Z1260,Z1260⟩,(R u49 Z2610 49),Z4052,(R (R Z5425 u87 87) u90 90)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R Z7743 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3080,(R Z4517 u96 96),(R Z5582 u90 90)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6130,(R u65 Z434 65),(R u65 Z434 65)⟩,Z2039,Z3434,(R Z4879 u72 72)⟩,⟨⟨(R u15 Z726 15),(R (R Z6683 u108 108) u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u110 (R u106 Z2379 106) 110),Z3758,(R Z5055 u120 120)⟩,⟨⟨Z1341,(R Z7021 u70 70),Z1341,Z1341⟩,Z2767,Z4113,(R (R Z5459 u87 87) u96 96)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7825 u108 108) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3154 127),Z4608,(R Z5661 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5810,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u36 Z1833 36),(R u127 Z3249 127),(R (R Z4737 u72 72) u90 90)⟩,⟨⟨(R u15 Z519 15),(R Z6311 u85 85),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z2104 u42 42),Z3525,(R Z4957 u87 87)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3831,Z5118⟩,⟨⟨Z1410,Z7611,Z1410,Z1410⟩,(R u113 Z2952 113),(R (R Z4328 u87 87) u96 96),(R Z5512 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5966 u68 68) u83 83),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1930,(R u63 Z3272 63),(R Z4767 u72 72)⟩,⟨⟨Z586,Z6546,Z586,Z586⟩,Z2205,Z3618,(R Z4988 u120 120)⟩,⟨⟨Z936,(R (R Z6853 u68 68) u116 116),Z936,Z936⟩,(R u113 Z2535 113),Z3879,Z5164⟩,⟨⟨Z1503,(R Z7697 u94 94),Z1503,Z1503⟩,(R u63 Z3031 63),(R Z4420 u90 90),(R (R Z5540 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z6062 u70 70),(R u15 Z314 15),(R u15 Z314 15)⟩,Z2006,Z3372,(R (R Z4825 u72 72) u90 90)⟩,⟨⟨(R u15 Z634 15),Z6631,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u36 Z2262 36),Z3686,Z5027⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z6994 u70 70),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2658,Z4076,(R (R Z5430 u87 87) u90 90)⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R Z7757 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3094,(R Z4536 u96 96),(R Z5586 u90 90)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6143,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u36 Z2043 36),Z3458,(R Z4894 u72 72)⟩,⟨⟨(R u15 Z732 15),(R (R Z6704 u116 116) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u110 (R u106 Z2385 106) 110),Z3762,(R (R Z5091 u87 87) u96 96)⟩,⟨⟨Z1351,(R (R Z7107 u92 92) u94 94),Z1351,Z1351⟩,(R u63 Z2814 63),(R Z4133 u90 90),(R (R Z5463 u87 87) u96 96)⟩,⟨Z1765,(R Z3198 u46 46),Z4628,(R Z5720 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5741 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1815 u100 100),(R u110 Z3215 110),(R Z4684 u120 120)⟩,⟨⟨Z465,(R (R Z6234 u83 83) u85 85),Z465,Z465⟩,(R u36 Z2048 36),Z3467,(R Z4906 u87 87)⟩,⟨⟨(R u79 Z743 79),(R (R Z6723 u68 68) u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u110 Z2390 110),Z3773,(R Z5100 u87 87)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R (R Z7115 u92 92) u116 116),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,(R u127 Z2849 127),(R Z4147 u96 96),(R Z5480 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5828,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u36 Z1838 36),(R u127 Z3257 127),(R Z4747 u72 72)⟩,⟨⟨(R u79 Z544 79),(R Z6430 u108 108),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u110 (R u106 Z2167 106) 110),Z3572,(R Z4966 u90 90)⟩,⟨⟨(R u15 Z765 15),(R (R Z6832 u68 68) u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2477 u46 46),Z3854,Z5136⟩,⟨⟨Z1455,(R (R Z7647 u92 92) u108 108),Z1455,Z1455⟩,Z2965,(R Z4364 u87 87),(R (R Z5521 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6018 u68 68) u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1940,Z3317,(R (R Z4809 u72 72) u87 87)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z6560 u116 116),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,(R Z2238 u108 108),Z3637,Z5000⟩,⟨⟨(R Z1048 u22 22),(R Z6868 u68 68),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2546 49),Z3886,Z5189⟩,⟨⟨Z1512,(R (R Z7716 u94 94) u118 118),Z1512,Z1512⟩,(R u127 Z3049 127),(R Z4460 u120 120),(R Z5558 u90 90)⟩⟩,⟨⟨⟨(R Z377 u24 24),(R (R Z6082 u70 70) u108 108),(R Z377 u24 24),(R Z377 u24 24)⟩,Z2030,Z3394,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩,⟨⟨Z671,(R Z6647 u118 118),Z671,Z671⟩,(R u110 Z2329 110),Z3706,Z5045⟩,⟨⟨Z1294,(R (R Z7007 u70 70) u118 118),Z1294,Z1294⟩,(R u49 Z2706 49),Z4087,(R Z5445 u87 87)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z7767 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z4548 u96 96),(R Z5607 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5750 u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u36 Z1826 36),(R u63 Z3237 63),Z4704⟩,⟨⟨(R u106 Z489 106),(R Z6254 u83 83),(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z2078 u72 72) u100 100),Z3505,Z4912⟩,⟨⟨(R u79 Z747 79),(R (R Z6737 u68 68) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u110 Z2394 110),Z3817,(R (R Z5104 u90 90) u96 96)⟩,⟨⟨Z1397,(R (R Z7125 u94 94) u116 116),Z1397,Z1397⟩,(R Z2884 u24 24),Z4156,(R Z5504 u87 87)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z5858,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,Z1894,(R u63 Z3265 63),(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R u79 Z557 79),(R Z6494 u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u110 (R u106 Z2180 106) 110),Z3589,(R Z4975 u90 90)⟩,⟨⟨(R u79 Z785 79),(R Z6840 u68 68),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u110 Z2495 110),Z3866,(R (R Z5145 u96 96) u120 120)⟩,⟨⟨Z1470,(R (R Z7668 u92 92) u108 108),Z1470,Z1470⟩,(R Z2990 u42 42),(R Z4388 u90 90),(R Z5530 u90 90)⟩⟩,⟨⟨⟨Z258,(R Z6027 u68 68),Z258,Z258⟩,(R u110 Z1952 110),Z3324,(R (R Z4813 u72 72) u90 90)⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z6592 u116 116),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,Z2248,Z3661,(R Z5007 u96 96)⟩,⟨⟨Z1235,(R Z6894 u70 70),Z1235,Z1235⟩,(R u49 Z2598 49),(R Z4016 u72 72),(R (R Z5419 u87 87) u90 90)⟩,⟨⟨(R Z1525 u22 22),(R Z7738 u116 116),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u127 Z3062 127),Z4492,(R (R Z5578 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z6095 u70 70) u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u36 Z2036 36),Z3412,(R Z4872 u72 72)⟩,⟨⟨(R Z694 u46 46),(R (R Z6679 u108 108) u116 116),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u110 (R u106 Z2375 106) 110),Z3735,Z5052⟩,⟨⟨Z1301,(R Z7016 u70 70),Z1301,Z1301⟩,(R u113 Z2743 113),Z4104,(R Z5453 u87 87)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7810 u108 108) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3127 63),Z4592,(R Z5654 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5791,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u36 Z1830 36),(R u63 Z3244 63),Z4732⟩,⟨⟨(R u15 Z513 15),(R Z6290 u83 83),(R u15 Z513 15),(R u15 Z513 15)⟩,Z2083,Z3521,Z4920⟩,⟨⟨(R u79 Z753 79),(R (R Z6819 u68 68) u92 92),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3828,(R Z5113 u90 90)⟩,⟨⟨Z1404,(R (R Z7567 u92 92) u94 94),Z1404,Z1404⟩,(R u49 Z2921 49),Z4188,(R Z5508 u87 87)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z5870 u120 120),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1919,(R u63 Z3269 63),(R Z4764 u72 72)⟩,⟨⟨Z580,Z6535,Z580,Z580⟩,Z2189,Z3615,(R Z4980 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6846 u68 68) u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2531 113),Z3875,Z5161⟩,⟨⟨(R Z1496 u94 94),(R Z7691 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z3018,(R Z4415 u90 90),(R (R Z5537 u90 90) u96 96)⟩⟩,⟨⟨⟨Z300,(R (R Z6038 u70 70) u83 83),Z300,Z300⟩,Z2001,Z3328,(R (R Z4822 u72 72) u90 90)⟩,⟨⟨(R u15 Z622 15),(R Z6611 u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u36 Z2259 36),Z3672,(R Z5011 u96 96)⟩,⟨⟨Z1273,(R (R Z6986 u70 70) u94 94),Z1273,Z1273⟩,(R u113 Z2632 113),(R Z4064 u87 87),(R (R Z5427 u87 87) u90 90)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R Z7745 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3087,(R Z4519 u96 96),(R Z5583 u90 90)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6131,(R u65 Z437 65),(R u65 Z437 65)⟩,Z2040,Z3437,(R (R Z4880 u72 72) u120 120)⟩,⟨⟨(R u15 Z728 15),(R Z6686 u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u110 (R u106 Z2380 106) 110),Z3759,Z5056⟩,⟨⟨Z1343,(R (R Z7025 u70 70) u118 118),Z1343,Z1343⟩,(R Z2776 u22 22),Z4115,(R (R Z5460 u87 87) u96 96)⟩,⟨⟨Z1712,(R (R Z7847 u108 108) u116 116),Z1712,Z1712⟩,(R u127 Z3166 127),(R Z4612 u120 120),(R Z5662 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5811 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u36 Z1834 36),(R u127 Z3251 127),(R Z4738 u72 72)⟩,⟨⟨(R u15 Z524 15),(R Z6326 u85 85),(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z2105 u42 42),Z3536,(R Z4962 u87 87)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3832,Z5126⟩,⟨⟨Z1413,(R (R Z7633 u92 92) u94 94),Z1413,Z1413⟩,(R u113 Z2953 113),(R Z4336 u87 87),(R Z5517 u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5990 u68 68),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1931,(R u63 Z3273 63),(R (R (R Z4799 u72 72) u87 87) u90 90)⟩,⟨⟨Z587,Z6547,Z587,Z587⟩,Z2214,Z3619,Z4989⟩,⟨⟨(R Z940 u20 20),(R (R Z6861 u68 68) u118 118),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u113 Z2537 113),Z3880,Z5178⟩,⟨⟨Z1504,(R (R Z7702 u94 94) u116 116),Z1504,Z1504⟩,(R u63 Z3035 63),(R Z4428 u96 96),(R (R Z5541 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z6063 u70 70),(R u15 Z317 15),(R u15 Z317 15)⟩,Z2007,Z3375,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z6635 u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2316 u46 46),Z3688,Z5028⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z6995 u70 70),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u36 Z2659 36),(R Z4077 u96 96),(R (R Z5432 u87 87) u96 96)⟩,⟨⟨(R Z1628 u24 24),(R (R Z7760 u108 108) u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3096,(R Z4540 u96 96),(R Z5599 u96 96)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z6150 u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2044,Z3460,(R (R Z4895 u72 72) u120 120)⟩,⟨⟨(R u15 Z735 15),(R Z6707 u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u110 (R u106 Z2386 106) 110),Z3763,(R Z5093 u87 87)⟩,⟨⟨Z1355,(R Z7108 u92 92),Z1355,Z1355⟩,(R u63 Z2815 63),(R Z4135 u90 90),(R Z5476 u87 87)⟩,⟨Z1791,(R Z3200 u46 46),Z4636,(R Z5721 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5747 u96 96) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u36 Z1820 36),(R (R Z3225 u94 94) u118 118),Z4688⟩,⟨⟨Z471,(R Z6242 u83 83),Z471,Z471⟩,(R u36 Z2049 36),Z3498,(R Z4907 u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R Z6724 u68 68) u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u110 (R u106 Z2391 106) 110),Z3774,(R Z5101 u87 87)⟩,⟨⟨(R Z1390 u92 92),(R Z7119 u94 94),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2855 u87 87) u120 120),(R Z4148 u96 96),(R Z5499 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5832 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1873,(R u127 Z3258 127),(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u79 Z545 79),(R Z6440 u116 116),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u110 (R u106 Z2168 106) 110),Z3575,(R Z4967 u90 90)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z6834 u68 68) u94 94) u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2478 u46 46),Z3860,Z5137⟩,⟨⟨Z1456,(R (R Z7649 u92 92) u116 116),Z1456,Z1456⟩,Z2978,(R Z4376 u90 90),(R Z5523 u90 90)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z6019 u68 68) u116 116),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,Z1943,Z3318,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z6566,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z2240 u108 108),Z3639,Z5001⟩,⟨⟨(R Z1151 u24 24),(R (R (R Z6875 u68 68) u108 108) u116 116),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u49 Z2547 49),(R Z3976 u72 72),(R Z5191 u120 120)⟩,⟨⟨Z1513,(R (R (R Z7724 u94 94) u108 108) u116 116),Z1513,Z1513⟩,(R u127 Z3050 127),Z4464,(R Z5564 u90 90)⟩⟩,⟨⟨⟨(R Z378 u24 24),(R (R Z6083 u70 70) u108 108),(R Z378 u24 24),(R Z378 u24 24)⟩,Z2032,Z3395,(R (R Z4857 u72 72) u96 96)⟩,⟨⟨Z677,(R Z6654 u108 108),Z677,Z677⟩,(R u110 Z2330 110),Z3719,Z5047⟩,⟨⟨Z1295,(R Z7010 u70 70),Z1295,Z1295⟩,(R u49 Z2707 49),Z4088,(R Z5450 u87 87)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z7774 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z4549 u96 96),Z5648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5751 u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u36 Z1827 36),(R u63 Z3238 63),Z4716⟩,⟨⟨(R u106 Z498 106),(R Z6255 u83 83),(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R (R Z2079 u72 72) u100 100) u120 120),Z3506,Z4917⟩,⟨⟨(R u79 Z749 79),(R Z6747 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u110 Z2398 110),Z3823,(R Z5106 u90 90)⟩,⟨⟨Z1398,(R Z7156 u118 118),Z1398,Z1398⟩,(R Z2885 u24 24),Z4168,(R Z5505 u87 87)⟩⟩,⟨⟨⟨Z146,(R Z5863 u120 120),Z146,Z146⟩,Z1900,(R u63 Z3266 63),(R (R Z4754 u72 72) u90 90)⟩,⟨⟨Z565,(R Z6495 u94 94),Z565,Z565⟩,(R u110 (R u106 Z2181 106) 110),Z3602,(R (R Z4976 u90 90) u120 120)⟩,⟨⟨(R u79 Z788 79),(R Z6841 u68 68),(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2505 u108 108),Z3868,(R Z5146 u96 96)⟩,⟨⟨Z1471,(R (R Z7670 u92 92) u116 116),Z1471,Z1471⟩,(R u106 Z2997 106),(R Z4400 u90 90),(R Z5531 u90 90)⟩⟩,⟨⟨⟨Z260,(R Z6028 u68 68),Z260,Z260⟩,(R u110 Z1955 110),Z3325,(R (R (R Z4815 u72 72) u90 90) u96 96)⟩,⟨⟨Z618,(R Z6595 u118 118),Z618,Z618⟩,Z2249,Z3665,(R Z5008 u96 96)⟩,⟨⟨Z1236,(R (R Z6975 u70 70) u92 92),Z1236,Z1236⟩,(R u49 Z2607 49),(R Z4028 u72 72),(R (R (R Z5420 u87 87) u90 90) u96 96)⟩,⟨⟨Z1553,(R Z7739 u118 118),Z1553,Z1553⟩,(R u127 Z3063 127),Z4500,(R Z5579 u90 90)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z6098 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u36 Z2037 36),Z3418,(R (R Z4873 u72 72) u120 120)⟩,⟨⟨(R Z695 u46 46),(R (R Z6680 u108 108) u116 116),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u110 Z2376 110),Z3739,Z5053⟩,⟨⟨Z1304,(R (R Z7017 u70 70) u108 108),Z1304,Z1304⟩,(R (R Z2750 u85 85) u118 118),Z4108,(R (R Z5455 u87 87) u96 96)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7815 u116 116) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3128 63),Z4600,(R Z5659 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5807,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u36 Z1831 36),(R u63 Z3247 63),(R Z4733 u72 72)⟩,⟨⟨(R u15 Z517 15),(R (R Z6306 u85 85) u94 94),(R u15 Z517 15),(R u15 Z517 15)⟩,Z2095,Z3522,(R (R Z4952 u87 87) u90 90)⟩,⟨⟨(R u79 Z757 79),(R (R Z6822 u68 68) u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3829,(R Z5114 u90 90)⟩,⟨⟨Z1406,(R Z7579 u94 94),Z1406,Z1406⟩,(R u49 Z2927 49),(R Z4320 u87 87),(R Z5509 u90 90)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5935 u108 108),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1922,(R u63 Z3270 63),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨Z581,Z6539,Z581,Z581⟩,Z2191,Z3616,Z4982⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6847 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2532 113),Z3876,(R Z5162 u120 120)⟩,⟨⟨(R (R Z1497 u85 85) u94 94),(R (R Z7692 u94 94) u108 108),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u63 Z3024 63),(R Z4417 u90 90),(R (R Z5538 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6054 u70 70) u92 92),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2002,Z3335,(R (R (R Z4823 u72 72) u90 90) u120 120)⟩,⟨⟨(R u15 Z630 15),(R Z6620 u116 116),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u36 Z2260 36),Z3680,Z5025⟩,⟨⟨Z1274,(R (R (R Z6987 u70 70) u94 94) u108 108),Z1274,Z1274⟩,(R u113 Z2634 113),(R Z4068 u90 90),(R (R (R Z5428 u87 87) u90 90) u120 120)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R Z7749 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3092,(R Z4520 u96 96),(R (R Z5584 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z6135,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u36 Z2041 36),Z3452,(R Z4890 u72 72)⟩,⟨⟨(R u15 Z730 15),(R Z6687 u108 108),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u110 (R u106 Z2381 106) 110),Z3760,(R (R Z5088 u87 87) u90 90)⟩,⟨⟨Z1349,(R (R (R Z7029 u70 70) u108 108) u118 118),Z1349,Z1349⟩,(R Z2778 u22 22),Z4116,(R (R (R Z5461 u87 87) u96 96) u120 120)⟩,⟨(R Z1737 u42 42),Z3177,Z4616,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5815 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u36 Z1835 36),(R u127 Z3252 127),(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u15 Z531 15),(R (R Z6330 u85 85) u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z2108 u42 42),Z3542,(R (R Z4963 u87 87) u120 120)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3842,(R Z5127 u96 96)⟩,⟨⟨(R Z1418 u20 20),(R (R (R Z7638 u92 92) u94 94) u108 108),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R u113 Z2955 113),(R Z4348 u87 87),(R (R Z5518 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5991 u68 68),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1934,(R u63 Z3274 63),(R (R Z4801 u72 72) u87 87)⟩,⟨⟨Z590,(R Z6551 u108 108),Z590,Z590⟩,Z2231,Z3620,Z4990⟩,⟨⟨(R Z941 u20 20),(R (R Z6864 u68 68) u108 108),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3881,Z5183⟩,⟨⟨Z1506,(R Z7706 u94 94),Z1506,Z1506⟩,(R u63 Z3036 63),Z4436,(R Z5555 u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6071 u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,Z2013,Z3378,(R Z4836 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z6636 u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2318 u46 46),Z3699,Z5032⟩,⟨⟨(R Z1287 u81 81),(R (R Z6996 u70 70) u108 108),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u36 Z2664 36),(R Z4079 u96 96),(R (R Z5440 u87 87) u120 120)⟩,⟨⟨Z1629,(R (R Z7761 u108 108) u118 118),Z1629,Z1629⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4544 u96 96) u120 120),(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z6151 u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2045,Z3462,(R (R Z4898 u72 72) u120 120)⟩,⟨⟨(R u15 Z739 15),(R Z6708 u116 116),(R u15 Z739 15),(R u15 Z739 15)⟩,(R u110 (R u106 Z2387 106) 110),Z3764,(R Z5097 u87 87)⟩,⟨⟨Z1356,(R Z7110 u92 92),Z1356,Z1356⟩,(R u63 Z2824 63),(R Z4136 u90 90),(R Z5477 u87 87)⟩,⟨(R Z1812 u100 100),(R Z3201 u46 46),Z4644,(R (R Z5722 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5748 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u36 Z1821 36),(R u63 Z3234 63),Z4692⟩,⟨⟨(R Z483 u42 42),(R (R Z6246 u83 83) u92 92),(R Z483 u42 42),(R Z483 u42 42)⟩,Z2050,Z3500,Z4908⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u110 (R u106 Z2392 106) 110),Z3810,(R Z5102 u90 90)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),(R Z7122 u94 94),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R Z2882 u24 24),Z4153,(R (R Z5500 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5856,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1892,(R u127 Z3259 127),(R Z4749 u72 72)⟩,⟨⟨(R u79 Z550 79),(R Z6454 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u110 (R u106 Z2169 106) 110),Z3578,(R (R Z4968 u90 90) u96 96)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2479,Z3861,(R Z5139 u96 96)⟩,⟨⟨Z1464,(R (R Z7655 u92 92) u108 108),Z1464,Z1464⟩,Z2987,(R (R Z4377 u90 90) u96 96),(R Z5528 u90 90)⟩⟩,⟨⟨⟨Z249,(R (R Z6020 u68 68) u116 116),Z249,Z249⟩,(R Z1950 u46 46),Z3319,(R (R Z4811 u72 72) u87 87)⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z6579,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,Z2241,Z3641,(R Z5003 u96 96)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6877 u68 68) u108 108),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2549 49),(R Z4000 u72 72),Z5192⟩,⟨⟨Z1516,Z7733,Z1516,Z1516⟩,(R u127 Z3051 127),Z4468,(R (R Z5574 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z379 u24 24),(R (R Z6092 u70 70) u116 116),(R Z379 u24 24),(R Z379 u24 24)⟩,Z2034,Z3397,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨Z688,(R Z6655 u108 108),Z688,Z688⟩,Z2339,Z3721,Z5049⟩,⟨⟨Z1298,(R (R Z7011 u70 70) u108 108),Z1298,Z1298⟩,(R u49 Z2719 49),Z4092,(R (R Z5451 u87 87) u120 120)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7788 u108 108) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z4551 u96 96),(R Z5650 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5752 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u36 Z1828 36),(R u63 Z3239 63),Z4720⟩,⟨⟨(R (R Z506 u66 66) u90 90),(R (R Z6284 u83 83) u116 116),(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,(R (R (R Z2081 u72 72) u100 100) u120 120),Z3517,(R Z4918 u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6781 u68 68) u85 85) u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3826,(R Z5111 u90 90)⟩,⟨⟨Z1400,(R Z7166 u108 108),Z1400,Z1400⟩,Z2912,Z4176,(R (R Z5506 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z5865,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1901,(R u63 Z3267 63),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z573,(R Z6503 u94 94),Z573,Z573⟩,(R u106 Z2182 106),Z3613,(R Z4977 u90 90)⟩,⟨⟨(R u79 Z791 79),(R (R Z6843 u68 68) u108 108),(R u79 Z791 79),(R u79 Z791 79)⟩,(R u49 Z2518 49),Z3873,(R Z5147 u96 96)⟩,⟨⟨(R (R Z1494 u85 85) u94 94),(R (R (R Z7679 u92 92) u108 108) u116 116),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u106 Z3003 106),(R Z4408 u90 90),(R (R Z5533 u90 90) u96 96)⟩⟩,⟨⟨⟨Z262,(R Z6030 u70 70),Z262,Z262⟩,(R u110 Z1961 110),Z3326,(R (R Z4817 u72 72) u90 90)⟩,⟨⟨(R u15 Z619 15),Z6603,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u36 Z2250 36),Z3666,(R (R Z5009 u96 96) u120 120)⟩,⟨⟨Z1259,(R (R Z6983 u70 70) u94 94),Z1259,Z1259⟩,(R u49 Z2609 49),(R Z4044 u72 72),(R (R Z5422 u87 87) u90 90)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),Z7742,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3071,Z4508,(R (R Z5581 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z6106 u83 83),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2038,Z3420,(R Z4877 u72 72)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z6682 u108 108) u118 118),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R u110 Z2378 110),Z3756,(R Z5054 u120 120)⟩,⟨⟨Z1307,(R (R Z7020 u70 70) u118 118),Z1307,Z1307⟩,Z2756,(R Z4112 u120 120),(R (R Z5458 u87 87) u96 96)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7824 u108 108) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3140 63),Z4604,(R (R Z5660 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5808 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u36 Z1832 36),(R u127 Z3248 127),(R (R Z4736 u72 72) u87 87)⟩,⟨⟨(R u15 Z518 15),(R Z6310 u85 85),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2096,Z3524,(R (R Z4955 u87 87) u96 96)⟩,⟨⟨(R u15 Z759 15),(R (R Z6823 u68 68) u92 92),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u127 (R u79 Z2437 79) 127),Z3830,(R Z5116 u96 96)⟩,⟨⟨Z1407,(R Z7582 u94 94),Z1407,Z1407⟩,(R u113 Z2947 113),(R (R Z4327 u87 87) u96 96),(R (R Z5510 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5955 u68 68) u70 70),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1924,(R u63 Z3271 63),(R Z4766 u72 72)⟩,⟨⟨Z585,Z6543,Z585,Z585⟩,Z2192,Z3617,Z4987⟩,⟨⟨Z935,(R (R Z6851 u68 68) u108 108),Z935,Z935⟩,(R u113 Z2534 113),Z3878,Z5163⟩,⟨⟨Z1501,(R (R Z7694 u94 94) u116 116),Z1501,Z1501⟩,(R u63 Z3025 63),(R Z4419 u90 90),(R (R (R Z5539 u90 90) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6058 u70 70) u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,Z2004,Z3341,(R (R Z4824 u72 72) u90 90)⟩,⟨⟨(R u15 Z631 15),(R Z6623 u118 118),(R u15 Z631 15),(R u15 Z631 15)⟩,Z2261,Z3684,(R Z5026 u120 120)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z6992 u70 70),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2652,Z4072,(R (R Z5429 u87 87) u90 90)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R Z7751 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3093,(R Z4532 u96 96),(R (R Z5585 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z6139,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u36 Z2042 36),Z3456,(R (R Z4891 u72 72) u120 120)⟩,⟨⟨(R u15 Z731 15),(R (R Z6703 u116 116) u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u110 Z2384 110),Z3761,(R Z5090 u87 87)⟩,⟨⟨Z1350,(R (R (R Z7034 u70 70) u116 116) u118 118),Z1350,Z1350⟩,(R u63 Z2811 63),Z4120,(R (R Z5462 u87 87) u96 96)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z3195,Z4620,(R Z5719 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5824,Z88,Z88⟩,(R u36 Z1836 36),(R u127 Z3253 127),(R Z4742 u72 72)⟩,⟨⟨(R u79 Z539 79),Z6410,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u106 Z2110 106),Z3543,(R Z4964 u87 87)⟩,⟨⟨(R u15 Z763 15),(R (R Z6828 u68 68) u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2454,Z3847,Z5129⟩,⟨⟨Z1447,(R Z7643 u92 92),Z1447,Z1447⟩,(R u113 Z2956 113),(R (R Z4357 u87 87) u120 120),(R Z5519 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5992 u68 68),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1936,(R u127 Z3291 127),(R (R (R Z4802 u72 72) u87 87) u96 96)⟩,⟨⟨Z591,(R Z6552 u108 108),Z591,Z591⟩,(R Z2236 u108 108),Z3632,(R Z4991 u96 96)⟩,⟨⟨Z1038,(R (R Z6866 u68 68) u116 116),Z1038,Z1038⟩,(R u49 Z2542 49),Z3883,(R Z5187 u120 120)⟩,⟨⟨Z1507,(R (R Z7713 u94 94) u108 108),Z1507,Z1507⟩,(R u63 Z3037 63),Z4448,(R (R Z5556 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z374 u24 24),(R Z6075 u70 70),(R Z374 u24 24),(R Z374 u24 24)⟩,Z2028,Z3380,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R u79 Z658 79),(R Z6643 u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z2319 u46 46),Z3701,Z5034⟩,⟨⟨Z1289,(R (R Z6998 u70 70) u116 116),Z1289,Z1289⟩,Z2700,(R Z4080 u96 96),(R Z5441 u87 87)⟩,⟨⟨(R Z1630 u24 24),(R Z7762 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z3119 u92 92) u116 116),(R Z4545 u96 96),(R (R Z5605 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z6160 u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2046,Z3464,(R Z4900 u72 72)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6719 u68 68) u70 70) u92 92),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u110 Z2388 110),Z3765,(R Z5098 u87 87)⟩,⟨⟨Z1364,(R Z7111 u92 92),Z1364,Z1364⟩,(R u63 Z2826 63),Z4140,(R (R Z5478 u87 87) u120 120)⟩,⟨(R Z1813 u100 100),(R Z3203 u46 46),Z4676,(R Z5723 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14215 ok14215)
