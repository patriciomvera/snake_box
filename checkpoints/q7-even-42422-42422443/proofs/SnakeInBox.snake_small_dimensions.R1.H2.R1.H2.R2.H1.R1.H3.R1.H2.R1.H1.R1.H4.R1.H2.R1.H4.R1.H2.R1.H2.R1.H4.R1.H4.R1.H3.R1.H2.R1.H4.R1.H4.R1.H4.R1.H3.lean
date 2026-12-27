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
private def s33715 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326265) (lf 7674674271766769500168) (lf 90117)) (node (lf 1335331) (lf 1008905279020490804) (lf 1044932977064706098) (lf 1335331)) (node (lf 963883583311200390) (lf 85766202310684) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250155) (lf 860285394758287372) (lf 16846250155) (lf 16846250155))) (node (node (lf 83572078723204) (lf 3342691) (lf 828739305035202572) (lf 83572078723204)) (node (lf 1351821) (lf 963882483530252364) (lf 114354712870980) (lf 1351821)) (node (lf 114912858267791) (lf 1008908577555300398) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147479) (lf 891802892548751396) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 98960543219728) (lf 127550328700948) (lf 5570256915)) (node (lf 846777897163571364) (lf 98959536537616) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136354475983000) (lf 837769590544482358) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599021) (lf 105015977476156) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361547) (lf 85766403784732) (lf 891802893958037540) (lf 10537361547)) (node (lf 138001260109995) (lf 6715317487938654404632) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 1135019264605814860) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 129749620613202) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3178821) (lf 1062924286098440200) (lf 1597575)) (node (lf 1351813) (lf 927841589735833654) (lf 101160573239352) (lf 1351813)) (node (lf 1663051) (lf 819740898383806492) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 1044912086343999500) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 3309941) (lf 8560199054298754662412) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 1008923977362178134) (lf 1044943972181098566) (lf 91277957943849737030778894)) (node (lf 7583965263) (lf 1135019264605519918) (lf 7583965263) (lf 7583965263)) (node (lf 16577650871) (lf 860288695038050342) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931263069331460) (lf 123158389325840) (lf 129750157590548) (lf 10182836931263069331460)) (node (lf 65424633159703) (lf 981883680853491728) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794205) (lf 1116992771199991862) (lf 1794205) (lf 1794205)) (node (lf 974911) (lf 114354578554943) (lf 974911) (lf 974911))) (node (node (lf 10478020867438799962132) (lf 1116999920441557020) (lf 801731997700866086) (lf 10478020867438799962132)) (node (lf 68723839311901) (lf 1134990677302951960) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 9298276029010826690656) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 7305541231908302716936) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 74774575988744) (lf 4630683653)) (node (lf 15637733541) (lf 963877535123947578) (lf 1062950674914705464) (lf 15637733541)) (node (lf 8634004080183119200394) (lf 7896125283639350624284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722695761) (lf 122608163454996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472331) (lf 3539325) (lf 936838887815544852) (lf 13758472331)) (node (lf 102816485367955) (lf 1117015863829921888) (lf 1062977062656868434) (lf 102816485367955)) (node (lf 123159329751244) (lf 9297978767246163886132) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018041) (lf 860290894329774122) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159239) (lf 83567380529176) (lf 8707628904894762926116) (lf 12282159239)) (node (lf 66524816023607) (lf 112155286831120) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 9298167921729048674362) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 1004413780866187334) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 117660831105070) (lf 891803993469665318) (lf 188431)) (node (lf 1564735) (lf 9150404799263056248856) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 860278797419986952) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 74774575480840) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 7674584201973245181964) (lf 13355786375)) (node (lf 1400875) (lf 119859854393408) (lf 936852084371357756) (lf 1400875)) (node (lf 14027432139) (lf 98960341893166) (lf 14027432139) (lf 14027432139)) (node (lf 16846315699) (lf 7785406484) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 100066497421366) (lf 891813885987192852) (lf 9346855575561)) (node (lf 64325524299827) (lf 918817891967762448) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003799) (lf 8265060178308352278580) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846250171) (lf 846777891391242296) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393367) (lf 1116982327987077144) (lf 828752499174735908) (lf 12416393367)) (node (lf 16711622837) (lf 1135020364117164048) (lf 16711622837) (lf 16711622837)) (node (lf 1843361) (lf 123152819290176) (lf 1843361) (lf 1843361)) (node (lf 3187075) (lf 1044957722653294666) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 837768491234181172) (lf 93466273546282) (lf 1564815)) (node (lf 614467) (lf 9298077831044803428376) (lf 614467) (lf 614467)) (node (lf 136355080093924) (lf 122604673974280) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359023) (lf 747672312719130632) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 846751501300236296) (lf 155659)) (node (lf 417827) (lf 1116991671687872547) (lf 891810590539431986) (lf 417827)) (node (lf 5436399685) (lf 85769423536156) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930667) (lf 76972189843468) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885787659) (lf 3244397) (lf 8707709956493916209164) (lf 2885787659)) (node (lf 1941645) (lf 112161125695564) (lf 127550328815684) (lf 1941645)) (node (lf 131405532684431) (lf 112155286831150) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798679) (lf 936838888822538276) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 102265520603152) (lf 108857154650132) (lf 12013756563)) (node (lf 103366241173668) (lf 112155286683664) (lf 103366241173668) (lf 103366241173668)) (node (lf 12765696389844703002698) (lf 981884780365217846) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304224653501) (lf 105015977590844) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111123) (lf 918820090991370268) (lf 8560226089090658467876) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 8264843990133075312664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 8265123242996786741326) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 1062977062656868447) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3293509) (lf 891787498513547272) (lf 1335443)) (node (lf 30239724199943) (lf 1008913531129298998) (lf 7674737348549831868472) (lf 30239724199943)) (node (lf 99740291233317385855918146) (lf 9297978754052024352796) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 105012756643852) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3375481) (lf 8560226075896518934540) (lf 15944059559947)) (node (lf 63225610018867) (lf 1117010368419266646) (lf 8560226109981379395658) (lf 63225610018867)) (node (lf 62127843434513) (lf 1117015860944044078) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528440295481) (lf 105014501081126) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 136352529055760) (lf 747687702660694052) (lf 3691192343)) (node (lf 135802102669491) (lf 1135006070465789968) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843405) (lf 1008908577555349562) (lf 1843405) (lf 1843405)) (node (lf 2105591) (lf 12818464836) (lf 2105591) (lf 2105591))) (node (node (lf 10537361549) (lf 107214463729710) (lf 846767993974652966) (lf 10537361549)) (node (lf 11658900736126696767516) (lf 7527082313574408159256) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15906709733) (lf 127558314950719) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 630578722407284744) (lf 3391773) (lf 3391773)))) (node (node (node (lf 90169349832837) (lf 3490127) (lf 738667307118788620) (lf 90169349832837)) (node (lf 12416508041) (lf 1008913531397734458) (lf 1044938474622844988) (lf 12416508041)) (node (lf 44535388921925) (lf 9298077833243826683932) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323209296) (lf 108864469516308) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918820095354028164) (lf 3441023) (lf 91264028819476) (lf 918820095354028164)) (node (lf 6863008549520194945170) (lf 136350381572208) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15034097870) (lf 837768494254080052) (lf 15034097870) (lf 15034097870)) (node (lf 8389615731) (lf 105014769631274) (lf 8389615731) (lf 8389615731))) (node (node (lf 1253401) (lf 918817891968114712) (lf 801730898189238308) (lf 1253401)) (node (lf 66524279119897) (lf 7516717072) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 981896874993221696) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 122608834723910) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319067) (lf 123156241842222) (lf 6936777505910978658346) (lf 1319067)) (node (lf 516143) (lf 9150422813661565763608) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 860290892048072712) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 6789140484234552836104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 6936723446222775697420) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 10939662400) (lf 1062952873937961020) (lf 10994736881380318601250)) (node (lf 130305886871693) (lf 1008905279020367918) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867061) (lf 860280998322323492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907356971112272592904) (lf 119857706909763) (lf 101162854842388) (lf 82209907356971112272592904)) (node (lf 33538930286629) (lf 1116976278524854288) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430036119) (lf 927840486801653812) (lf 14430036119) (lf 14430036119)) (node (lf 68727732084845) (lf 101161445654584) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302635278472) (lf 1135014318682636312) (lf 846766897684250660) (lf 828750302635278472)) (node (lf 33539064487979) (lf 1135024762163740688) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 138546787516480) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 111058459811914) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 98960543318068) (lf 891806192492920874) (lf 2214830097)) (node (lf 5167947781) (lf 9298086838244058185752) (lf 5167947781) (lf 5167947781)) (node (lf 7315742795) (lf 1062954524547579912) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 7305676339897124077576) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8560136001704948105224) (lf 1106053)) (node (lf 1466531) (lf 1135006070465912884) (lf 846777889579302968) (lf 1466531)) (node (lf 5436399625) (lf 6862999529118679597084) (lf 5436399625) (lf 5436399625)) (node (lf 13429788193594314408036) (lf 1004411577950584844) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 3408241) (lf 936825693676273676) (lf 5033517067)) (node (lf 1062952877562298508) (lf 1135019267223158860) (lf 127551134302276) (lf 1062952877562298508)) (node (lf 8781650092566125265038) (lf 123151745286190) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130803) (lf 1044940127917113380) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496389) (lf 112161125400592) (lf 1044946171204288532) (lf 15944596496389)) (node (lf 31339772796951) (lf 136347495284752) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698504347) (lf 1135007169977516086) (lf 14698504347) (lf 14698504347)) (node (lf 1056891) (lf 103361878417468) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 8707908128071660404772) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 810731499300438040) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 8265123247394833252438) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 127558315049064) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3490121) (lf 7674755336560062316552) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1116999922186387510) (lf 7674755362948341383224) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 837755300114546716) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960495) (lf 122606552645652) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143965709) (lf 3539321) (lf 1044912087149379596) (lf 42333143965709)) (node (lf 92484965266054652776169490) (lf 1008926174237950042) (lf 8707908148962381332554) (lf 92484965266054652776169490)) (node (lf 62128917192781) (lf 1135043453861691438) (lf 62128917192781) (lf 62128917192781)) (node (lf 113643749955258445950943288) (lf 1004411579695415334) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659591) (lf 89620398587928) (lf 8707610890496253411364) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 100063074762768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101173917) (lf 8265060181606887161914) (lf 15101173917) (lf 15101173917)) (node (lf 2056439) (lf 127550328922180) (lf 2056439) (lf 2056439))) (node (node (lf 12684861581) (lf 107214866432046) (lf 846767997195878438) (lf 12684861581)) (node (lf 139100906021045) (lf 9150395792063801491480) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449944167) (lf 860264503768612872) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 801715503818244104) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 936825693675880460) (lf 4764803079)) (node (lf 12416491657) (lf 1135009371618508858) (lf 8560181066288524214332) (lf 12416491657)) (node (lf 42336231399437) (lf 1008892085954936860) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255348851) (lf 114355585286164) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 13086515216) (lf 846774590507466772) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1135043456478969976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63227757748243) (lf 927840484519837748) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255135803) (lf 93466273767466) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 801730901410463780) (lf 31337759285257)) (node (lf 11511308765289750364184) (lf 963882476215304208) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1843297) (lf 1135019264605519936) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 1062958376529264710) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 10939662382) (lf 828755797709619242) (lf 1826977)) (node (lf 11806208975238779568160) (lf 1008889885857677336) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161895) (lf 891817738707189768) (lf 7584161895) (lf 7584161895)) (node (lf 3309863) (lf 7453223270889304653832) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677795335) (lf 3490145) (lf 765688907030675468) (lf 1677795335)) (node (lf 15772115115) (lf 136347495456832) (lf 1044943972181000260) (lf 15772115115)) (node (lf 1695823) (lf 837769590141796398) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389300) (lf 1004403882979688484) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10035389081661512712200) (lf 138549404860483) (lf 936852081955274772) (lf 10035389081661512712200)) (node (lf 64325255864357) (lf 837755296490422288) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761433) (lf 9298122882434240004148) (lf 1761433) (lf 1761433)) (node (lf 70926889558077) (lf 105015709155384) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959660571) (lf 810733699330375708) (lf 90165456961572) (lf 3959660571)) (node (lf 67623924949035) (lf 123152819290128) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 8043744298613848326220) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1062963874087403600) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 927840490224205876) (lf 8707691962986127622194) (lf 4362346521)) (node (lf 6912925767) (lf 9150593950447406153752) (lf 6912925767) (lf 6912925767)) (node (lf 7181262891) (lf 74774576095240) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 6936777487219280986120) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 909801896486141960) (lf 1597573)) (node (lf 1315106069256880132) (lf 100066497396790) (lf 846777892800528440) (lf 1315106069256880132)) (node (lf 7046995977) (lf 8264952078723155656732) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314358860) (lf 936825694683004940) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624254603) (lf 3506545) (lf 76973599129612) (lf 13624254603)) (node (lf 61026049777679) (lf 113260637323342) (lf 936857579647795270) (lf 61026049777679)) (node (lf 53331750412365) (lf 981896874993221678) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880279) (lf 105014367256612) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 117660831105040) (lf 1062963868517138452) (lf 10182728842672787832836)) (node (lf 65424767508503) (lf 98960341893136) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980386011) (lf 8265123229802647207990) (lf 16980386011) (lf 16980386011)) (node (lf 1007735) (lf 122608834625604) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 89620667564060) (lf 7305676356389798494246) (lf 18143888187405)) (node (lf 68723570860085) (lf 918817891967942680) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 1008926170815397978) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 6051162634893771505672) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 8560226073697495678984) (lf 1409392645)) (node (lf 1035927981061849222) (lf 107214866481210) (lf 8560226100085774745656) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1008892084880932892) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 105015306240020) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461066) (lf 3391869) (lf 828752495148040212) (lf 9887797112474236461066)) (node (lf 92487031319406406267060242) (lf 1117012567442522202) (lf 1062963868517154896) (lf 92487031319406406267060242)) (node (lf 6510223377) (lf 7600878312461798129716) (lf 6510223377) (lf 6510223377)) (node (lf 13872528070710125199416) (lf 1044957720237375526) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 7305676355290286866468) (lf 12282175639)) (node (lf 35737953558581) (lf 927843783054671888) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072733) (lf 927843785336537146) (lf 2072733) (lf 2072733)) (node (lf 2023647) (lf 129757338239044) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 13086752814) (lf 1062940778772856870) (lf 270351)) (node (lf 12685058205) (lf 7527091320773662916632) (lf 12685058205) (lf 12685058205)) (node (lf 7986798663) (lf 122604673466376) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 891787497707831304) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 6789140486433576091660) (lf 79187223900077411688054791)) (node (lf 1908921) (lf 113260637044800) (lf 909830486607085628) (lf 1908921)) (node (lf 59928820162573) (lf 1134992876326748188) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986896947) (lf 127550328922132) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 89620667195420) (lf 1044932977064558612) (lf 5301985295)) (node (lf 31339638579221) (lf 810731499300257808) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512453668770955282) (lf 98963563216948) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980598971) (lf 105015306387506) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428896601853558792) (lf 1008913529116033048) (lf 7674674287159932289060) (lf 10330428896601853558792)) (node (lf 12416639129) (lf 1135019264605519888) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450596896) (lf 1117010363385823296) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050873) (lf 1004417079669555274) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 138549404860462) (lf 909820588183814186) (lf 1826971)) (node (lf 11806492703664705568800) (lf 7600977376260437671960) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 936853734980976648) (lf 8121098345) (lf 8121098345)) (node (lf 3244331) (lf 8707601867903835865096) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1677860873) (lf 3195235) (lf 828739301813977100) (lf 1677860873)) (node (lf 1400973) (lf 138546787147840) (lf 111056177938500) (lf 1400973)) (node (lf 100949364644900102929432590) (lf 1116992771199516718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250566708) (lf 105014366863396) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 107212852920336) (lf 108856349327380) (lf 3422724115)) (node (lf 64325524299797) (lf 1008892084880637968) (lf 64325524299797) (lf 64325524299797)) (node (lf 2040033) (lf 9298167918430513791028) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619388) (lf 1062954527768805432) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3959644171) (lf 837759151358033948) (lf 7674737337554715590692) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 138546787516432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 1008918474234003532) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 122609506091088) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 981883685752750132) (lf 8707709977384637136946) (lf 6510092321)) (node (lf 127008023109831) (lf 9298275989428408090648) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 860277698176778252) (lf 15906726059) (lf 15906726059)) (node (lf 3178809) (lf 801715508247674888) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8560117987306438590472) (lf 155653)) (node (lf 303139) (lf 1008913530995081268) (lf 1062947375842623538) (lf 303139)) (node (lf 1035941177349128326) (lf 918820090991198236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 860288693293219852) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3211625) (lf 846753700323491852) (lf 1138699)) (node (lf 1941669) (lf 981896879892283468) (lf 1044949469739221060) (lf 1941669)) (node (lf 131405666967695) (lf 102262098051118) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147447) (lf 1004411579561197604) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 107214463729680) (lf 129749620391956) (lf 5570453523)) (node (lf 846777897163571364) (lf 100059182383120) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 7527109351664846848054) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 103360468910140) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550643867) (lf 107212853215260) (lf 7674755351953225105444) (lf 12550643867)) (node (lf 138001260109979) (lf 6862891440528599253016) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 9298276018015710412876) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 12818743378) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3195205) (lf 74774575874056) (lf 1204363)) (node (lf 1876133) (lf 963877534855512118) (lf 1044936275599589432) (lf 1876133)) (node (lf 50033081294923) (lf 7527091322972686172188) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980484301) (lf 1044957718492545036) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624500363) (lf 3342709) (lf 8707773006888699510796) (lf 13624500363)) (node (lf 1466419) (lf 117658683834454) (lf 8707908146763358076998) (lf 1466419)) (node (lf 5436465169) (lf 1008926169741606958) (lf 5436465169) (lf 5436465169)) (node (lf 9150697582724241866934) (lf 1004403883113906214) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 10939662352) (lf 6567788577942053109796) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1008905279020367888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980336845) (lf 1135007169977909302) (lf 16980336845) (lf 16980336845)) (node (lf 909407) (lf 114362027737156) (lf 909407) (lf 909407))) (node (node (lf 10478020867438799962124) (lf 1134996726765027356) (lf 6936804525309719674918) (lf 10478020867438799962124)) (node (lf 68723570810909) (lf 6715425574329711493144) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 1135043453861691504) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 7674476113383164837896) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 8707908112678497615880) (lf 4630814725)) (node (lf 1515687) (lf 981886984287633466) (lf 891816085010546748) (lf 1515687)) (node (lf 8634058123378647646346) (lf 8265060165114212745244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 12818350100) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 3359103) (lf 1044925280483049492) (lf 10537246853)) (node (lf 133603213615283) (lf 1117015865977405536) (lf 1062977063193772136) (lf 133603213615283)) (node (lf 123159329751244) (lf 837768491032854580) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712016057) (lf 105014769516586) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642887) (lf 107212584779800) (lf 765702104391434276) (lf 14429642887)) (node (lf 66524279136281) (lf 113254932676624) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 1135009369001164858) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 1004417079401119814) (lf 2105473) (lf 2105473))) (node (node (lf 516119) (lf 119857706909742) (lf 8560226090190170095654) (lf 516119)) (node (lf 532543) (lf 9297978751853001097240) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1004393985495842824) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 6125057697579801018376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 8560027917512914272268) (lf 13355835527)) (node (lf 32438747488267) (lf 123156241842240) (lf 1044938474622959676) (lf 32438747488267)) (node (lf 114912724082829) (lf 918833285130780718) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867123) (lf 14966226964) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18143082815497) (lf 10939293760) (lf 936849882931986452) (lf 18143082815497)) (node (lf 29140480991253) (lf 981868287690473488) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617996332616565440534) (lf 918833287546896436) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846119099) (lf 1004406083345154104) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780617) (lf 1116976278525206552) (lf 846766894463025188) (lf 10805780617)) (node (lf 16711622809) (lf 981902372551442448) (lf 16711622809) (lf 16711622809)) (node (lf 17248821457) (lf 1117015860944044096) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 1062960575552520266) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 878304193998700596) (lf 7674737340853250474026) (lf 8191210140627507527822)) (node (lf 680003) (lf 8265069170114444247064) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1044940126038065160) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 6789167505832317108232) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 7305757404690416893960) (lf 548875)) (node (lf 1351843) (lf 1116991671687995444) (lf 8560226096787239862322) (lf 1351843)) (node (lf 7047012421) (lf 1116978477548290076) (lf 7047012421) (lf 7047012421)) (node (lf 68726792478797) (lf 122604942295052) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033271307) (lf 3342701) (lf 846753703544717324) (lf 5033271307)) (node (lf 12684927117) (lf 112157702848579) (lf 129749620506692) (lf 12684927117)) (node (lf 8781650092566125297862) (lf 113254932676654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 1004417077119418404) (lf 7986798647) (lf 7986798647))) (node (node (lf 97866870866067) (lf 107214866432016) (lf 1044943972181000212) (lf 97866870866067)) (node (lf 103366442524836) (lf 119852807602192) (lf 103366442524836) (lf 103366442524836)) (node (lf 12765696389844703002650) (lf 1008906378532094006) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249050813) (lf 1044940129527726140) (lf 17249050813) (lf 17249050813))) (node (node (lf 12550627467) (lf 927831143905607708) (lf 8707800041680603316260) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 702645112269930520) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1008919573745631310) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 1062977070374420584) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3342661) (lf 8560181037701221892104) (lf 1597587)) (node (lf 56628540203047) (lf 100066497790006) (lf 8560181064089500958776) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 837755296893321244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 76973599350796) (lf 7584211047) (lf 7584211047))) (node (node (lf 42332338626571) (lf 3424633) (lf 8707800028486463782924) (lf 42332338626571)) (node (lf 63225475784723) (lf 1135024764781297750) (lf 8707800062571324244042) (lf 63225475784723)) (node (lf 6510223437) (lf 1135030259721961518) (lf 6510223437) (lf 6510223437)) (node (lf 70926621122617) (lf 91265841004582) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838675991) (lf 138549404860432) (lf 7305658340891777351716) (lf 5838675991)) (node (lf 135801968418983) (lf 100059853537296) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072801) (lf 102262098100282) (lf 2072801) (lf 2072801)) (node (lf 2105583) (lf 6376013892) (lf 2105583) (lf 2105583))) (node (node (lf 12684861595) (lf 100066497314862) (lf 7674692302657953431590) (lf 12684861595)) (node (lf 11658900734477227950108) (lf 7600869289869380583448) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638241445) (lf 127556167467103) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 738665108095533064) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3162451) (lf 828739301008375820) (lf 1105927)) (node (lf 1515685) (lf 102265521045562) (lf 1062952873400762428) (lf 1515685)) (node (lf 59928820162635) (lf 8265069172313467502620) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132188991568) (lf 122608834625556) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1171471) (lf 3473791) (lf 93463052107796) (lf 1171471)) (node (lf 8929061901273753084066) (lf 136352529055856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15034097868) (lf 9150422829054728552500) (lf 15034097868) (lf 15034097868)) (node (lf 8389615707) (lf 1044940128319766570) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 918841536568459288) (lf 7305712384087305895972) (lf 13745439023113)) (node (lf 66524816023577) (lf 136347495432208) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1008918473160097856) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 1044943978019749958) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 123151745310766) (lf 801734196724121642) (lf 1319063)) (node (lf 1564859) (lf 9297996766251510611992) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 105012487815176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 6936714436824497684488) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3408225) (lf 747674508521160716) (lf 1122313)) (node (lf 10994736874783047434250) (lf 13087146048) (lf 909835981346619460) (lf 10994736874783047434250)) (node (lf 15906513101) (lf 98963563118638) (lf 15906513101) (lf 15906513101)) (node (lf 66528306044981) (lf 860285396368900132) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10035389073414974177288) (lf 10939662403) (lf 103358656905236) (lf 10035389073414974177288)) (node (lf 33538930286613) (lf 1134990677302771728) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 9150512901047276126260) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084797) (lf 122607895085112) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269787) (lf 89620667023388) (lf 891802890871013412) (lf 1269787)) (node (lf 33539064422427) (lf 1008926169741606928) (lf 33539064422427) (lf 33539064422427)) (node (lf 942181) (lf 1135043453861691456) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 114355585302608) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 107214463828020) (lf 8560226092389193351210) (lf 4362346525)) (node (lf 11953940561512599404548) (lf 8265123213309972791320) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742763) (lf 1062924286098661384) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 7674611221371986198536) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8707709954294892953608) (lf 1138821)) (node (lf 1351717) (lf 1135014320561684532) (lf 7305757431078695960632) (lf 1351717)) (node (lf 7047012361) (lf 810733699129049116) (lf 7047012361) (lf 7047012361)) (node (lf 13429734148749317144652) (lf 909832137485139980) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9597722763) (lf 3441009) (lf 76971317428236) (lf 9597722763)) (node (lf 25841409253391) (lf 981897979403911246) (lf 129750157590596) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 7516717102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 1044957720103157796) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 113260637044752) (lf 1062960569982205972) (lf 29139004497941)) (node (lf 65424767508531) (lf 138546786975760) (lf 65424767508531) (lf 65424767508531)) (node (lf 1126021967331803290) (lf 8265060179407863906358) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056887) (lf 122608163913788) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 1008892084880695324) (lf 1044925281288912932) (lf 1286173)) (node (lf 35738222026781) (lf 819738698689396760) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 981902374027870294) (lf 1876069) (lf 1876069)) (node (lf 3391763) (lf 129755190820972) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409359877) (lf 3539273) (lf 8560199052099731406856) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1135007172595253302) (lf 8707773031077955321912) (lf 10847144912192639614982)) (node (lf 129206509478091) (lf 9150422815860589019164) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449927727) (lf 105014500835348) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 1062926485658894348) (lf 9887580933094851559428)) (node (lf 92487031319406406334308386) (lf 1008926176385433690) (lf 1044946172009840714) (lf 92487031319406406334308386)) (node (lf 53331750395921) (lf 6863008549512073887796) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872528070710259515448) (lf 909832139229970470) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838921751) (lf 107212584632344) (lf 6789167521225479897124) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 1116992771199516688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980385949) (lf 918836586081779770) (lf 16980385949) (lf 16980385949)) (node (lf 2056431) (lf 127558314950724) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413228684) (lf 4295344163) (lf 936839987327434790) (lf 846764701413228684)) (node (lf 12685107357) (lf 9297969744653746339864) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 630578720997998600) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 828737101985120264) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 1044912086343385100) (lf 2617368583)) (node (lf 15637880997) (lf 112161125400640) (lf 7674755365147364638780) (lf 15637880997)) (node (lf 59928551710733) (lf 9150593952646429409308) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 122609505796116) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 10939293712) (lf 97861098684436) (lf 5301739535)) (node (lf 1482805) (lf 1135043458626453624) (lf 1482805) (lf 1482805)) (node (lf 12470512453668972421186) (lf 963869282075672628) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599027) (lf 860288695843356722) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338296188937) (lf 981874339165716504) (lf 6936804524210208047140) (lf 31338296188937)) (node (lf 11511308769138242387992) (lf 1008918473160097808) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1585337444088922192) (lf 113257214492736) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 8657969249) (lf 1062958370959122502) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 7516741678) (lf 7674692304856976687146) (lf 1269911)) (node (lf 11806492703664705601592) (lf 83570400428056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032807) (lf 1004411577682149384) (lf 8121032807) (lf 8121032807)) (node (lf 3326247) (lf 7674584199774221926408) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 6789203536828359393292) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 136352529055808) (lf 1062958370958917700) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 100059853537326) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681396) (lf 860290893927120932) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1204243) (lf 89620398407696) (lf 1044938474622779412) (lf 1204243)) (node (lf 64325255864341) (lf 85766202163216) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950551) (lf 9150566944242804670516) (lf 16711950551) (lf 16711950551)) (node (lf 68727329366077) (lf 1044940129259290680) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 878300893853155356) (lf 1044925280483311652) (lf 6107144219)) (node (lf 67623924883483) (lf 1117015860944044048) (lf 67623924883483) (lf 67623924883483)) (node (lf 876611) (lf 8265105227498765598796) (lf 876611) (lf 876611)) (node (lf 3482023) (lf 1062963868517261392) (lf 3482023) (lf 3482023))) (node (node (lf 6509830169) (lf 927848737702264884) (lf 828760195756130354) (lf 6509830169)) (node (lf 47834057990151) (lf 9298167903037351002136) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 122604674252808) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 801715505026449416) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 936823494653018120) (lf 1138823)) (node (lf 10773348927598900822020) (lf 107214598045750) (lf 891813885987291192) (lf 10773348927598900822020)) (node (lf 7047094281) (lf 810733702350274588) (lf 7047094281) (lf 7047094281)) (node (lf 16980484331) (lf 105012756365324) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3539313) (lf 7674737324360576057356) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 1135020366734786638) (lf 8560226107782356140102) (lf 11142328850567594852390)) (node (lf 62127843434573) (lf 1008918473160097838) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880247) (lf 90167738884132) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931263069331474) (lf 119857706909712) (lf 114356994572308) (lf 10182836931263069331474)) (node (lf 30239992635415) (lf 918833285130780688) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101288605) (lf 9150566945342316298294) (lf 15101288605) (lf 15101288605)) (node (lf 1007727) (lf 111063492804676) (lf 1007727) (lf 1007727))) (node (node (lf 33537319477269) (lf 1116978477548199964) (lf 7674611237864660615206) (lf 33537319477269)) (node (lf 68723570860061) (lf 1008889885857529880) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 9150593986731289870426) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 6789032397843495747592) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 8707800026287440527368) (lf 2483134469)) (node (lf 1368229) (lf 918836589504331834) (lf 8707800052675719594040) (lf 1368229)) (node (lf 120410416439435) (lf 85769423683612) (lf 120410416439435) (lf 120410416439435)) (node (lf 131407344877774) (lf 105015708942356) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9887797112474035109892) (lf 3416479) (lf 846766893925957652) (lf 9887797112474035109892)) (node (lf 102816619602099) (lf 1135026963804553306) (lf 8707908152260916215888) (lf 102816619602099)) (node (lf 7583965201) (lf 8264961099116549947444) (lf 7583965201) (lf 7583965201)) (node (lf 16712130793) (lf 1062954526560845862) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 7453250307880231714852) (lf 14429659287)) (node (lf 31339772813337) (lf 1008908577555300368) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980222109) (lf 8265123232001670463546) (lf 16980222109) (lf 16980222109)) (node (lf 2023615) (lf 12818743364) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 112161125400622) (lf 91267250290726) (lf 221207)) (node (lf 16980091061) (lf 8043600154838469885976) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 860277697908342792) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 936823494652624904) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 738667309266403340) (lf 9597689991)) (node (lf 1908873) (lf 117658683621440) (lf 936852082089656380) (lf 1908873)) (node (lf 59928551661581) (lf 9298275991627431346204) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 127558314950676) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 10939293742) (lf 97864319909908) (lf 13892706443)) (node (lf 64325255864371) (lf 819738698689216528) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 1116991671687970868) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 105015306502194) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598984) (lf 89620399128600) (lf 828752496893034532) (lf 10330428900450345598984)) (node (lf 16711622839) (lf 963883575726948368) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450596896) (lf 1008926169741606976) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 111057050419274) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237135) (lf 819754099167117364) (lf 936842186350690346) (lf 1237135)) (node (lf 1597507) (lf 8265060162915189489688) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1004417075240370184) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260715) (lf 738665113464373256) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9739988966106397196292) (lf 3228003) (lf 7453313345080875483148) (lf 9739988966106397196292)) (node (lf 1941675) (lf 138551552344128) (lf 1044946171204288580) (lf 1941675)) (node (lf 114912858300615) (lf 1135007169977434158) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 90166329376804) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 10939121680) (lf 111055641018388) (lf 5570207763)) (node (lf 64324987297813) (lf 85769423388688) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843353) (lf 1116991671688364084) (lf 1843353) (lf 1843353)) (node (lf 14020102025499227553852) (lf 105015709433912) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6107127819) (lf 878304192388087836) (lf 891802891676336164) (lf 6107127819)) (node (lf 103916399648923) (lf 1135043453861691408) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 9150593979034708475980) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 127556167467090) (lf 3293449) (lf 3293449))) (node (node (lf 10805813401) (lf 981891933230809140) (lf 846774594265645106) (lf 10805813401)) (node (lf 118211393151111) (lf 810733698323693596) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 738667311078342668) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 6936804508817045258248) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 8707691939896383438856) (lf 90119)) (node (lf 319523) (lf 98966986162228) (lf 97864320057394) (lf 319523)) (node (lf 1035945575395639430) (lf 981870486713909276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 860290892316508172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3178861) (lf 7674692288364302270476) (lf 1006739467)) (node (lf 1548429) (lf 1008918477656555596) (lf 1062963868517138500) (lf 1548429)) (node (lf 131405532717255) (lf 1116994970222805038) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896983) (lf 909832139095752740) (lf 7986896983) (lf 7986896983))) (node (node (lf 82814444134824463330082835) (lf 100066497314832) (lf 7785185300) (lf 82814444134824463330082835)) (node (lf 103366442524850) (lf 102258474074128) (lf 103366442524850) (lf 103366442524850)) (node (lf 67626072694859) (lf 9150422830154240180278) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598973) (lf 936853738470637628) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698127515) (lf 918820090991108124) (lf 8560199067492894195748) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 702645109048705048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 8265105228598277226574) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 7785406546) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3227973) (lf 7453376393276635529224) (lf 1335435)) (node (lf 15369412773) (lf 981884785264377910) (lf 1062950674377506872) (lf 15369412773)) (node (lf 58829979623499) (lf 819740901605031964) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135037413930598604) (lf 1062954524816015372) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 909804098328018956) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 117660831318102) (lf 1044943972986585158) (lf 32439284441139)) (node (lf 62128917192783) (lf 119854284357678) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 860290894061338662) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 13087146000) (lf 6789149506826970382372) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 98963563118608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698520733) (lf 9298276005921082507318) (lf 14698520733) (lf 14698520733)) (node (lf 115457138689183988937637950) (lf 114355585286212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478020865789331144716) (lf 1135014318951071772) (lf 828753595465138214) (lf 10478020865789331144716)) (node (lf 11658630518499585720348) (lf 6862999526919656341528) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852564517) (lf 105012756471820) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 8559919828922833928200) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 1044909888126124040) (lf 9463472261)) (node (lf 1368201) (lf 981891933633462330) (lf 909830483788464188) (lf 1368201)) (node (lf 8634058124478159274122) (lf 918820093407363100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577312605488510992464) (lf 6375899156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472325) (lf 3383707) (lf 1062939679260966932) (lf 13758472325)) (node (lf 102816619585683) (lf 1135030262339436640) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027440332) (lf 7527109350565335220276) (lf 14027440332) (lf 14027440332)) (node (lf 1153058410315186360) (lf 93464864260138) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429905047) (lf 918817891967852568) (lf 6789203550022498926628) (lf 14429905047)) (node (lf 35737953542169) (lf 119852807749648) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 9298276008120105762874) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 108864469614662) (lf 8658067577) (lf 8658067577))) (node (node (lf 778263) (lf 119859854393390) (lf 8707800042780114944038) (lf 778263)) (node (lf 516155) (lf 837753097870065688) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 860280996443275272) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 6272631650169745866760) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 8707601870102859120652) (lf 13355901063)) (node (lf 58827831894059) (lf 123158389325888) (lf 8707908141265799938108) (lf 58827831894059)) (node (lf 15906480331) (lf 927840484519739438) (lf 15906480331) (lf 15906480331)) (node (lf 66528306159669) (lf 860278799299035172) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 44531361882121) (lf 112161125400643) (lf 1044936275599491092) (lf 44531361882121)) (node (lf 64324987412517) (lf 1008889885857349648) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248573974) (lf 9150503893848021368884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 101159633674296) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416458905) (lf 1116999920173121560) (lf 7674692301558441803812) (lf 12416458905)) (node (lf 1116994424628740248) (lf 1008923970718318608) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 17248821409) (lf 1135030259721961536) (lf 17248821409) (lf 17248821409)) (node (lf 3227907) (lf 1062960569982378058) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 98960341893155) (lf 891806190211219498) (lf 1318945)) (node (lf 1630403) (lf 927825093638864920) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1044909887320743944) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 6936741458422261956616) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 7453331357280361742344) (lf 548883)) (node (lf 1368227) (lf 1135006070465789987) (lf 936846586813218866) (lf 1368227)) (node (lf 4765294601) (lf 1134992876326207516) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930661) (lf 891817738975625228) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033287691) (lf 3285391) (lf 891789696731480076) (lf 5033287691)) (node (lf 15906349221) (lf 1117004868713644108) (lf 7785300036) (lf 15906349221)) (node (lf 8191291231262545068174) (lf 117653516058670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986667575) (lf 105014366978084) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496403) (lf 10939269136) (lf 108859436351508) (lf 15944596496403)) (node (lf 1499191) (lf 123151745138704) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 100063074844726) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980484285) (lf 1044957721713770556) (lf 16980484285) (lf 16980484285))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 936838890231824420) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9150287705672744402968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 9298167932724164952142) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 127556167565416) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8707754990291166740488) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 107214598438966) (lf 8707755016679445807160) (lf 56628003266567)) (node (lf 99740291179273090748661770) (lf 7527109337371195686940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 105014366601236) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559941) (lf 3449251) (lf 936825696092291084) (lf 15944059559941)) (node (lf 32439284424723) (lf 1135024766928781398) (lf 936859780952752202) (lf 32439284424723)) (node (lf 7583965261) (lf 136347495825454) (lf 7583965261) (lf 7583965261)) (node (lf 66528306077753) (lf 122606687125542) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 138551552344080) (lf 7674593222366639472676) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 918834384642424848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843357) (lf 1116994970222854202) (lf 1843357) (lf 1843357)) (node (lf 2105567) (lf 14965948484) (lf 2105567) (lf 2105567))) (node (node (lf 10805813389) (lf 107214597963822) (lf 8560136018197622521894) (lf 10805813389)) (node (lf 12685107381) (lf 8264952076524132401176) (lf 12685107381) (lf 12685107381)) (node (lf 129757943210148) (lf 129755190755423) (lf 129757943210148) (lf 129757943210148)) (node (lf 3473693) (lf 747672307484491784) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3195219) (lf 76970377510924) (lf 1006706695)) (node (lf 1351817) (lf 1116994973108994106) (lf 103361878196284) (lf 1351817)) (node (lf 44535388921869) (lf 927827292662120476) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 111063492804628) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3506559) (lf 93466273333268) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 138549404860528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 63228026216531) (lf 9297996781644673400884) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615675) (lf 1044957720505810986) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301653) (lf 927848735823216664) (lf 7674647265562168016932) (lf 31337759301653)) (node (lf 11511056563710617616408) (lf 138546787123216) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827031) (lf 112157702848576) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 1044943972181205062) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 123158389325870) (lf 6936804527508742930474) (lf 1319055)) (node (lf 1564855) (lf 918817891968090136) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 74773166587912) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 738665110243147784) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 7674593209172499939340) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 136347495432227) (lf 936857579513495620) (lf 10994736881380117200906)) (node (lf 14027432077) (lf 1116991671687872558) (lf 14027432077) (lf 14027432077)) (node (lf 68727329300533) (lf 828752495617966116) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10035389081661512728588) (lf 136352529055779) (lf 891816085010481172) (lf 10035389081661512728588)) (node (lf 64325524332597) (lf 85764994203664) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843415) (lf 8265105214304626065460) (lf 1843415) (lf 1843415)) (node (lf 68727732019261) (lf 1004411580903374904) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1946378259) (lf 810733698323603484) (lf 909817289648930852) (lf 1946378259)) (node (lf 67624059232299) (lf 119854284357648) (lf 67624059232299) (lf 67624059232299)) (node (lf 876647) (lf 8265069198701746569292) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 122609505812560) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 918833290969448500) (lf 6936804531906789441586) (lf 6509830173)) (node (lf 1630279) (lf 9298140881439586730008) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 1062972116733624328) (lf 7449960491) (lf 7449960491)) (node (lf 3227955) (lf 8560054936911655288840) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 846751504521461768) (lf 1204357)) (node (lf 1315079680977813508) (lf 837769597188259894) (lf 7674692312553558081592) (lf 1315079680977813508)) (node (lf 7047094341) (lf 7527082315773431414812) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314408012) (lf 909804096918732812) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10403029131) (lf 3457393) (lf 1044912086343778316) (lf 10403029131)) (node (lf 61026049810471) (lf 1008919577168183374) (lf 7674755370644922777670) (lf 61026049810471)) (node (lf 1712209) (lf 136347495432238) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 1062954526426628132) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465157) (lf 113262784528400) (lf 111058459639828) (lf 29139004465157)) (node (lf 31339772698647) (lf 819754091852234768) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843419) (lf 918834387058524214) (lf 1843419) (lf 1843419)) (node (lf 1056879) (lf 108864469516356) (lf 1056879) (lf 1056879))) (node (node (lf 15944730714125) (lf 1008895937198424092) (lf 1062939679798427684) (lf 15944730714125)) (node (lf 68723839311931) (lf 837753097467314200) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 1008923971792142422) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 129750157590623) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 8707773004689676255240) (lf 2483101701)) (node (lf 12282290311) (lf 1135014320695902262) (lf 909828287583830072) (lf 12282290311)) (node (lf 113813212455051) (lf 9297996768450533867548) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449731119) (lf 122606686879764) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 765702099425329172) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 119857707090010) (lf 1062960570519355466) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 819754092523339828) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164280) (lf 105014501195814) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 6936741473815424745508) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 102258876825616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072781) (lf 9150503897146556252218) (lf 2072781) (lf 2072781)) (node (lf 2056383) (lf 129755190755396) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 10939269166) (lf 91264968589350) (lf 270363)) (node (lf 16980091067) (lf 6863008534118911098904) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 1004379691844468744) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 846751500763037704) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3342675) (lf 1062926485121302540) (lf 2617434119)) (node (lf 15637717129) (lf 112155286855744) (lf 8560199080687033729084) (lf 15637717129)) (node (lf 59928820162629) (lf 9298167905236374257692) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 12818464788) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239499) (lf 107212584542232) (lf 891810587452260372) (lf 3154239499)) (node (lf 33538930286643) (lf 702645106632753168) (lf 33538930286643) (lf 33538930286643)) (node (lf 12470404365078690807826) (lf 981883680853590068) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980599019) (lf 860290894866645042) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330320810210796666888) (lf 981891931351760920) (lf 828752495953510436) (lf 10330320810210796666888)) (node (lf 12416639157) (lf 112157702848528) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457250336) (lf 1008923970718318656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 8657969217) (lf 108859436556358) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 136350381572142) (lf 846770196219133994) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1116976278525181976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 909832137216704520) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 738665111182671880) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1140924421) (lf 3539297) (lf 6936777489418304241676) (lf 1140924421)) (node (lf 1400997) (lf 138546787123235) (lf 108859436351556) (lf 1400997)) (node (lf 43435743043599) (lf 1008906378532012078) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316468) (lf 846766896274964516) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675923) (lf 107212584452112) (lf 1062952873400696852) (lf 1543675923)) (node (lf 33538661720085) (lf 918820090991050768) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255833) (lf 1008905280094470196) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025499227619436) (lf 1044936275599810616) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959644179) (lf 819744752848519196) (lf 1062939679261229092) (lf 3959644179)) (node (lf 94905178124558541550665770) (lf 1135030259721961488) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 963882477960216652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 114362028032080) (lf 3383707) (lf 3383707))) (node (node (lf 4362346513) (lf 963869287243235380) (lf 7674692309255023198258) (lf 4362346513)) (node (lf 56630687883271) (lf 1116976278525575192) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846266603) (lf 105012755857420) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 7674647250169005228040) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 74772294172680) (lf 1204359)) (node (lf 10773348927598900822020) (lf 918834390481076278) (lf 909828284765208632) (lf 10773348927598900822020)) (node (lf 1477237857751449668) (lf 9150395794262824747036) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 15906726093) (lf 76972189958156) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624270987) (lf 3178869) (lf 8560181039900245147660) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 981902377450422358) (lf 8707800060372300988486) (lf 11142328850567594852366)) (node (lf 44535523155985) (lf 112157702848558) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781975) (lf 122606553301028) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836929063844724740) (lf 119859854393360) (lf 1062977062656868372) (lf 10182836929063844724740)) (node (lf 65424633258023) (lf 927840484519739408) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794253) (lf 1008906379606097974) (lf 1794253) (lf 1794253)) (node (lf 974959) (lf 111057050353732) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 1116982328255512604) (lf 6789203551122010554406) (lf 33537050976269)) (node (lf 35738221977629) (lf 83570400280600) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 1117015860944175200) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 6936606350433440595976) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 936823497069035528) (lf 4630618117)) (node (lf 12416508069) (lf 927843788759089210) (lf 936849885348102200) (lf 12416508069)) (node (lf 8634058124478226456770) (lf 1116978477548437532) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 122607894986772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474236461060) (lf 3441021) (lf 90164517175316) (lf 9887797112474236461060)) (node (lf 100617462112403) (lf 123156241973344) (lf 1044949470544724048) (lf 100617462112403)) (node (lf 62128917192721) (lf 819754095744565300) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130745) (lf 105014501474342) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 83567178965016) (lf 7674611236765148987428) (lf 12282159251)) (node (lf 66524279136309) (lf 102262098051088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266031079580) (lf 981886980865081402) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 1958111) (lf 7785406532) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 113262784528430) (lf 7674737338654227218470) (lf 221199)) (node (lf 16980091037) (lf 8264961083723387158552) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 738665112055087112) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1044909887320129544) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 7305649320498383061004) (lf 10134560903)) (node (lf 15637880969) (lf 117660831105088) (lf 8560226102284798001212) (lf 15637880969)) (node (lf 12249124497688531386436) (lf 819754091852234798) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7718199347) (lf 129755190755348) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 107214463729699) (lf 846777889042399252) (lf 13892706439)) (node (lf 33538661834789) (lf 837753097467133968) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 1135006070465888308) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 105015306780722) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345582600) (lf 107212585173016) (lf 8560118002699601379364) (lf 10330428900450345582600)) (node (lf 136901614297241) (lf 1008919572671741968) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843409) (lf 119854284357696) (lf 1843409) (lf 1843409)) (node (lf 141304157634784) (lf 1044946177043005514) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1564823) (lf 878301994975412276) (lf 1044928579018194986) (lf 1564823)) (node (lf 565315) (lf 918817894384107544) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 105012487929864) (lf 16712016103) (lf 16712016103)) (node (lf 3309867) (lf 747672309497905160) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10268778631) (lf 3260771) (lf 7674674273965792755724) (lf 10268778631)) (node (lf 12684976293) (lf 927853684363739212) (lf 1062960569982206020) (lf 12684976293)) (node (lf 114912858300559) (lf 102258876825646) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147507) (lf 122606552907812) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422740499) (lf 13086605328) (lf 114354578554900) (lf 3422740499)) (node (lf 103916265447603) (lf 1116978477548142608) (lf 103916265447603) (lf 103916265447603)) (node (lf 2039961) (lf 1135006070466281524) (lf 2039961) (lf 2039961)) (node (lf 14020088513050675347516) (lf 101162855161912) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107389979) (lf 85766202220572) (lf 8560181053094384680996) (lf 6107389979)) (node (lf 138001394393267) (lf 702645107840745496) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 9298167931624653324364) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 127550328922194) (lf 3326217) (lf 3326217))) (node (node (lf 15100813465) (lf 1008905279020367907) (lf 936846584397201458) (lf 15100813465)) (node (lf 127007486173319) (lf 819740897712652316) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943787) (lf 860278797688422412) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 828737102790721544) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 828737106011947016) (lf 155655)) (node (lf 352291) (lf 107214464221236) (lf 7674737345251296985138) (lf 352291)) (node (lf 8486466157489704943750) (lf 1008892084880785436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 105012756250636) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3195245) (lf 8560136003903971360780) (lf 1812045835)) (node (lf 1941693) (lf 1008918479804039244) (lf 114356994572356) (lf 1941693)) (node (lf 113813078204559) (lf 1135009369000722478) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896951) (lf 936853736860024868) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 107214597963792) (lf 936857579513495572) (lf 12013723795)) (node (lf 101167217918116) (lf 4295344144) (lf 101167217918116) (lf 101167217918116)) (node (lf 50033349713947) (lf 918834384642506806) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050861) (lf 936852082962071612) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550627475) (lf 918823944650850332) (lf 936838887950123044) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 7526974227183351070744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 963883577471844430) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 1062977068226936936) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3260741) (lf 7674737322161552801800) (lf 1597579)) (node (lf 1368103) (lf 981891933365026870) (lf 101162854940728) (lf 1368103)) (node (lf 58829979607051) (lf 9150404801462079504412) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 1062926485121916940) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3342711) (lf 936825693810589708) (lf 1155085)) (node (lf 30240126951443) (lf 1117010366271782998) (lf 1062958371496099910) (lf 30240126951443)) (node (lf 53331750412305) (lf 123152819290158) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528440393785) (lf 846767995786592294) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910023) (lf 136350381572112) (lf 6936723459416915230756) (lf 1677910023)) (node (lf 101717107957911) (lf 1116991671687872528) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980336797) (lf 918836583665762362) (lf 16980336797) (lf 16980336797)) (node (lf 2105595) (lf 122609505796164) (lf 2105595) (lf 2105595))) (node (node (lf 10478020867438799912972) (lf 98966985670702) (lf 828753598686363686) (lf 10478020867438799912972)) (node (lf 11658900736126696767540) (lf 810731500105793560) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6778560549) (lf 12818571332) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 8707493781512778776584) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 1062924286635638792) (lf 11074084997)) (node (lf 1908903) (lf 1008908582051905594) (lf 936852081955340348) (lf 1908903)) (node (lf 1679437) (lf 9150503880653881835548) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242064) (lf 14965833748) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13758603405) (lf 3408255) (lf 90167738400788) (lf 13758603405)) (node (lf 133603213631667) (lf 1135030264486920288) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159329751244) (lf 8264979113515059462196) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056315) (lf 122606955561002) (lf 2056315) (lf 2056315))) (node (node (lf 7896026202252887867526) (lf 918823944382414872) (lf 6936777502612443775012) (lf 7896026202252887867526)) (node (lf 66524816023605) (lf 123151745286160) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 963882476215304256) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 108858027163718) (lf 8658067569) (lf 8658067569))) (node (node (lf 86441664369572614215221262) (lf 123151745138723) (lf 6789203553321033809962) (lf 86441664369572614215221262)) (node (lf 516151) (lf 7527109335172172431384) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1004403881100640264) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 6567779555349635563528) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 738667312487628812) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 7516717091) (lf 1044938475428446268) (lf 10994520702000933650442)) (node (lf 13758980237) (lf 963869282075574318) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867109) (lf 1004393987374891044) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 113260637044803) (lf 1062950674377408532) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 83570400100368) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650887) (lf 9298077846437966217268) (lf 16577650887) (lf 16577650887)) (node (lf 2072701) (lf 105015709040696) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 1134996726496591896) (lf 8560136017098110894116) (lf 12416393353)) (node (lf 1531963) (lf 117655261069328) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 136347495825472) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 111063493148746) (lf 3260675) (lf 3260675))) (node (node (lf 2214830105) (lf 98966985769012) (lf 8560181056392919564330) (lf 2214830105)) (node (lf 1663171) (lf 9150512885654113337368) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 1044957718224109576) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 765686708007419912) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 7674692286165279014920) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1135006073083625524) (lf 1044932977870307378) (lf 1400995)) (node (lf 7047094343) (lf 6715425576528734748700) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930637) (lf 891789698409218060) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885902347) (lf 3375473) (lf 909804095509397516) (lf 2885902347)) (node (lf 15906349197) (lf 1117004870861127756) (lf 1062977062656868420) (lf 15906349197)) (node (lf 8781650092566125297806) (lf 119852807749678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113038991888536552793096246) (lf 90166329491492) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 29139004465171) (lf 13086752784) (lf 936859778536783892) (lf 29139004465171)) (node (lf 31339772796967) (lf 7516569616) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846119115) (lf 1116992771199598646) (lf 16846119115) (lf 16846119115)) (node (lf 1153060609606910140) (lf 105015977869372) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 981874339434151964) (lf 1044925280483426340) (lf 14698373275)) (node (lf 1548349) (lf 9297861658262689251352) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1135020364117442638) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 127551134302303) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3211591) (lf 891787500795248648) (lf 1089541)) (node (lf 56628540137479) (lf 1116992774085738550) (lf 891813889074315320) (lf 56628540137479)) (node (lf 99740291233316286277107722) (lf 8264979100320919928860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 90166329114644) (lf 7584210991) (lf 7584210991))) (node (node (lf 42332338626565) (lf 3506553) (lf 8707908114877520871436) (lf 42332338626565)) (node (lf 63225878470707) (lf 1008926169741606947) (lf 1044946171204354122) (lf 63225878470707)) (node (lf 5436448785) (lf 138546787516462) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710259515496) (lf 891817740720455718) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691175943) (lf 878287699444989976) (lf 8560036937906308562980) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 1008906378532012048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980385997) (lf 1135009369000771642) (lf 16980385997) (lf 16980385997)) (node (lf 2105535) (lf 127556167467076) (lf 2105535) (lf 2105535))) (node (node (lf 12684894365) (lf 102265520603182) (lf 8707709970787567370278) (lf 12684894365)) (node (lf 103916399665309) (lf 810731503327019032) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 12818743391) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 765686706262409224) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 909804095509004300) (lf 2617319431)) (node (lf 1908901) (lf 1116999922454822970) (lf 7674737350748855124028) (lf 1908901)) (node (lf 59928551710789) (lf 8265105201110486532124) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 114362027737108) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973575) (lf 3539327) (lf 828760191729549332) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 138551552344176) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033618214931) (lf 918833285130879028) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332411) (lf 105014769909802) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759301641) (lf 963859940656201752) (lf 8560090981101837107236) (lf 31337759301641)) (node (lf 11511308769138242404404) (lf 927853678659469328) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1827023) (lf 1117004865827602496) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 1044957722384859206) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564833) (lf 7516569635) (lf 828755794488393770) (lf 1564833)) (node (lf 70922862567481) (lf 981868287690801176) (lf 70922862567481) (lf 70922862567481)) (node (lf 66528037642343) (lf 122604673859592) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 7305649318299359805448) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1140924423) (lf 3473761) (lf 8707610877302113878028) (lf 1140924423)) (node (lf 12550758539) (lf 136350381572160) (lf 108857154650180) (lf 12550758539)) (node (lf 1062963875027697804) (lf 1135006070465789998) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13724936103172250681444) (lf 860288694903832612) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035389081661512728584) (lf 136350381572163) (lf 909830483788398612) (lf 10035389081661512728584)) (node (lf 31339638464533) (lf 810733698323546128) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 963869283820683316) (lf 2040023) (lf 2040023)) (node (lf 70926889558125) (lf 936853738202202168) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946378251) (lf 810737553593761820) (lf 936838887815807012) (lf 1946378251)) (node (lf 32439015923739) (lf 1117012562409111568) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 927853680941187148) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 1044957723055947856) (lf 3326211) (lf 3326211))) (node (node (lf 2214797329) (lf 918841538447507508) (lf 7674674294856513683506) (lf 2214797329)) (node (lf 5839118407) (lf 1008889886931681304) (lf 5839118407) (lf 5839118407)) (node (lf 8255266859) (lf 105012488208392) (lf 8255266859) (lf 8255266859)) (node (lf 3277107) (lf 6789203534629336137736) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 891787497708224520) (lf 1335429)) (node (lf 1315106070263537698) (lf 878304194132918326) (lf 8560136028093227171896) (lf 1315106070263537698)) (node (lf 5436383241) (lf 7896017197248293535772) (lf 5436383241) (lf 5436383241)) (node (lf 13429788191944845590604) (lf 936853735249412108) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476770955) (lf 3482023) (lf 1062926485121695756) (lf 11476770955)) (node (lf 61026049810447) (lf 1008919579315667022) (lf 8560199086184591867974) (lf 61026049810447)) (node (lf 5436465229) (lf 138546787123246) (lf 5436465229) (lf 5436465229)) (node (lf 16712130743) (lf 1062939679261450276) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 117658683621392) (lf 1044949469739221012) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 837768490630152208) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101288653) (lf 9150503894947532996662) (lf 15101288653) (lf 15101288653)) (node (lf 1056863) (lf 108858027065412) (lf 1056863) (lf 1056863))) (node (node (lf 33537051025429) (lf 1008913529384468508) (lf 765703200681836582) (lf 33537051025429)) (node (lf 33539064504349) (lf 83567179055128) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 9298167937122211463254) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 630578715964833800) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 936823494787334152) (lf 4630585349)) (node (lf 15503646887) (lf 102265520652346) (lf 936849883066400824) (lf 15503646887)) (node (lf 129207314784459) (lf 918820090991345692) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 105014769303572) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 801730896981164052) (lf 9887797105876965343236)) (node (lf 92487031319405306755432466) (lf 1117012565295038554) (lf 1044949469739237456) (lf 92487031319405306755432466)) (node (lf 7584096337) (lf 7527091336166825705524) (lf 7584096337) (lf 7584096337)) (node (lf 13872528070710259417144) (lf 1044940128051331110) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893319) (lf 819744752580083736) (lf 765702101170208804) (lf 10268893319)) (node (lf 1515577) (lf 918836583665713168) (lf 1515577) (lf 1515577)) (node (lf 1679517) (lf 9298077849736501100602) (lf 1679517) (lf 1679517)) (node (lf 2023663) (lf 129749620613188) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 4496818222) (lf 1044926379994939430) (lf 270359)) (node (lf 139100906021021) (lf 819738699360550936) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927719) (lf 105012487421960) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 74771354255368) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 76973598736396) (lf 4765048839)) (node (lf 1515657) (lf 112163272884288) (lf 8707773033276978577468) (lf 1515657)) (node (lf 44535388872717) (lf 1116978477548830748) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986896979) (lf 127556167467028) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154239495) (lf 107212852977692) (lf 936846584397053972) (lf 3154239495)) (node (lf 31339638579237) (lf 83565970915344) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470512451469747699730) (lf 1008905279020466228) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599003) (lf 846774592856358962) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598996) (lf 1008895936929988632) (lf 7305739405685070168100) (lf 10330428900450345598996)) (node (lf 101717107974297) (lf 1117004865827602448) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585337444088922144) (lf 117655261069376) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657838145) (lf 122608835002438) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564827) (lf 136352529055790) (lf 891806189405896746) (lf 1564827)) (node (lf 11806492703664705601568) (lf 1134990677303099416) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584161893) (lf 1004413776705437704) (lf 7584161893) (lf 7584161893)) (node (lf 3195179) (lf 8560027915313891016712) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1677795333) (lf 3162467) (lf 801717704049704972) (lf 1677795333)) (node (lf 1548459) (lf 138549404860480) (lf 936859778536783940) (lf 1548459)) (node (lf 100949364644900102929465358) (lf 100063074762798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798452) (lf 1004406082002976804) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1812111379) (lf 89620666875920) (lf 103361878130708) (lf 1812111379)) (node (lf 64325524299813) (lf 927827290380009488) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711868569) (lf 9150593965840568942644) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419772) (lf 1044957721445335096) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107127827) (lf 878301993364799516) (lf 90167738662948) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 136347495825424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 8265123241897275113548) (lf 1892581) (lf 1892581)) (node (lf 3408135) (lf 114356994695248) (lf 3408135) (lf 3408135))) (node (node (lf 6509830161) (lf 963877534721294388) (lf 8560136024794692288562) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 1134990677303492632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 76972189450252) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 801715505965973512) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1044909887320522760) (lf 1335431)) (node (lf 1482917) (lf 918841538581725238) (lf 936849882932084792) (lf 1482917)) (node (lf 1477224662940811272) (lf 9297969746852769595420) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16980484325) (lf 1044940126306500620) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3277173) (lf 7674755338759085572108) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 981902379597906006) (lf 936857581929496646) (lf 11142328850567594819598)) (node (lf 6510223439) (lf 1117004865827602478) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 860285396503117862) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 123156241842192) (lf 127551134302228) (lf 10182836931262867980292)) (node (lf 65424633258007) (lf 963869282075574288) (lf 65424633258007) (lf 65424633258007)) (node (lf 2072795) (lf 9150593966940080570422) (lf 2072795) (lf 2072795)) (node (lf 974943) (lf 122609103093828) (lf 974943) (lf 974943))) (node (node (lf 85835946946058649289785356) (lf 1116978477548462108) (lf 6936777503711955402790) (lf 85835946946058649289785356)) (node (lf 68723839311925) (lf 1116976278525034520) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693637) (lf 1135030259722092640) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 630578719186059272) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 1044909887320637448) (lf 2483200005)) (node (lf 11208532105) (lf 963872585778118714) (lf 1044936276405190712) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 1134992876326354972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 70926084186217) (lf 105015977410580) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537246859) (lf 3506557) (lf 891802890870751252) (lf 10537246859)) (node (lf 133602945179827) (lf 123158389456992) (lf 1062963869054238800) (lf 133602945179827)) (node (lf 123709085573325) (lf 9150404814656219037748) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018089) (lf 122606687518758) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642899) (lf 89620398735384) (lf 8560054952304818077732) (lf 14429642899)) (node (lf 35737953558553) (lf 1135009369000722448) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1008908578629353530) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 14966227012) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 117658683621422) (lf 891803991187963942) (lf 778267)) (node (lf 1135011022429913244) (lf 819738702581776408) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040927463) (lf 1004392885984198664) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 1062924286098046984) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 7453223273088327909388) (lf 11208302727)) (node (lf 1044936279761125512) (lf 119857706909760) (lf 8707800054874742849596) (lf 1044936279761125512)) (node (lf 12249124497688531337228) (lf 837768490630152238) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577880243) (lf 12818743316) (lf 16577880243) (lf 16577880243))) (node (node (lf 113259295359110) (lf 107214597963811) (lf 101159633616916) (lf 113259295359110)) (node (lf 33538661834773) (lf 83567178874896) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 7896125296833490157620) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 860290895269298232) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893321) (lf 1116976278524944408) (lf 8707691955289546227748) (lf 10268893321)) (node (lf 12416622745) (lf 113257214492688) (lf 12416622745) (lf 12416622745)) (node (lf 2105569) (lf 1117012562409111616) (lf 2105569) (lf 2105569)) (node (lf 3162371) (lf 1044946171204460618) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 837768497676632116) (lf 1062942977796112426) (lf 1826967)) (node (lf 581699) (lf 9150503878454858579992) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 74773166702600) (lf 16712016101) (lf 16712016101)) (node (lf 3326251) (lf 747672310437429256) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10268778629) (lf 3309923) (lf 8707691942095406694412) (lf 10268778629)) (node (lf 1548453) (lf 963882481382768716) (lf 111058459639876) (lf 1548453)) (node (lf 131405666967751) (lf 918836583665713198) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147495) (lf 891817740586237988) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 98966985670672) (lf 5503483924) (lf 3422773267)) (node (lf 103915996995749) (lf 1134992876326060048) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711950489) (lf 9298276004821570879540) (lf 16711950489) (lf 16711950489)) (node (lf 14020102025498824900668) (lf 122607895478328) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10537361555) (lf 89620667170844) (lf 8707755005684329529380) (lf 10537361555)) (node (lf 102816351084699) (lf 6641530511643681980440) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 1117004865827897420) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 127558314950738) (lf 3178765) (lf 3178765))) (node (node (lf 123156108116120) (lf 1008905283517022260) (lf 97862038356018) (lf 123156108116120)) (node (lf 1035945575865442498) (lf 837755296490569756) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250187) (lf 747674510333100044) (lf 16846250187) (lf 16846250187)) (node (lf 3309881) (lf 7305739390291907379208) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p33715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2acc1ed0a82156443588bb0f5205c40d088b90d9a1be443488c510060b9c1bb5311840616749884377878a0dda1bcc3c506f1142e2a1850a89c7151427144e58a8a139223cc54708f14b2e25692ca88570f84215442f87c210ba214c3e1085113661f184d88aaf15042ab45538a82154a2aac5410aa94e1e0fc9386a6ff0f2c9bf5373841e4dca89dc3cb22754d560fb9354a65b1d5c996535d8be24d729a2c3e726894cd61f39334a6030f7498053958b424c62995c3c5265542ae1f390aa8927153c249444587ce111221fc3e7087d10f61f3843c891b153c246448b8a9e122a248c54f09210cbe1e6832e86670f341994335879a0cd21c6c3cb07190e1e1e58386870b0f2c1c24239841a08e2164c21105910b3610882cc880b0f9420244eb8a9a13aa196c3cd06590cc61e6833085a3084416842cb84220b2a167c211059d09ce107827288070f9420143ff87ca0ffa200c3e5080111061f3844088870f9c22145138a96144a203c3e5080d4c0e1e69302a72721b43d0c8ad0f411ed63da81c690b721cc42d47f7915a1fda9c8d38b0ce94e3e0c181b2a71b0a040d9538b905222829c4c7991141101e03385c9080d4e1e2a087570aad4e160f58393270705c40d0538183da21d40d087b1903e1ec29bbc1f926ed4dfe36c83868ab715042ad537d879a04e4196537b90da22ae45688aaa14b113c22d90a4a6eb4dd44d05379830202fc0d953778a821d5c2ab932f07ad4dd65398393149d4dce1f386030b210e261e58388839307240e98168a6e317ac044857504d622043efc8110fbd4dbe0e881df02d10ad610482b4a6db07ec0b4513b8db20e2269acd4f188e0e4c69a477b90ce1dea3f0d13b0fc14dae068829ea6d316ec32c831d0aea08cc3b8888087170f2c1c5536787961b641c553658e8a19a437c5363840e02241334bb1840e02241364ba3a5aa2e8c5d88cb5069632fa5d8c33f0686336a5d1d2d517622e8c1a08ba6a6c31d1c37c483b87c217c441d935ca6bf00f41f5535d840e024413643eb8b3e0faa3b0c45b0b3e17ac1ee8207011200f43b0482990ce20a297ac0fb007e0bec97e92f502391e6643387988fb320ac3cdc8110f351f362c085830dc91e3625e81f70ea6150431783c901a20d9c434886f118a225c3d987e111861e3444a935b053e03b407786470c9209842da804f011200c42f5859504da1f743ec8867114a1dac43d87cd001e15d4119812d0d0e071c392816b0d8e0e2a9adc62f0792034414e53598e8e1b2c30786fb0c8e22e445d8890a6af1d2c1ea53558a821d4c25e8558a6a7167401a9312a63f022498f531d8b3a4c729a8c5a10bd6081c044931904d64d3e41787bca69b4aac3ac8740a6970f942a7854d080d4d26048826a8fd322cc3f45347a68e16942d09292a68f45d42ce917686470f1c191532d87864cb29a2c099087d4d0e4099341918a1f8299fc86b266f22ec3d452ab8daa1b4c2c850ab8132110284fd09f250a4cdc93b509fa13e114422790aaa13f4aac22d909ea67b406c81d844f20614cee0de80eca67305cc286533788a6113c84853358132110a999d01b2076116c7d153318a8207e49968559265f206c438c87310e14cb60fc83d8a6571b440be8376a63715d498d8616a6530b9c07c811e8437166c10d53278f7e1de645a8778a64b0114064532391121f02990c857118a1e7298fc03108b2039405b531d8de6185a98dc885116621da10bc203042d4c66101803b04394c5e2f48612a62b064c08f531384064c4617b821ca61f0f741f5530d8bd6184a985c61726132094444c8a511114c1e17b93058de619da3b6c8290eda1f563e292ce8ec309b43ea876110420faa981c6a1028a0cc241ac8351166208210cc03d040e169c10c53018b4601041f552ff81f6047a97ec5a505f6087297dc1ed038e155c3d988c510d14be61f1865301f6136297bc11f25eb1f0c3cbc88d0f2d4bce41a88b30efd4bc6095868102b64bbe35b87a310e622ba3e9c3c702521a0c19286b70fea231445446bb8d761afc3a0461987ce1f4a30ac6190ad218523e9c60301461102247c54f091d1dc63b887d2a5db1c9432488c3227723144474883916620d2416c761105921462f585e9227520be45987d490031dc440047698ed221423b1c76311051fbe3b487ee8fd71d8c41747cb8f9622d43f5483b885a20ec3ee52eb8c2e4ba641a88b311094b9e3a38648a5cb22d43e5483b8eda20ea3e4c8b30f914b8e3e488b30ff11fb63f692e1914a1f6296fc0f125bb21bc96dc8970f1904fe09f814300594b660a0813d005904d609b813500594b5e06880ee8eeb200c46288b687af0f0c1eb47738c5e12c43a9854301a207dc2ac886910de1dd43b9885f0f1a225428680ed08a6191a96ad2d525ae0d2419e8bb6a5af4b54687833b17a94b561a38339068a2f02969c72d0e560f941f38492a5a34b44919845b24394b46229845124494b3e1018218a59b4b3c96892cca58f4b1c96982d505d24532969d1f505ae4592968d2d122d20b5c8fd52cfa59e0bb416a82e922a14b4616d82f1228d4b3696692cfa59e0b8417b9144a59f458416e91f2a59b454c8f682e524314b2e25b84a11ad94b261a2834712c94b1e8f7915905ba48527cbd2c71f2e00c401a90489f2f4b1c7d5803b1f2d4b1e0198039007e3e62962c1f907a9) (ReplayFast.packedGroup 6 0x9cc148543d99ee509e67d8b2718da336c0fb87bb141628249aa93af0f1a509aa1dc423108611daa1cc6990e8150de211863508ed50d632f8740a86718d414e54318ec61efaa16c061010118063008272a84f0e546654ceba84e33aca16852b19fd50be3af87bd043950b667d8b27183a339405881e90e8e183c636942b81a218bc97d542982e20e4c0d153cd87424f32a13cb27183a33ac6728cf7284b33ec05881e926aa21bc96d942381da034463653eb87364faaa10c0d101d933ae6758c1ca83b1d242ad4ceb964e507466d8cfb03d21d5467593b9074214bc67f541d964e33dc66d87bb1416282467d941d0726508466553f387424fcaa10cc6d283f1e349aa541d964e33ec9f98cf6a83709849ad8c6ca83305c4a0bc6cd06f150563a5941387ae1beca06c88d10291eee67d940d19ca1eec25a8b268f772c9c3dd83bd19b607d41c78cfb277250346728cff0c1e206444a87470c8e18bc636540da81a14c43dd52d780f203ba675c819112a206c424878f097e33ac96b541183f24ebaa07c1f9071e4eba9d0d3a10c8d503667d8cf7071e2c9c0fb93e919b54f0e0fb80790ab64e4c0ad535f8ea64d7c9aa53b186662e8a3ddccfb164e1eec9d88cf7278612d42978ce4a78730740f4838f19b64eec40d878f0f5e4f0c67280b126754f0e9d88cf70a5e1eea443c763110d4ec667d93c3276230729eec75527b9502e3d0878aa81306f49f05407843a50163e3882aa8074b742ad5401a6821e229ffc1db02d14ff636884230a194fee1ea87a302b54fe696c8332a7ef036423c47bb99fe30741c7827f19b60efc5938c6d19f60d9c9f98cf70f7612d49fac52919c91eee1c793f319ee18bc06893bb10264d0414f829d1032225440d88490f1e07ac3a583c3141628249ee93e30c92218c30786090c1a2ec42da804f19ca1f5c41792e119d64b943de87bb0466085c36486871d1221da9f9c1eb27d14fc63718512a7df05b40d053ed8d1a04cc27253eb8d9a05c41e2874903da1504434886b10064cdc446837906ee06840d186fb0df2232404485eb0caa03e40588613110a20bc3f487b704d60ad4345863310ed4fa625e93aea7cf04e41984ceb897e33ac31693e581a611e42098648a7c703449f0c3d7276e03b29efc62f27bb4eec9d18646a78b183c3a381730d96108c37d93c50a194f6e99b87b4a7b31bec3d8c7b111814f5e0be86d106f14e660d1939901d94f560be850ca7a704e419953d1a6be156a99dd33b03454f3e9db83d6a79b1d2c1eb479f8f3e05529e5c62d08ed4f262e48404a78f1b2c28653c5906222fa9e1c4bd164d4f062d093bfa72a1e9699186168c971e9443246458c961c5432253bd83da156a9ddc1eb27714ec61c781ed27614ee63aa83d6a76f1e3c40d53b58eae0f5a9d9c75f0f2a04729d8ccdb275f1d5c1eb93ada65e156a9d5d2db01dd4ea644a8648a74f068c99f855aa74b18b41f78478a747207444d479fa66e1e7a3d1c7a310354e862ad939f90e222629cec79101dd4e6e31a829ea7334b6c3d653978ed2209a9b8c6cb0a154dae228916ea6d3047c00480baa6bf1bec9abc88d10d54d269aa9339a5ba03ba3efc7df0f654cc643b8868a6531dbc434531380b601740f153078ed61ea296fc4bd25be4d5297ec1c710f54bee07686470f231e4444d52f58d96227a96bcceb258b034c07748cf8e92155a466c80d10e9232e44686fe91931be42ce86fa8f1b0f2c3c648c7840e4dc2462c54125f5230e10293688fa70d0c3e948bb8b4a4c1a45cc3c3266122d622d935e9077024441d48b387924daa456c3c326ad229e10192f487d70f741f548a58be24d2244fc5432671225e01f92fc90e71694989421b8406086a433c04126510ac610482b0842b080c10a43d987860f6214ec3c9053909a6103826884db081c136426b840e09aa431c1f525ad0c961e38324846708141194231840a08c214fc3c9053d10b61f0842c86eb0f141ba42a187920a8214dc3c90535099e1038266843b080c10e42b984120ae215bc209056d0ace10482b2903f0f0c96243d587860f521e9c3c307a50f461e183d089af0f8c26b43f787be0fda269c3e309a513561f184d48a1b150c28644778a8e11da284c5430a111dde40f8776903b207c40e480d903e20323f3c81f0fcd1e9640f87a48f23207c3c841c790e6071a3d7c8730f5d21064398840909321cc424483190e6218a3c7c8730f1d204643988308f4721cc3d1400f9022003a3e3c8110f8d1e1e40887868efb20443be47f390221fca3b5c8670ed51e16433878490a7219c4294895912e2252423c897108d1f8e44b87e290b322b442c410591760412446c8bb1171218645d8860907f22ec41f48059176201243bc8c510ed1dbe462876e90bf231442f4857918a215a421c8c51085200e46288028feb23143fa4881911a227a407c88d101d1ff644687fc906f229441b4781914a1e023fdc8b50ff51ede45987b68ebf22cc3af484b9166212a392c8cb0e4921fe467872490fb231c392487b919a1c9243cc8c90e4921de46187248d1f229c347457590fa15d23ddc87b0ae91ee643c85748f6f21dc2ba47b3910215d23d4c87f0ae9071e3dc81c68f271edc0e347778f76071a3b7c7b3038d04163c9810480b31ddc02c400f8ede003a3b5c76b001d1d9e3b3800e8ecb1d94007475f8ebe)) (q (ReplayFast.packedGroup 6 0x37f475e86f103d62e9416994db0cee19d41d0874b06963a941ea8ea1102e0bf43fb8e9f29060ad26fed38d29be39926e0d38d1cca2e9416994a28de337f49c68e650de23adc2cd8ba505a638cc01f821d0f8a1e64759811d02923aa420c8dc1081601147574dfd9d5237f49c68e650de23adc2cd8ba505a638cc01f821d0f8a20a41ee8eb5116a3aea75aceb5050e3a9275acebd271a39943788eb70b362e941698e33007e08743e188810f8a1e64a6d8eb525fe067445d8dfd05123aeaa73c7c3110219c2a72cc7306862e5a757d42d1d5d53863cb87c329451bc69c68e650de2537e2d28ebc8de33af49c68e65174a0b4c719803f043a1f1441486f126023aa2759c0fb1d691bc69c68e65174a0b4c719803f043a1f0c44087c50f321ef43f48eb30de23a7c07c8655056a19dc9c68e65007e17345d282d30cea04743a287d28de34e347328ba505a638cc01f821d0f8622043e287990b9a0f2c1e682fd29b63a9475a92ff114e19dc33a86f107361f4c6804eb3a71a39945d282d31c6600fc10e87c31102536c33b86e71d66537c6fe4eb3888e538475d85a91d52114475994e38bee1892a70c45b1d51537e9c68ba529bb0a1418554db8ca63ad2a6cc8890c21535e23680c8a9ab0854a5f80b6a9a70004001826d0fda0adaa5ecd6706863432a5dc11d271219d29c6c21f174b38cca5e8ea529a652ec73281dd0796073c0eb824d049637040b48ea102a22e9c5d28393271a2dfaa69c2f91d7953461c98ccca99f022405d54cd8bd62ec2a5ed4bb04fe3992a5dd4bd1d3e52ec1718e32a97f1e043e054bba9760964a5d94bd1d3e0f3475b859b1d52010c10d87c3110210646e0816706ca1a94a5f54cb982630441ca8c1ea98f184c2b685daa97752ec75454c3807e530aa5dd4c70292169c021821d0f8a1e6471994bb023953262e18404a98f3a8475e8e33079a2e8ca5e8e9f0caa1694352803f296d52f61e583cd059203cc7198ebd05f600fc2d2821d0f8a1f0c3cc8881023a52f40a486a506ca2e8c75054c591021f0aa61c11d29831e5c3e1821ca97f3af432a8674a97b0f2c1e682cb0c9a19d475e54bb87960f3407980f905923a7aa5cc5a50caa52de33a94b5914652ce3e3821ca96318bc32354af873e22b2a56c3c50d9a21daa2ac1cd03aa5152a55c75527c307d49f054358cc250d2a54c6cd0df5529e871923d05f64562a52c55d0985528e01f8214a94302c40f481a2a93f1a04357549d8c5e12ec324549b8ed215d2a13c6cb0e9207b4a0e83a3284d515e0fb80d328ae156a993d327043951463a49450a88707cc03c84b9288552669db83d8a92f05c4a4ac6cd06ed524e1da9366a9231d5ca47c1f70972156aa46c7f7100d522e402887ca9131f1c3d9548785460c22675c39b19d5521696c802d057a0cc2a41c34302521a0c1925481828a13aaa3fc1f302b551f634086b29a7b1b343658d3ca8f7060c1d781b2a8f307c41cf874b068a0f52a09c74b0d96504aa3bc3cb0306078aa3ac183071550f603c943ca8e74e2c33753ef82664fbaa38c37928df201440a5447876e511a9dac1f9276951b636893d4a8d7060c89d546986722ccaa33c1f526b61d549a0881307b151960f48747016250aaa27c877289d4cee0f4878f0f5e4ceaa31c0b103d212cca0e9461a5ba03b2994c54102564ca42ad545f809e08caa2ec07902b5516e08981e70341516636586fa99e733cc0d0545788ee211e423886ea8ab031c0d95453854a4caaa28c557284f4d5c37c53d18e924f42a0dc1c101dd4fbe3468322983b12e460e53d990d2156a67fc18903c533ee03580ee99ef1ec40d14cf38f5e202a675c1710d9a4f640d14ce586f21434418880a99b702dc665c787105532fe136804f18db1dac3ee410f821e4fba60ec33b27851eee41b876481571eec60e8ce5015633ec258852d19ed307629b87ba964f4d5c2ab4a0b8f42282640b83d88f77282459380ab0f76339425994528f7702ac29787bb19ed282667f8b27141233dc60e8cdb03d64f3440d87af074214a467280b1034605cc28a8cf2941302ac3ddc4bd19f51dce13794508a4f216443640ab99f633ac59380ab0a7633942998cf70f76149c9aa8cf310d24d043b98ccb0306506c9b347738da205f43b98c6c815f218443540ab99fe33ec675942719ee14c4672851b19e61b2c2a1860f19b61d2c59381f50786282c5048c6d01a218bca158647015e02ac44c888f11361e3c9a08877103a218c14f867b0b760f640278227066e0c5c65f823306661f44091876b02ee1dbaa12c3d703464fd63d7881a99d733ac67f93f519ca5094a29c52b19ed5096593942518394fd66758cff183a4fd467d5423907614329facc6d0a5e33dc66d8b2703d21eec5058a09275e0e4ca0f8cca99d7336c60e93f5014e33aa9facb2703d24f3440d878f284533ae59381e9279a206c438941d19ee0e8467587bb210a02c49fa542b8c1e50aaa28c2c500591d9e0938125056a1fbc3b3541782e2505a0c0c17f030200b2a0bc39b282d50f6094815a908b21844224ceba87a14b4675544f911e191aa26d40b01dd511e0c19366a887156c9c9815ca87b50f467f8cf719f62c9c6758c6d2886511c672544b81da512696d886f26a9511e3dd8a0b1412149c9aa8cf30f1a332ca22c17d0da21dcaa21c53b19fd51063c3888aa87f) (ReplayFast.packedGroup 6 0x3a3416c804101f21bc4187865d056a1fc43cc8829023e04749878193029205442238ea51b75094e32582531d32192c1298df91b4a192c1298e8d1b5637e417f82d31cf2378c71683cb079a0b44079801d10a64bec3d448538ca60f7444e88a11102212c26b84db1c36214c6d24e1b8de208142f185810aea10142de8e7e9bc736946f1950d1c59385e23d84c49bc738b42c48e8d0ca60b4c42988a11bc619da429c65310a5378e37987a9850a39ca17fc3cb079a0b2416580f30046160c32685890af609cc73482ff0f5206c41df47a99d323a3473c8e2d0dce0a3c74a85eb0f52214e4148853088e4c023d4c3dd0de2081445087a90cde16d435285e11d21214e429882909b24c04281844f266a3a1217fce991d1a39e47168e7305fe385c6d2c2891d290bfe39a872f05121c3a129cda504fe3bc417f83cd07960b2c2c482c9004609cc1298e1b0c9a03cc3038dab0e6a1cbc3878de31d863b2470b8ec09bc70bcc2f58de30de60a047024de38de208141e68c6f19ba3304508822b06821edc44e867084a7378c1408e0304a2094c6d8cdb10832387a70bc04107960be437992fb199a3374450839329e50bfe6d282ff1de236ac6f18e171c370a046fa4e178e5e181c39a870f05a6386c14080fb0ca6073c0eb8e0503664bec44e88a1109620a426c93010a06111c22a853d0aba385a70dc2811c353bc614182811c4939263e482309b57192c6d585a31cf2378e1408e069b57192c74c8da5850238a2325c64b0b4e169479d464b8c9654746d58e292a3a192c6d58df51c3603ec6d2804307960f3417d8653043a544c3e287c30f32220408e811f0cea19dc0f395209b5739247788f7b1f1a0bec07d8dab00860874a8987c50f3220a408e811f260205240a88193088e3a946f14ef19de21a943b693151df6111c1e583cd05a60bd41648f9303623c3a77dd50f0eda111c021821d0f8a1e6408e811f0292064c7528def02a21b0c77d5315888e010c1e583cd05f608743e287c30f32220433a864d05a203cc98a8f928edb010c3b6930e9de3010c10983cd04b2549417d821d0f8a1e6441493012a52064c97f81211de205245d1952b87720c2aa94c44704260f2c1e68f9329ba0b22a92c04307960f34a879525043a1f143cc8829023e4c3c0c984471f260b44a93c5830af61782752c0451d4954961778efa9cab4c3c98486129c93395c7248e3b84b238ea724ce5500860a1471f82e9043a1f0c4408e5f0ca622ec72455238f8a20a4987552186860d2ca90839b1a01548615183cb079a0d0c1a58d0102e2068c3d3880306ee525c3288676aa270beca89821caa3f16a42f055138ca603ec1f186f1040a0f043de87c50f86212c3cc888109ae136497f811d0cea19dc340812b0d9605cc0f387450d6e4bc4457804f1062071c3af808d0a194c16027815100f54bee32993049ecf13941f6849097270d041a58b929e8b11b42654ea98c1e4bea6eec6ad0ce9192ea8e864b1bea377420c8db69bbb397c72a83cb079a194c70682d32a260b2400e8ddc9c930a2472e4ddd808a3772706c0450086086c3e188810cea102c3568e491c7601846eec1670101192ea8e804307ba1bc42da820507960f347b3821b0f7a1f143e18799105222047549301083210542058e0d0c9637747a2804500c202040a48167023a3bc407986ad05a2193433a464b909603ec32992ff023a1edc26b84d90cea19dc0f3812b084a1b2c44f86ad0c96056a706c84b0de2081470d8db11c2e383407d865300c21edc26b84d909b61094200847b1c253aa67548e289f07005400e80809d533aa413c8ece9d53010c10d8f830f8a20a43cc86f10b6a0f2c1e680fb023e4c3c0c984471d520b447c9c01500460322754c64d1d513d9ea8e80430de216d41e583cd05a60bec16482cb01e6008c326858904e638a47678f83259e3aa61ee86f1040a1ef43e2884b0f6e20a426c85eb0be24c3c2818f931ece111c754551daa3a3cec17d8e4288d311a4754551d842e381ca8e82891e69025e1e585f9012d54763e188811c0e3ca41428f011e76194c45d551ba646184aa7ec61329fa222aa8cc5a1006a4b3aa8bc5eb0bd23b2ca7d8f5caa2b1f743c294ceaa270bc417d8e3a9ba30da476146f18de2091c6e855118b1209caa87c0fb1f05543607d8e8caa171a9433a55098112022c76194fb1e35541e178821c8fbf17c43ef935caa0b54142cd85991cf1541679785a71d21540e2c086249ba3374437854318ec6176a7a5c6a517460d947734eb3a862176a6e8ceb31ba23cbc7a58245081a378a04bc09704e5540604480b6a9ff15742654dd1a9fe37441228dca9ba33acc20582451ba153fe759841308323c52a7ec7c7259d53ee1e594f98c06028c13954f78896184aa7ac5eb0f6d53ce3cc811ea9e317c421654ef97be53a6a748d16a9db0b4c1654ed38d4a0d9476954eb8b021102a74c33f0686353aa6fc0fb0ca6135aa6dc5a50439501e01a821aa71b1d5c45c4ebd8a8e03640e34ebb95b60d0456f47798ef21efc9674eb790a61f1275ac76b0f893ace1e68eaf8b92019c11c4ea98bee4cd2752c0811d43006c0644e9fa80e4c3a719d3f503411bc63788e329ccb1f143c280ba9bfb11ec30c4dc180c210125d2c08b01751bc67598dc10f7a1fa43e18881174a0b4c9c68e65007e1f143cc811f023a))) (q (q (ReplayFast.packedGroup 6 0x2084415884b0f36136408e86cb05e611cc7b0889f08ca119c432885f1f16388c40e88690dde0664a57855717a111ce2608447099a3dfc7c886531cb603ec79993011042212c26c8173022a1b2c441804107ba2d6c6d4854d0a7e153c5f28f6f08da11ac7118f8b0332022c3778df908e63d3c2038eb908020814025875e88e7137c26e847508e64bf25f2ce5b1f223dfc07d8f3300821304223930110561e6c08e82fb1d26045426683a31e1a12545f28bed8516388a5f2c421014e0a3423744c1822a1b9c2a4854b0a7a064c26084cd9cb63ccc7bf8f9100824c0407d87d88983152c2a481150dce14f40c9854d1cb63ccc7bf8f91008254b42d180fb0ca604647b0879908a2228471181b11e1a140417c950a822b15242a78115099a13047b744cd8a9213345f28be997b6126c5f74be5893212945ee44cd8a92153c5f18bd909622f9208ac5490a6a2fcc29b8b8f03da152c5f68e5b088e2fa47c58b5b1f221674a9e86a527123ccc7bf811507d61334a39553d8a922fcc5ad8bf90d021d3c2ab938910da0bcc45586b697d3152c2a7953d2a263d84aa18bed17d2108c5f055439cb61c347c88f0d05f23e449c4cf331efe01042d180fb0ca64e22aa0c041260220ac3cd811d2a7f03ec7bf553d8a6a11ac7b785490a9e2fa45f984a517ed54ee1448f8aa983530408b553985163a4aa9bc54d0a96153c1ff84010b02006c2225389823a4e2433b553586620ccc15f82370b21131e3628500887f15242a784c6887b152c2a79345087a10fca898e230bc6160400d8f8b26963d3c1ef859f2a5a4c2c45a4b5b8a92153c2648b5aa8670364a19553383da54c6a45855a8fb31f6408c552f81f6194c983552d8a96153c9a295131c46116c7c55529a6f6154aa92d3a907b1548e3a984bd26aa522e9cf86489b0f02dc3c0876496cf1b44a45945296b73dbc2a4854d0a9e2d6c6c28d9509522d925adcf6f0a9a153c5b384a5097a2d6a5b3c54d0a9e361c2538b66aa431d541e953a9a7522062a8ed40d0df1544e2a5854f2a1f17dc21e542580c21002a04c4b5016207a43a383a128125092a7dc68102561d441a583d9102e1e8442c88ab02b653de27284130d6d53ce371818f0715534e1d0839b178939562cf8e54a793019c9e45481a6f61aca1fac3b1227508b61ac83328263015c11840598f6e0224103882f176209ac1f1884b0ebe136426b813101ae08b41fa932b100a01627e3cfc705ca0b9c7d54fc79f620bec7e354198cb619741bb53158b424b3a3eac7850fa94bde2e18402a5d74bdc9ca4efba5fe136442587949de30be40ce92fe9dbb166c9674edb85ea067476ad2f704393b4e30184429d9f116432086129d93022c22980b682030f8c08080870ebd397e0b2816103c538ee2f4864129ed37e604585e91bf138e62f4842c9c6f0be497d819d11421e6497f4e0d8b6a517a3b8c7710f6537e6229842c9beb1e6c08e4de38bd64b3c9a78bb0999b1cc4394870e90cf1a84a4047ef811617a422992eb08591ea601d80351f3d0ace08182dd056e3b2410e4097856615ac10b87bd105e1fa404b42b38566534c3f787c30429182e2d38043259d0ac697287be812f0acc1588571001209b2041c2ff04a63bc430585a700860f2c1e683091bf237d40418ed51dba08743e287c30f32220404b819b8f5232cc65a8539072a330204bced51c72025c76d92ff0ca63bea04bced51c720f2c66180971c7203ec76d4097879a047c08e83a102920cfc76986788107169c02183dd0de20f2c1e080971cbe3c3c6d780f9043a1ef43e287c70f3220a408f930f0326066c0cb87a90636020c6618c5f0742378c66680d50a561ddc663887509561d5c2ad408383261ea41b480831d9d025e37883cb079a19544338e3f012e38dc70683691cae32cc1878e3a90cf19542d380430de20f3407c8867043a1ef43e287c30fd21e6444082b5023a19d418781490d4a0d9476f486781f219542d3804310ce08726facdf90b4e010c7008df51c0a38a407c821d0caa219e3de87c50f861fa43cc8881056e219c77dc39b0ced39362d38e2580860872305c2ff1de2094c1428e011bea38a4171838f0b4e010c37882871c4a182c10e4e1b91621aca305c65501f20f7410287bd0f8a1f0c3f4879910522204433930f0cee182c3db85b51c3639326fccdf91c720bec76e4ef185fe094c7038ef1050a381a778ced90de2390c778830f1dce0b8ca518ed91c8603e4171803f079a1f143e18799110204740a483091e760d942d286552a153bc607c82e3007e0a2479a828504f216847808ec3043a0da43de87e905613b263f487bc9d83113c7124e7fa79a1dbc4094e6b83d65092726c655056a0adc33b8675061e0c74a0c86ef0d6e22ac4034e1b8caa03e43de87c50f861fa43cc8881056a0adc433811d0cee19d4187831d06de079c3a281a30d6e22ac3d54e0d8b4e10647068db69bf30b941718e5e9bc7169c02183dd040a08a4a174dab889e17a430b40838de208141e582af0726318411582290f661d7c2f1808304e536961878350812f169c02194fb012e393472e821d089e548a681c46d29fd22c640e88b090a7214c74842ff84a639e417f8e6f04b23a4412b8853883236ea3f8c75107b11ea61e583cd196632d41c98c0e8c97308c68383931a050bfe17f85a31d310bfe7168e6b1bf2) (ReplayFast.packedGroup 6 0xfc2e944dd807a1372778c0391de136ae2cf8daa9c77165471d4ebd87923af2a1bc0d9286d4ff60be93fca7d307d4a1053a589424e92904c1f727d105060a09208845b04e411647a980861ea2a4bc39b292d4f360f593ccaa1707b4a0e48b587ba22d2452c2071149225e1018896903f1d5c40f54f58b6616d48de5473a8e653d45288393134553d61ca83a112f151ce51b8a77073625faa25c40f082a45aaa14c5a71d3d500e04485eb04d54f9621a80db09194e262df85c10e81369616b8da4a6971a0c191531985de0bcc7ed52a18b0a15f42f0503fa07e106c2079028a07f4a84208903e96e301942004b5da6322d7425184bb1b152d7698c8b5d09422dc29a2c5f30b52164298cc4b9096e127c5af52df80c6078a938d271097212dc2558b54a4e349c45b884ad16a549c625d84af1af1482611a8332a1ab0f449a188b29e6743547998f4f082640aa799d0d51e66406c207901ea1ab48247a790d5205548267999016a1ab3d3c20d926ca0734624208917ca0573d0c9414f4f882e3d3a813c40b082a45e27c8cf910816102495e4f91a54a105494f4f8b8b6a08c27bfcf7f05c60bec9064f7fa2360b9486b4f6f9ede0b94171910c9edf435417d92089ec33d8490782fb21b13d8617282e3223d3d3e20c840d25353d0e20d841124e13cce79990390816409a799c415081240aa3bcc77900f52546a1a82ce929f253c4a885909e1b07ac0fa81f115a93b761c8839318313b6e31680d3103620643c78849112a4f940774ed58c6e1642766c0d1097a512a75fc0d3095218b423c4eb9814214442214e9f80863a7a67fc54b19fd3ac631695229d4705cc6e14df583da06826e1c1ed03452f960f5942893270d0419f8bf090cb1d3ca3e484f8caa0ad23c1c0fb29851abe01f8ed48ba70bbc10e45079bea19da203c5d30a0e106420345d38a9a153c35745af806a3b722b3c66f1e85141e26f8dc2898f00fc76d42498b9a16bc2da85b31d72101c43288790b6a16cc75c8407098e3ac4124823f17c9092617782491d45131e3c185b30b6a141c4c980410b6616d4263856717ca106412884068acf159c2b785d3296d131e39687390b9a1b1426385490a9a4dbc28044c78e5a15242a687390b9a131c2d984df1e92213c75f80fb0b6a3a8c0a4811d0f32228476685069def111c2614ecd8ace15bc6ee4ebf9d7e00fc5f24ebf8b6a16cc26f823f1d613ae620c87829b87091475844078a9a153c6e984071b853a8e2a6854f1dda101c7514be58a9a153c5f249939326391a756c5490a9e11b42614e9383ee4b7a733c2070b2a53d272dc1570f460f5271ac27f1e25388e3298674887f118421f49939326102c7254df583261b9c29e442d885a4c3a6f3c419011936a62da804f0461332e20c840b082a3d0c26f8dda97db00ec76e4be58b6a16cc73384071d052d6e0fc875707b24cbc9c34879811a21e42058e46932715342a78419080201846dc4879811a392c26f8db90832391a427c54d0a9e16d42d98e35080e392a41bc84908ed1f6625380d303ee500c07747838a9a153c2da85b30d5f3ab42038f188cdf15242a784c88a0f15342a78ebf080e3d5a260d39f0c8d10be2cd9318885b20ac3c380ba87e7533c66583ea851b011404041158d5e22ac43c408d9e660234223952d1ec2112421f8f6e811b023479940b58eca20dc6fc408d8f063e442d18115261e209c440842d1efe194c72d80fb085e19bc33a82fb05e6044c17c8e931e1a0234377828d1f15023698788211096135c4158f0d0d961e1c1ee80b50a6e141c2608f6117da045409587871b52152429f854f011a022c4c98c4b0ebe0fcc5f28f4e898311cc26045078a0e05f47b0847308ca119c7668f8b0ec2388a05acf0d0d961b9c08a812b0f0e36a42a4853f0a9614f40d88e23016a02340bd80ba816b15242a78d6d07de3d3ca9b8be501163d82046c1f30aae21b443487a110be1dbc0ad850d011a038405a44cfa6f61ada260c4671d9a533c711442f8a92153408a81490d4a1402216cf7f1f22168c98788211096194c26c80fb1cb509f622785e9109e1da441b8827085e00041f541159cb609f47b081150116388c00480010fb220ac3cd811d1f220be417d84c0822b1f644158f331cb601045ad827d1ec204542f4844f1042220c2178f7f099e10b41f08be507de3d3a5f2c54d0a9e101c2008eb900960814007486580c24d2a3ecc1151e6609f47b0844f07d61e0e0208e5a8c07013c3af44df8a9a153ca124115822a54ec7114115822a3e2a26ec451261d04563c18e5b00723e4413e8f610116137430184df105611ac3cd87871ede02dc0728de7022a059c7bf8ef70f2f03ec179811c8f0709f47b084511e65137e2a4854b09bd180e9808f3289bf064c0ce853d0e1a3c3226ec03904fa3d8404580bb0f061e5ca9f811884fb09f47bf44cd9bea20aa23ac54b0a9e11d2260d5391e1909f62a5854f04fa388c23ac467268909f613e8e5a88e7152c2a780a30c06111213ec27d1f1610f6232951284fb09f4799803901f60f8c3ec88b484fb3e440c9847304fa10f4799427d833a3c3408a844708c23ccc7b7954126020bcc17d882b1dee3a4c3c381671bce4c7c13e8ecc88e715242a586e70a7a11847998f6f2a6e10247a741158a9204542608447099a396c7998f7f1f2203ec02086532602)) (q (ReplayFast.packedGroup 6 0x2cce5998ebb2c7f0d2c1a18b2a96672d2c574833f166558f60fb874f097202f2b1dd63b073e0e84577563b95fe0e7459443fb87f601a2750c017004a0322008c0111d4158e61dc81b297d348f487182f92429127e24f8be917c52e065c28341170115560b88554976b2f141a08bb4ac6f57941a08938ac6b1d146b2531580764c52b19ca73067e28c2b18c40b21bd58be1cb8d2cac5b0afc181562b84a208fc1995629813e5852b13c75107a9589661c8d2907363592b11c395185958862289102ac3f183c9e85601ac0233646958397187558763a787511ac156ce5df834117a552f6ad994bcac37183c6a7561983f207b40f98b84a90b0504a4255db8a8a576ab0bc3a31ad558562fe8272aaf355e466c56138b8a0ffa11ac01f0036004411a92d900d158463078ceaac1f35a461d839b1a554b265d389eb970a0e8c5eb494392864b24055834b1269250e4f58a730692250a61ac391073a0e7c61a560d97a2079c61c4e5b8256396ab05c5a90b7d582667e83a11835581e1ce839f18b558161ce83911865580e5fd83a118dd5806b008c1b07263322b00c39d072230c2affc39d073e3032afec39d073e3162afdc0950126078aafcc10906f60b2223cc06308050fbe34083ef08f21392afbd39f2b3d57d615d83f52be7074c1985571841e084452f9571146d57c6aec8a18a7f70d2c9fd55ef8eea52a2af6c123066957ae3658d3aabd305cc462485b90b6206aaf3c05d028d57964a183431435578e458881eaa831714aa055ab83d60e741ea4f919f2256aa389c3570e2557860fb84a70ab5564e1a39592ab07160c2c4863aa9ef044c1ce9582a7f704ac34081f10ea20e8445693fb102e216445594f6ab07079c1ea881710361e843d79582abbf0d140554e1b869651e43348e1aabbb202c1bb55cd8e8a5732aedc681295957360f695ccabb30834108832eab9b0e8cae65583ab06055aae6c6692b9a155aaebc8b70df133cea4b839b02e233ca2dfc5bf0bc13b5631c8ed4abab0b0c1c45393a726055272dc1f11cb502e62ec80b89cb7044c1ce8e5aaba71cac39b83610d894a5e15f833081730d0405c4713857e4f9a35cd17d081a45ca35ac6b90e261ad2812d025252e106493555d18e92154aae7c1ed15e555260fc839d2a9154a6a9480b8aaa31d3caa855cd90da21ac455888d0d6655be38c93648aab55bc2aa47b18d9605cc37c87b103412f6609593fa893f12ac24f8bd886eb1b341ba4b27964e52a2adfc8ab111a19a4adf55cba47248a4205921eab9303ec3574f919f224a44207927496cf150c5b35575822655d2ae3c78f101557163a7855aab87008c00e80deab6f07bc08980b12ae955fe8f5841923b505160a28334aaeb0e8cabf4b67878e2d9a9c0d3810ab53d867b095752b6e464a7bfcf7f231a4304173914caadf4cfc6e141a7834e55baae0d11f082a4412adfc6f70e321acaadec2d1060d56ee85486ad215956e67d190a908324242adbc2e705f6453aadac40922e556ce1a5833f1a4156c68139188a6434c840ad55af87425532ad6c3550615478e8f1840b23b556ae7c89286a04f409c8b755a985760fd2ad3c1d306695696094934aab471a0427255a18ea6156aacfc7530aa555d67b090c29edf3dbcaba4479838211e2acec419082645aaacdcfd322de10648c45327a64e01eaaccc043261d565e34183430d6d232e4658814ab2b4b4483f9079089e41ea374c6e910ed564e1ce954cab2316f41fb558f889e0faaac6c0fb09ad562e0a283329c9339243de481190222262674cb25094633a2ac4c4b90e9e5622951c40d23cd410e821928f081a4a8aa6cd4d90f8156260fb95878ab64b7407441318b7a04c2ac2d21f200210349145459874222b2430c86110291f5601d87d52a013f1e01d87d5000133de0b98cf728b1069e1098fc71f820b8c7fc41a5834a06d40d3415d807e4b3a0acc15d036e0562ac1c1bb0341560617d9428aaff542c99f81a68ab31d242ac557d89d61402abdcb2b067a2c62abccbd30692359aabbd1911fb210648ba53fb83e24feaabad181217e0b9c8a55543aa8645d422b9064aae71d3c05e5571831e0e32977c68325de50f2ab7cfc71fb5555e7e9955722dd55b666c954b19e9520633494810ab555ae81790450816408aab4c06509d2101260ec1291839559e3a286690d655596341812925f9558e3a7956183e6156aaaad1552aaa3f22aafd19122fe102c8ba555d8d9621daaadd30907d5552e0fc954aaa8311fc03384028027004caa055599fb610348c05557881a45e2aaac40d22ad554e0198fccaaa307b405e554f88261064939554da70e4cbc40f554b8eae55269d6881eaa8f13e426444cf8aba132205ec4cf0ab502e634186b6800302f400080b8a5ef018497b537ba6f6156a233c467215555164558892aa87115422c905aaa83006c040553fa5264ad422890b2aa7b041c166553b80c2100aa9cc65501f20adaa9bc0f9109d4ca645486b28ef300d43bc4edb89763b6a159c65d05654bae01d92ea8fbf0f843ef50d583e64ca26eec5971bb940ae0fa90d49e9f3d3c81552fb85f24bea71bc59d1c6d3b3e2ca8ecea8af129ca2b543d83de50f2a32c4b528c94f7e3aa93dea7c707d49f153c389724f0a2acc3990ab14d162df93449e87105c7a1552d83da155a766c1f71d99544e01d92ce8ba7) (q (ReplayFast.packedGroup 6 0x119e2bf857d0af215dc223845708aa11247138dad1ea637ac7b28467090e01140309569266a02640168cff02c602026d7ce611b5e3cf420a84551f1e16a47ca4daf9e7a39842238daf0a7e105c20a840908ae11542248df11f1e3d547158f951ed2170c97b84851b8217dc23484e70a1e1d043838624addb151c2a185e908515bae1418f94add3022c2154e619cc23cf40208417082a37c47c78f8509aa1da4413930f0b4e095474d44d58a86151407d84d4adcf0a2471556e584b63e3ab71c09901915b861448f94adbf20bc047826d02ea1d7ab6ec65d05695b6e23d96d88a4f568429384e49da70f3434b87408147028c76956d980ce5b72acec6950d89434eb6c82fb05ca434a951c4192545475e8eb91dd08263f9a35cd6db2b3a1ae2b6ec5c908055b6e7eb8fcd08163f3ab6cd0bd05ce4522b6bd43505955b562d294b6ada70bec35747758eea4d92b30c1f50ea259841ec539b81b24e6ab68c34b16b51a4634986910b215b3e25d875510c61e44a4e56cd87b20704b65c8170f425172505c1f5067e282ca1e56c9843e0c2ab27c61b2c9d52660fa949886bb0d749e956c783b61242b62cec925e637e2a4cd49901dd568e09595a2a8bb07bca2e56c38e3a1922b60c34b26595afeb1a861087e7116c1f956bd8bee1112b09c3ff2c265aee2e3874099d34e242f04b1d99d212ec2508b1cad47090cb5156b983ea3e92b5bc62f2bc95ad60fa83d6ad6717643179545293d5ac60fa87551db60f5a3f0c62f053e1f84af256af8c5e191c3f0829eabcb1d34af243ef8c5a1d342ec86491126226442c83eead5b526407656ab827205a2b38d671222d530601f94c0ad53096c12c816887df21241f753cf83ea4f3c07356a78bb21adab52c4a929555516aa2864880c70ffc2028063091d522e3a684b729155a8e12281689173087c14847838ea222e2090c5a70f05046e090800302355a4e101804f2d073ad410a55338ea654cab38d0fd0816441a84fc3e5213d31661ca8c58ac4b59c4b1255cb8ea61d246b44c27ab96309c911840924554c160199304a5f7167497d4e37807238dab2ec5a72d2558d63039682ac3b1d3cb1a55a583de5972ac5c74d2c394a5e34d9296a8d70d0cad253f78c6a4fda389c69b0e2550ae350958a876f0edca3550a3896a50aa3b3c1290ecd427e2e28590a11f427c851845508b2112c847507fa0fe5a8c22a845920f15a8e83e845b243d41fe91d922508ae41fab50c74f0aad5a7e225921ca72707cc9c94d339a9a34cc1c98c44a147428c226845724f9428e84b844921455a76204841524a14b2e10b94c50cf1362e96584ab092e362aacfc15b0f471e8c1e852998962130282fd0610892417a81fd03f256e4a64209903689831d4c260959ead370e4c69846438c8658daa78c3bb06154e8ea7896368c874e8c3214fa5a9e24ee27d0cfa108163e92952c419081a4a92a7dc1f129f553c69d1968081230244a78569988164042b4bc057260d5a562d19192a06b4cf4224845520695a4e2cf859923215a462cd85a12d1f169c9474ff78ca619547fb568d8ca619dab19c3932c6559eeb3d84ab096e2a22b3dca85095a2af2a98c7532a6148e690f9001083248e2abfd101082e3ef27f5d57f1fce3fb420a8feaaaff55fc20d967aad135a24b45d011201210548075689ad12106c20c9246ad13492420b925ca9ab0224a6a5687807e3edab42c5a104395a0e2cf9346ace7404c93284192495089611285acac1b59ccb06455583da15529d4c75527524eeab19c1711cd5309eae58415081e486a5c0cb81184d58660f8834b2c6d5836b0c960c97030d2c5c0548bab421764a4555e58bb219224c9c9932c660d2c5de4c5babca316a6fac1731be958de3aa83d897730d041a58bb8abcb58dc1a595e4ad031d54323567fab3e4e7e9cf8644acfb347419f8beea13b103484e567b882e4772b3cc7532741190e3aa8642acef1cac39b86c4aceb4e8c9dc553586aa5764a9a5673ac3207c40f58b88ace359c41ca83a1185d59c66a0839318a9309e613833f17192336a8588cd282d35161c88d44ac67264c68f4d0597920cfc6824c5bac662592619cc5b072a0e846194c5b98b60e4c6a255bdab7a0c2ab37cbf9067e3492465c39f119656aab36c451246158a629a8d4aa9031d3ca40537b8e9e4dec432473d95e22d322fec73f0e7a17f413996290136078ab35d34b03760dda9d3c1f7274d4ff643093fcacd30e646934837906e206a9d3c0b1274d599e5a683a3163120164029496a1ab05cc86a565180ae08ca59ac39f2ca12bc65788af307362cd2b32c60f295157beaf79416987f0e5c1cc8c3eacc70e7c1cc8d2cac6b1d44b1a4af1872a0e8457854af8cd21d140fa8347295e5986458947caadf55bcab3565f85ea446ab2ec1f103ce2bcab2dc5f30c4959661d6838aacaf337419e8d10acab325c630839918f9594e0fc855a854309841505651873234aab27c61f0b21593644686f4ac97592c5a455498eae5522b25c4b11681591eb239649ac922d2c1a48adeac930d141a38ae8ac8f02ac58c834b15b15916aab82f1253f4a1c94f840d207931761a3834118b955ee19c8c78a8d351a4abd8b4aa8d351a41a38341162951a6a3480aaac8711e427555bd875a56f2b20c7330e6e0eb4af9c2bb2be60e22ac8c4bd0966353275dc0572b21) (ReplayFast.packedGroup 6 0x39e404b8f01050a381c48082d3050e3cd49ca87bd0b4209dc76185eb0076542437882051bd63ca41f186532d260162006c5eb06de0dc432a830f056a003400380fd118615a430881eb03ce0d32308c0b303ea30822b4c1c7103621ec2b48d11277218422b4c74b0e8a0d3a04bc90105a60b5473c83cb012e3b0ca7c827b04f23c6c79a8e070bd2114c2d093bf0de63cea04bcf3b05aa025c1b48ed904a639e401d8f2910e61f143cc8ef11c85025e16a8e79012e3b641298f290076372c7218f3b0f8a1e64778409792020b4c16a8e790de227847108ee7061e085c2b480969c43278416a8e791b9600d47244dcb92020b4c16a82151cf127863de89e1105e0b545d8808293c31ef43f4890105a615c415b80f91c85240616a8e790de208146d383cb07820f3471089011cb23c0416e8c5f1966330c4f0830f063a0c6c1148ee704b2095ca828dcb162e332410b803503ea0344b1b862f28ce1d543de881b1026071c43b85ef2dbd396648082d51cf209dc14282871d86381c79a8dd1a99a20bc3de93149203388416a8e791ba2381c01d890105c6390a6e8c279050a3742724c2571b95240679d8e211c8603e416a80831cf2369c37883cb0782169432a88970f7a1f143e187c1105e1fa43cc888111120ad4187831d06363b9c4808117032606740cc81951e0209dc14383bf1d863cd437383710bd6500cb5f8671052a0a4c3a692fc92030b5404195091c42390c07c8e790de2095c6e5969300f22402710c2d51cf20f2c1e68ed91e76094c1658f290076390c32688a705f605247a596d49bd73ca407d8e4285ab37ac76c86f104963b9c18783cb079a09fc10f8e211e020b546594deb9bd6092c7734e2184fe09d46e8cdd11e0137ae37882531e52542479d8e4307c603ec01c82f31bd609346e54deb840a013c0a893b29b5f00e40ce80ba9b271684a8d93149b230e6c6934d8d83e207d45724d8bac9e1c3a6c4c5eb0c2d361610380890ebd35f61029696831b15342a7818c9aef13749c5968c9ae31694a5a968c9adb12c4ad04d098e960d1c45688172b7e2052625ce49259d2eee33486cd0e8a0a9419e95d70fea200cb354b6ba6aa4cbcb1b418d8b860ffa0c4c18d03112d9662884bb15f12d8e5b1834b06822eea5b1cbcf06863422460c6f9281a589a3d2c18f0dc60e22395c8c10d3320741eb453facfa35820c4c1890059144e0ea84870a25127e1a192ee886f4cdc40a93cc85170754289427d831e4fc2017c6990a8e150413e8437005e147c6c6402f96ca13bc24a802f05161a6421b827d0a82127c24583e516c6147c562449f886e1a6413e828b0f4a00bc29f85410e561ccc39f8ce90a3a147c5b58d7c84fb1a6424f8b6504fa1a6428e8d8b1ad909f624a802f05161a645b2854104fa122c1f28b63123e14742578a8484fb00bc1458b650dce1e946d785430a7e1cac399873f09de33a47af8f7d0a3a377c798965b04fa3e225b2c5450a821a645b284bb1b292dae7af84491e611a6627685150a86151434c85291ae12d8e245848f07f2075428986db8db61b7c2c8485580f22d4a21bc4370a8615146c985450a8612ec5b1428b8a8615142a0828b10aa2dac2948d9096d7151c2a285410a2e10c46c248558516150c2a2854110aa35cc28a8d7090ab0a2c2a2854110aa14542578b6490ab0a2c34cc5430a8a12b46c9428b851610de2a1854109da10da2dfc7c72629127e2a18541086f366425d8b6a851713b442a8daf0516127c28e83e709e213bc28f8c4b1bbe1da441387a5005e36bc24a86252cf610dc7c48e5908aa4c0221bc5e10b7e1a6421b4c4b89de13c442a849f0f4a00bc24a8f7d189617842df84378b8610da625c4e708123d1a42ac02f0516127c28e90ab1ada115422b8e270a3e189224fc50f09da147c277849e8d33170434c8590893f369c3d28f31005e14fc3ae8ce8886f5b1cabe428b8bee35dc21b84391b1213b46d78d6d08b211542ce85470a8213c4290851f1c123cac722849f189636346ef811102261bcc42a8f030f8e0a2c10e8e7a9adb151c2a084ed1ad936263d28f891e6e102420b8f5325ee37aa6bbcd891aee38826c4c5470a86150421984ed1b1135de2a1854109da12b46bb4e218a8615042768d98907320e43b48ddf1e55379601d88728f4b105420d8dcd1b5e3cac3298ddf109622743d28e7b1c8a37741288ee89bbb0bcc6ee47a59bbe21543e38e45007e39823cbc5eb0f49134e2a385432dd100be0178dae88cf0bec08d402f8b26150c2a284671d02105c20a84091bca3d340308f7d0ca6134c3b48827005e1514329854309a621543cd814902ce396477a80410f2d00be14680811c4200bc22b930e9d03119c2bb85430a8a3cc4207841b1e2e37340308dc11e56194c2788081005e011c7228e7b05f6134c75b821a9cc30bec10d4e2f808a5b8a6efc6530a861514269446788ce16ac73d8f2b1c8a13546dec8550f8e225a6d6c6530a86151498a87bd1096134a233c5a9082e10242338dad0b5638bc6de80431bbe33fe2a1854519fd38be2d585430a8a38bc74080431e8e33fe3298cff07d538be2d58e2f1d1e010c2bb8dc100c20fac41587c71cc24c5470e4e61808a13c40404e2f8b26150c2a2865309a61da4413930f2602010c7174dad8b5616a42c985430a8a3a5c0218f810ca64c3c67fd39709a5))))) (q (q (q (ReplayFast.packedGroup 6 0xa66341946b27661aca118c3db07ce09f4290897b11ae25dc0bc86032905013642f803307ce4dc4b7b827d0a4225ec44f8977295a1adca358f0329060a642d880f9009a08c408f87990fa15bde1f28a272b2e104c20c926eade725a456981f30e9e155c43a881d2de5243e1f2812b0252243a432c74f07ca1acc4328683121d5bd61f289ad10ce270244fc3e50d021a0c44f56f3ad821382b26d64d10d53c8e3168f22ade3122c4a656ef874239aa081c65d02055ba69e684e0adc70f244e656dd956609f452456c38eaa1922b5fc62f13995a9e29a8946ad4b14b44d0525988a249629fac3a128b64fd4a3c56978c5e4e2a719ce332d695a560588eccad231b2c3a586f8acfb022c2f8826ca8df0f244d449dda8de525a0ecc1d90e811fb64ee886713ed0ade34b832e8207040c1b482b70fda4d72b3dc88310421372b28c183070953f62d384dca9af06c4a6b54d1878e0f0c1a6542f840600ec045942ea8c3080c2d085e9291208723b6c5a70ed930d62968a0294d729ac4d44a7ba9a230d2539c7492bd129ae068890294cb0e842704a6188e2132252ec0350b4253f252bc2b104290e2615d832f065a1cc41c449b98c5e275a4c1c5bd2ca1243e51a8867155913862708a5d14c91386535890f13723b3448784e114f614d429c8a570162260a52ec4e10a5629ea285c1f701d9138628584e1130614dc52b860f14d5142e2858a6a943707dca30855a8a17142c50d8a64947318bcb3c4a1b937218bc48781f7097a59e2285c4e10a5a260a270d67b09c214a453244e18a1613845398745143626e41e483e70a8207b42ab886910e221eca568a388a175a5c4dc44e1ad2a59f453287492d222984365817309de29740f6854113720f242ab95e910d2217c28584e110ee5a5e3178a6aad2b26e4068890ead231474b3d567d8a5259ee52b8a6b1372519448750aba15641eab36c5e91af94f6e09483c727b6516ab35c95504fa24eab32c3e5025204acb2eca292cb7219c55053cb920e219c48c498d931a2b0c3a98aca931b1d343a78abe913f25dc433898c8ab3542c2ac93ea908b4f2c422889eac1f02c47a94a1b87ca1a0c3408a1b10ce2972aebc2bb060557561cd94a8947328e4365827d14c157161688302ab7f1ccc24955a385760af26bbc5a31aed55f6258860f2cf151de0fd9476a9a30e846154c35985630d4a685523a47a46341749260aa2b45dc91382ef22095426a8482f720f55426a8490c705c242daa84c2df05f24542a82ccc919b233f41ca954aa9971c1c3808740a97f0d1caa554bb87664e3aa5ac5c70d4237029c0c1ed2701387e7c3845b1c3d52961ca94a89ec7116c2288f62a8ff07b49e850d38eb21b126d3d0d31b4d17ce2f985f50e81350e094834328fd3166310861d0b2130c6b078c5918620e846a14c59872631629dfc44f24612efe5df93bf067e0cec66c52c1a582115495b5471ad2250e6b2e91750b2a45caa06ccf509662c929f8c4bd0ab14efe5d7833917a534be1d18d2e977f32f45df83451a1942be22c906a9c87390c8578e43277e42a266dc8b5007a336a9dfce4308aa42529dbd0c305be453a9d9c655056d4e9e23294e2a64304ac99095a2a73f497495e86f32575211e06993a5108e4d529c5c4b12cf14dae0fb95c4a60712d4a5841458d4205126d3cda722ed4bdea8a94cc84731724121930304714bbe2ff850f088547ee223845b08b253fc8fe50db8ca65b52868c0b1023542ae17282f705f6434283dd07b05c60bd48fd507ba1ee0b7486d435d8d2e0d727c4d3b701d53df634096a69ecb0e4c9dd4f5f867e4e8a7a9c1710736068a7a6c6170b7e222a615d4cb186a30fc6154f4b8b521892427c7e9040a195407c87b70ebe08bc4274f3b854a47b279ac54d28713cbea1a82d09d531d1c7544f298af61892791c4a91f493c6e32980fb29753bee1bd82d0837352f45fa40f181f6131c17a856b1df503ae07581b901e13c563a68817103222ac44a96c30d6d3c0e1e381290eed1bd6333860d0de90e260e983889cd71d2c0b98e6a8a1b034cb5240af8ab602bc2864f0187264eec0b894709deb1c641bb4ee78dba575276cc4b3274d3b0e3a396649d6f12f49cf935497770e645dd4e978c5e548a724ce492166426422a90ac9297295c529802c928f252c4a3802c9d1f0914a154e819d02577c5ef4e81868e0d2c5d443c1888e0f0402c4e7982065b72730c59b042d396672c936b23053966226845722d93926724845708b64afa724d29308b24a1a721ce4308ae116c95d4e43a51e11649414e218bee110a703d249248e103c9214deb8bba177c2c84dcb9b9641e483e844920f5372e6e5921f089a48726e5c4572cd9369e10990d3240a0b8c88249e18b4e166c91149018b3e16642d192c290e71664b4a461188ae116c8c540b380760874a5f80b28ad316342bf86248783162c2be862485ab16042bc85e0857b1a5c19842b5857a0cb204bc181036501662ae908e801b0f341e086f11b4e081416a8e7912020b4c04b8f0104ee0a1414383b907763b0c7038f352a1200ec2f5939526a21ef43e287c10fd2222479d8059001a3b9c72180f9109e08a43b583df07c23c5478d82591e5e3b3c79180fd88f61184a52400d8bd64e543de882f04da1f0444487c30ffa1f143c287e926a20a4c14a85a10076003202ccf3b05aa) (ReplayFast.packedGroup 6 0x9c00c88f507ea055c25996a687eb00ac0108027003202c4b53415791ea24bc0ab886f25b607b4a10893282af1d3ca9640bd8aae013428f80bd1322079c0ab88690a3e14acb508ab282af013428f8557017a26440f38157025615143fa85b1138a0f243b7816b02e22914ad483f5144e0a8c1a1934a8b63013428f80bd0b62271245fc9972dc624840b984370edd02f645f804d0256155c2a284e1017a0f0c1a5852b132e24840b98437038e206cb1b8abe917f154426d850090cb0f141e489b082af04ac2ab8157009a147ca37897313f61fb4501874f14d657a23f6c52b0099155e29c804c895718bc499415782ae013429c852b125e2564ac984e082af04ac1a48681009a13843a881f11cb612ac50483490f4222ac0ab82f90d6512ae0f8875106920f5440d88710a7214ac9c3899685331d34b5940bd83ce07bc47c404d853201345098ad3017a25a41a484e10ea253dc4d281f10692243c2968ac72a9a5a8443687a11156055c17c8864817b013414c8ad3142613841a3875109e22ab434083e509f62b1c0fc84ab2a96594c9bd80bd10da0be417087f727de28d41ac963121c112ae25b8ace853312ac3f6829909e213ec2ab84e1073e4dda40fc39f068e207a333c4b9123118c625c89288aaf0f245618aa111ae1d142a286670c6222a42ab95668c630f9c43b94ad0d965b7214cc7ed079212ac026858f0afa162c2c289431182259445f87452ace22a44a3895909da253c2a2829910ee52b43184947917e559c457887111521d141e483e507ce1504ae6892f0a42255436588770aa6189c31a84952de1230627089c1009a12ac4a1839f1182251a4e0c04d0956250c270874b29ed18c636586308fdb1fb44eb4947ad4a553456147ed8fda12ac4a384e091830e7c33487451c3607c438c88c0928f1d144998e1b0d021a0cb7a47ed895613c427d87ed13ae13843348745073e27044e695e328f91fb64eb8557868e1382255c04d0156251c4d484f113ee151427d8a0313c61fb43a2946f095625cc0f68a410aad12ae27889f70a8a278ca37853713de12acae88a4190d221dc518c62f140d251e0268935128e13824f1c3e70d9a1b2c4f1827d13f51fb61f286810d061fb24a3c04d01560d2c4a38b5b1405251e02680ab09da27dc9fd89398a5a25ca45fc58f0afa162c2c283e50d021a0c4a788671271013602684fb009a22fc4a384e106be087c518892916b64ddc1a08395120e25ec4854a3186be087c3a4948f10ea2074b5a838f061525ee1d695d6928f01342788aad15a622fc518897b128d28c645f8ad3125a13841a08a35159e482450fc38f043e56b24bdc5d9159d251e340963d1259237e1a08782917f22fc4cb8ac714ca2b0c45f88df132e24842708abf2d7e12ec9d448df8bb22afa45fcac3158e148455988d70e8a14dc54388bf157d227e1af83c1843e54aa026c04d0782227c4cb88df0a422aca46fc04d113e2afc026889f1586235c1e08997158e1d1429b88bf150d235e1f286810d06597245fc6cb0a86183cb5f96e310ee223c4e693031241227e010801907ca4a8404087958aba3cca390c92901a2275a35bc5450a862a7a301c3e507ce40921e0c3c112d2079c5698969159e24b448784e106961096b659636878301341e0842512b22b0c5438921086e180c333d6bf157d180e301851d1565180e3a281e72cca5b8c1f285430d9605cc0e3956510f628a4340965a886f03444e64425878213b4294802b0042009c00c8a8f128e2a049fd84e08783013421284e1074207ac1f384ed0c0610dc1e0860700b2029c0d181730c62145433343c1874207ac1e094130c610f061f383c10cce09f452793fb14810f061d0874b03d60f9c1e08cf68ccf2a7c9fd8ab8886f10dc270463187ce59aa301c04d084a13843a584470326009c00c83e70c061ebc45f95d50c0e032402c4603809a109427083e717ca0f0605383c0884b13841d0874b03d6064c4ac8ac306960f5440d87af084a2924b078920884b111c1f3827d0a790136b798425009916c6068891c89330e6c9c144258e9207b42ab8875103a5ba20e1c3e527950136b798749005600840138019009a24bc29b8521128e255436581c3129a12642a98869108650dc49942998c5e25720e1c933079225942a8854107ca0f9c28084ab10ce154c49c886910de1a0c96d88770c4e124c06581d5039a23d40fb80ed014e58e2026d6f30e9207cc02689a10a42155c55c886d0f42070c55483e510ce28c44948c5b2879070e0f987490aae21a409581c30e421a3451881f30a82275c49480d10ede05f452783af05760d5418241c38e92155c36588690a82275c1e4887713722b2a026c1f32de61d2402687a110da155a026d6f307ca013443385510a01013662d81f30e9215041ed83e50aae21b443488ab009a217c6a1815b12ee237c09181bb038604ac09285370a42288c50f8a2709d61b2c9e393710cf621dc21286030d661adc2d884d70cce526a026c1f30e92150416983db0fee0134301823102521a0ca3595972906055c359820901f2165c2da804f00664bfc3ca87c90fd21edc2ab8f8b053221a431894ac8c07195c33186b2846301e4483404d8fee0b4c1f2804d21fe1034884404d83e61d242a083db0066155c4348875009a03dc08f87950fd208c4b7b817d02f60a6446f80710ebd)) (q (ReplayFast.packedGroup 6 0x18bc24a875511aa0f6c1f283e712b24ebcb298e972cf20e3c43785d70f1a4b6c49d886327d20e5420c84130fde49aa118c3e50f2905de069804d09e6009c2c7857d0b16161442493a509fe253a082c4fd009901c631788de804f01c41f28231061a009c0bb858b04e6008400c814901020cdc02683db07ce0414123824f056e0fc47ee901d202e40647f38fcd2046081402b85bd0466194c2f885a50ee10fc62c7817700560b3c16983e507e240bc7ed8fe109a2260a1f8c58f02ee00ac16782d3009a1a941f285a307e219d42b786531fbe40a47ea8057046613461588e4c87e3227445187c90f8e38947e189831f9d0ebe2de80fb1af904161f28021003205240408071009a08c434b802702ee162c13983370b1e00ac08282bd0cce0b3c11d82d30d720f94010801901023ccc02683e72ad61b142d2875b099613242238471042e50a43de90191fce220c048410587ca008400c814901023ccc02682310d2e0cdc0ed81050d89070e43194011165054e3fd87be820b01343ad92d3099101c6038807911f901c60828231004200640a4808100f2009c0bb858b04e62494317830d03861514468890b00e201dc0a7815310ca0cdc1ed83e5075e0994131824704763d0c35c84e1068a1d5410a87bd2dbe1d7c1f886492d02104c20c85d11cce134493743f1809a0f941f38899038e032c423967709250ebe12383e52546475a150c41923cd041603c858f02ee00ac026833704620adc16782d30546053c0a98151061a009c2c5827310ca008400c814901020f6c48581c311a223f403b8071043e097c27085cd124a04141508265075e10341f891b5225246ec10a86530b4a52221d7c04d0d4a0f948df912b21b64702082c54507b60ebc13182930c620414a2f868909ca217440e877706d64ee2082c545009a1a941ed83e50fa21f3c3e4876b11021ef40ba82150f6a04148b5918109a2168c33a46318c5e260c20887d12d861dac44c8175038d0ebe1d78983081a1f2489b91e10f7a536a1d7c04d0d4a0f948f2913921b647a2150c3e5232e10348cc423189c205dc432833f142e08c448389ad0e420a8443184bb14590a860f8804d0f124b6c4379491145213cc511854502561dbc0be8171144e146c4bb417789c20cfc0bb8907135a05ec5148757046212e4a47827da5ba218a0bbc4e1068a05dc4818177009a0f9c19b83e52b46076c13e96410926245213ec04d066e13843f6817709f2013415d82b7044e568c0e981230d2e57d41e1836711fa248431a8631270e23e443483af26820a841c2417791ae1fb42708345066e23040bb417b89f201320bbc9a9121e01341e181f107ce09f41f288670d6e18d44fb812b11da27ec48c817302ee05ec4b988dd28661f94438891c91bb0d9c46e886f123b578461a48dd8c6a23741ed92db0a5a280ca2b84a726ba218c3ee806d00e61daa48cc63507ce09f44fd81f107861dbc3c9886910261f8caf096b5053a280c1c7826126ce284c45f893891db05ac0e987930cce1f8c46fc227053d235e3f684e1068a0cdc1f3827d07ca219c35b81f1078623044d489f713e604ac46f816b03aa1dbc246878911ad237e1f2886713ee04ac1f3827d0d6e013446f81db0cce089c476490f8eaa281a476c3e704fa27ec0f883c3029200842be858b003223b43f288710f1e071c0b9897311ae281c9aa8a030a6214cc4f78625010212d403c933c91af125446b48ed94620a7a46fc3e507ce124c50386270e661d5446f87e510360a74b5a8261071e0e2a46fc3e707ca123424a878f11af01e443148c1843e25ea45fc3c302e639fa3f6c4e1068a0cfc19b87210fda032c1f283e701a2034c4d488bf1379211e47e80d912291fb639080cb066e0f941f387ed11fa240c42388bfac82124a423c04d01b213e454b47ed8e420cdc026869701960f941f388fd12064ddc06c838f122a56fcaf94721935a03444834631925a29cc31846678d2e0cca318c3e7123a09f448546038bb23a5a2d8c68306821aca2abd4a526ae4e1a282d53f214a49fc2299098893f0eecb6443b78e9a02f62ec849e809b138405e87ed158624a44eb804d26aa2b2a026c0bd12521fb4561804d0a0a0e3c47683db0f1a2b2a026c0bd009a0edc2958ac2876f02f43908929076e12f456543b7878602f41db8965009a147c55c83e50eae552c62d88670a722aa486a89a08a0b02f4026853926e90fd60898df4876f138405e8929009a14ac56186310eae594c437889525b607e42788aa90dce2b2c95089b9108e5a0432487210bae03bc07687ef00d6104c30140bd87ea13c43f683b7017a199c282891926d621d440e84e106b24ed43c1838f068e5b244fb4505817a1fb41db83f509e2288c33388df09c10fd695083f5004200641f280811e650ede05e804d154213c44ac83e510ce28a41a181290a3e2acc49081ef076e1e74a1e43b7924210dc2a196e30fea1dbc45f934b02fa0a8c1db8a48817b02f41fac04d0a56055e29a84ca817b013429580bd157e5afc4c6892102ae5b8c28f8ab30d0215141f392a10bb24aa495b850525d9055e026852b09762afa05ec0bd097212dc49240bd809a02f429586e7004e00640ab853901920f941f392a109963ccc7c8967102ce309cadd86ad05e64aa49418d77256d055e29a804c817b01342ab80bd0fda2564497802b0042) (q (ReplayFast.packedGroup 6 0xf5c40988ed12534d04108820f02d60e1411783c911fe276c50289df26b618bc366836f10ee22cc18b91ec924b0844105820d124a1adc76b8ea71dc239d418782d713b524962a18541141e28cc5628abb067214b40c794731dc1247648c8211041a0514487822f0792083c48e8a0f159a24ac519862f0eaa07d419c96371036204c485892510ee0e44363838714a1247648c8211041a0514487820b0d6e24740f593cd1036204c9a092cd1241249611783c904220834107833923da468c8e6831b0526071a490c22f0792084447f89db140a034431781c7053e0c6c18a91ec923b243c48c86b70e9608441068145045e082c96688ff13b628144b796b50c5e1a4c409890b295a277a35bc39f0d6d2466487891591da279a487c21104160c02485c8132682206c1e480d103ea22cc483c321038d240e3a596b5279a23da47ec747045e029c06390a314a522b61bb88ad06f123ee117821104160804106820f054a47248a3919f23ee0ddc7f88265045216bc01a96df0f7923e601a969291eb0ce479d48ed8422082c96646b78d6e1a4c1cf83a112dd1b8e108820d0dc5237e0178f0691bb12c44c348dba9f6259a46bc211041a083c1c383850e62569a46ac22f0416083c9af8ecd11a3181c0538290915b099446148a3841615fc2c6820f0c4a3a84148489b82460cb2432c67b2959217644a92db0416083431692c50c9201ac423c5cd04bd20de1e38211041a083c8fa91d323560dbc3fdc37106360c7497e47ed8cf60cd23e7c1f500551296252891e8f6b12f42548a948ee345348ac82d921811c864ca8393148d1c564868909072623da388d2092822129625289128dff07d4b1b46fd8a2e111235bc9e7141e0e544ef44238d9a108c9ea44778416083c148838f0d6e248c54c8a691332034c0fa80b101da4f843c487150e96210c56684770a32108c55a46b78416083c148838f0cba14642868913125623dc486862d0c1e4f72286c50d1316268c4bf860f03ea3c8a286c0b103d21adc31680d30a1a3aa453b46b79536502452c465d871e1bf41da86ff0cba02c40f486b715362a4c7358a588dff244c495891b278a23da37ec6fd1226246c47b890d121204149fe93b88dfb197405881e90d6e296451e87552c651ade31680d30a1a03b452f943b0f1119764c5898f12fe18b4069842303ea20dc9dc4631872a5ad224dc49b096a244a29dc46d1d4114ce25c8782845f084410589d1045e0e344d7865d12d60ef429d89bb0a660c244d345338c6226d41c88533139212c4aa546318422082c19b86ff0c6119761178211041619741dd83088cbb08bc4da89d1134e0e74295865d13910e36108820f076a4dfa117c9b513b21bf44b581eb074208bc4d386b71036204c3d788030e42270c0c789af077e525c38882e707191c864da81eb0d6e2054446881b0f5e205c3fb86ff074208340b986cb2d224d949fa81a113aa24c4173835d09ee26ac9f789be845f0844105822f06111c469c289b4845f276437e896b0e2227441d689af0e4208bc1af8930845f08bc1aa89aa845f26d40f594591026200ca0b94970d9a05c440a888d10361ebc40b87f707421d5446d8201055a0abc09487710222068c37d88c90112500c46387dd0d161dac11783248ee326d40f5945910361ebc9c247218422082c18347118422082c19b83068dff26d41068345068e0ce449889d506ba26aa37ec9d9136a1a4c4d7839513a223ec296920913911b8e1ad82b68d6f26d41cf8211041a22b4a3c8337067224c49be89aa8d27084410783b32ca11a2625894108cbb482447d46318606269a2f8c2110416433c17290b88b1f3bd4191438d8422082c83d9168831f063c1c6458b8422083c1d8937e8b0b1bfc38886fc84fb09f4a48457d8fee521ca3544e1a96a4f4a268c6930b9512ae3a5951d07a510de1cf8c4887cf3fdc7fc865d20810f961cd8cdc87b707b40f581e9168d0e36108820f0dc60e32082c1eb03d22432078c1ed096602c4ac3404d833a03c2015c7552a49009e013900908264922013c40d2d31008603c94988033041402683db003212ec01084ff11e9008608284b7086d00661f3802700560134010801909fa02021edc3e707ca041402684f907b610de25d892087b70524010801907b50f960a483e7020a008400c84b707b7009c040802a804f009c02683e500d63ccc36183db081a487a1f3c04d09f201341f384fd12b2599424a8027124210dc03c81ef289a51721f3c49507ce13821f8c413243505ee12b8f32820b0fc40828027145a2494a1e87a110da05ec55f949109c10fc6270804d12ba249427f8abf09720f9a015c027009a0f9479986c31ffa00ac7ff43e7804e4e321edc02707ca486c20b9228820b2494082895d07ca219c552812b09c2009c0bd8abf0eae4f0a118cfff0816400a0bbc40d083248aa015c4092001009e02684fd0042006404084e1004e25743aa82310b9a24cc47a84bb1d2e52740158959113205dc4a6423187ca08c4799402b804e24cc4ae84ab09c21d5419b804d0b1e00ac1f283e70c92223c44d9341103a23d4b6788b326b65ad41138261071e08c47a7848b091a093c39981d503b659141c586672b8a24d2118c49509c2009c4ae8755126623d431783db099225340bb88990c92173411843db809a11c427c84e1004e23d40fa895d1266) (ReplayFast.packedGroup 6 0xae40b88373088e188c46c887723f21a1c2d0931a825b4ed440d82110416451c11782290d0a150405c83c90402071c094812d062a47b439186070c460a2483a825904ae00ec8fb8ff10b3616bc3bc87bd056223943af47238422082c8a391f90b42083c14880a70eae095c7508ff1088e1de452e86f7897a4f8229dc21104161a142a0820f01724dfc4bf8325121a29a43a984bd1db220dc52986230a760a4235bc22f05260a542a083c906de0de43fd468583f207b44bf43798eae1d4c53441bf932a06fc1178a63123e2af406884bb295506fe05c820b041e029c1488623150a02c448f41a3837e247c0df8a63132a068c5428211041e02e49bf8a4702f208bc10680b11d4241a414a8abd1eca12d445141a3842208340f5820f01724dfc52381710416188c14880a7123e068c40d96b507a21d4419b82b71581068e3d781a2837f084410780b926fe06fc15c837912f205f4291898e86f3084410780b926fe05c40b9852314850ae6108820f01724dfc15c8a3b02e2261a15cc211041e02e49bf8325057212cca084325946e05c44bf42b189661d5c9f080b105610ae615c817111ed0ae6108820f01724dfc48441bf845e06fc06893771219067e106820b224e08448cf80b90dce080410784470c460a448d780a70bd616840cf88d30c2e03e401f88890ec906fe05c81bf0c464ddc4bf8a6914a61d4c76c890c856307e411789990562261a0dfc20b041e0a4405381bf057225fc4cc920911ed0ae62a08211041a051411783c903da068c3b793370246205419693b506b2296c095893e837f1e9c4098dc3037d0ac631784b11f4906fe9da897e836b0b94a5c417982f206d45318995045e247c55e935b26863d920dac179045e082c10781b5121a25fc53480d103d21d4c9ad84bd0fca4d043c7888f01da2344a5841b5845e082c10781f9036a23dc4cc80d10c5e4d6c25e87e526821e3c44780ed11a25a020dac0b9045e0e4c0b893b510264d0440183790e361b4414e80d11246246c3448523122105e6108820f01724dfc1178a471212292c07fd35b0fca21c49aa40bd9d6a501a05cc22f036a0cdc05c8a77159a24ac317875503ea06fa05cc1b5017a02e40f581f503e223dc479869306b20d7c1b18909120a23fc5dd8926817302f43a581b5066e084410783d901721b1c38d86cb0d9a0e1c5218a4b1212228c25a84bd1476145c52340b9817a1d2c0da833707b2204c12c822f079202e41ac835f06c61adc07f82b9056223fc0bc8926857308bc106820f0c5e2b24502866923aa0a548d842b190261d2c11783c911da2b2450281798d0619a4788887681ff205444688130e9608bc07f8a2b145e276c31788a30cd21bdc3209266817302f43a581b5066e0f64409822f017203fc0bc862f066e06fe47683d882f306fc51540ff845e08441068923120a18bc0a288d70dc6245c48495db124d02e605e874b036a0cdc1ec80ff102e22ac40d81790562248c47982b906c202e449342b991a6204c401881b0f5e02f40da825904ae1adc47f88fb12121a4ca2d88f685630f64409822f07920ac4451802f121621da158c22f01a20f6440d83c912b604a40e3802f004105e611783c90e4618bc491895b01a204a40e340ff9026200c40b87f7017a06d412c8257066e08bc108820b041e06ec0b5838501fe1c743178a4b124623ac1ca817502f206fc515832511f60a5489a88f91fc906fe108820d028a1b8c1aa8aa3159252bc50240ff8422083c0b58385037e06f440a888d10264d0405e874b036a096412b822f07920a7c14e88770b7623d446a868d0d021a1415c80ff0f960dbc7f8945f056223f23e5ca150dc6293207fc21104163f2c8a3945f0f9603fa15cc3950d6e0d5450a40ff86de03fc15c48fd8e9600d410a92cf073e168433686f691ab204c9a081bd045e0a74108820f02d60e1448b8a3f1546235445148f590264d040de822f053a023c14f8211041e05ac1c28803041608340a288f511a62424482839502ea0dbc47d914711f23fc247ac211041a05144099341037a08bc14f83c90e9606fc43b820f02d60e144768a2b1496256c18e839500f23fc2476c4bb114523561ca836f1fe247dc072864120ea0a248fc48a39032225440d878f045e082c107968111a24fa205ec1b50422082c2bf858d041e243453488ed017a05ac1c28a3702e205f44bf8a5f11fa0a442928624817b06d44768a690e8e08bc317890d01a2226c1e48211041a02f450c81450dc60d6452d8a6f127e1514340812b25f902f60da8a690e8e243445189e706be0d8449f80bd14dd228e0da88ed14d2243444d825904ae23d44bf88a3074623542948a6291eb1d1c44d88e3045e0844105820f0d2623f451b829107320a9430388fb1fe241d440480e5112a52c2476c90d020a07bc4bf893f0d260d641af8363146e28644f38bbb14dd06d648781b51229226e36386cb0d9a55c2432c52114bd06d647a81b5121e08bc108820d041e1d2c35b88ed11fe27d450281f52d6a1514317881b10264d0444d816b12520e14197886513bd226e11788ff01a20f24108820d1242226c0e348c3900618bc3668377295a099437b860d118523d648788ed141d06d64878211041a083c0a28919124a24740b58385036a283c5198a51072223d20dac211121e08340a28919124a24740da874b0d6e)))) (q (q (ReplayFast.packedGroup 6 0xc7ca4b450d8a8e08bc068862f0792143450c86b7025229bc3c9836110b914362a3822f01a20f24108820d028a0d5452d885d02561e4a157c0b903260efc211838f045e1434068862f0416080410693a90eaa5ae4a5596b50b9a165405480ad1036204c3c793411006218c9ad829f00d6013c2f585b504be0d841aa835f0b7219744738a3d1442525c15682af260d197605c838f2d6116e60f4822f01a208045288a9b11e24c6c5688a3312ce05c42a386cf0d6d067e0c984230172063c0cf838d0cba2b142948a90833f02e40cf85b9075a23fa2dcc19f0dce064c05c83ad0f6a27c20cfc4230e8e063c1b38193045e18bc05c838f0792041432e86fb1226246c486854701b205cc365941307ae2114306881b102620c4424934110ee4dc49fb94330b72067a37dc3670052007c01280170df6298c294894a833f195c0cf46fb845e03443a3862f01720e3c10096b929565ad430480a9015a206c40987af0f1e21249a0810f10c64d6c14f804f17621f743b583df1d7e239a31ac18f071a2aea2c6c22f0792084410681450dc6296c537868126624daa211c4230aff2af405c838f282229a2211c423153214ac5668999045e18d42a386fb0afe2ad40c78a4b0d9a05c45348923133207a411786350a8e02e41c783c9042208343a589031036204c75e8877024619ec4858335145515fe491899903d208bc06880b9071e0f242bf858d02e61b2c534874b120622fc409812310ee19ec485893314551bee5028acd124626640f4822f0c6a151c47580b9071e0f241df8a69031e1d2c4818ab527c6206c40988150d9602a405687af106221249a0888d10ee1be437d810f11924bd49fb939b0b76193cb3647b5845e18d42a3896f03d2283c05c838f07920efc4f38367031e1d2c9e689f91036204c40a86cb282620c4424934110ee223437c859d25ea4fdca1985b90c9e067a211c0b9077a14a41d9892315322a245258acd14d218c440d88310a36108c55a44a58f6a12924c6c06525bd25de058933a8f9f0d1c3e7497383f607240d9496b90ea2074b604969a2d20b9c8a3496581ba00b24a1c4b12a910ec61d88943199925760b981ed015d256625e81f726911b5e36b870e92ab080cb41494f83de01e44a6d39d2bc9251e2e296ba8033006462c49438032593a49dc0191bd524e600c8d8a8db7006436d41898032062204bc019012d060600c81808d230064348493580324fe2499c0192a691dce00c8772846b006411a493180325212497c0191da924b600c9344925300649a6492580324aaa490c01925b104d600c8134827f006409f402d803200b22c8c0190b2124762ec949e8b1f205c40987f71006163a48cc4652a1d245605c838d077a25e214bc211041a0a5c50c490fa0723f5a47ec211041a0d5c9be48fb83e2567a0ecc1d703b1155e3a585568d0b07b434248f583ea0f62318c74b0c6123b61d0969091bb1d2ca5248d98c5e5b0a46bc04529ad08e61c7950880cf019c11c48d58e9a3df2468c1f916d5232e2cd950686e71d441b948a38eae594a439c1091df520de2d388728fbf166c2e942b583f2363209ec13d05691e9e3ab95ca8ef300bc7284767805e3c923b2c02f1d111c8e0178e188e4300bc7b94715805e3daa37bc02f1eed1ade1e395648d171d2c46546858e922c9a29dc2090ecd0de601d94d486e70d2c72d42b98e96386a158c1e72ae906fe25995b68347512c813419f840e1f7a0bfc391187d04b60bf9638817302e429c812c82f3558c2be886c825b02e4295819f14d2298c0968211041e02e49bf81bf033e04b4108820f01724dfc531868514d208bc10581a302f20a420d1c22f0c5e181cb3c419f825a084410780b926fe082c39086850eae067c14886070c460ac40d18998856308bc1c98a4b2d2e28ea0cfc211041e02e49bf812d0e4208bc05382b10726067a158c12d0422083c05c937f045e26643908179814e05e214bd37d127d06fe25e8714834708bc31786070c4623749d0419f949605e67668714825b068c0df812d14321d5c05c822f0416083c5158689143a188c14880a7120a12f49f1412d837e1a140bc8211041e02e49bf812d12f20a5c51b8211041e02e49bf822f033e0a4c52587570422083c05c937f04161a2451d86230522029c37b8908833f084410780b926fe08bc52593b50d1208a440d8a3b037a034406b80d50f5e067a14bc211041e02e49bf822f0c5e292a096c1bf0d0a15040bc822f07920844106812d233e0dbc15282b10c5e0a5c53493b51036071c0948311234628141af895a85630844106812d233e0a940bc837106de08bc13281bf0d0a15041e482b105720a7c1bc87e50fc6071c18f8724857306fc34280b9045e034415c86070c46294c9c5892285730834105912701721b9c8d785a10572185c44587c71c9a46a215cc20b041e0dcc14842b184220834096919f055a0abc0bc837106de08bc1318265037e15041e4820b041e1d5c9da82291036204c06880d70f5e21dc34582b1052246bc15c8373888e3a8215cc20d0416449c2d081bf0d0a05e405c86e704024c6c46c819f11c90ac6106820b224e02e41008623051241a401d82b111ca361a158c689124508a69da9343053d04b60bc822f04c609940df86850a8202e437383c90422082c1008295052608ac35b91470a761d5c9da8813025a) (ReplayFast.packedGroup 6 0x83c51d822b097a14c4523420f8e8e183c98141bb85520a5c03b80d908e2063c349820f03760a9c52f817312fd0a9e153898f05564fcc541852915610a9e3a3822f0c5e02e41c7817309764d64115c22f28ce18bc06880b9071e4f8cb5c949900624bda107c0b9071e08bc50c8a2512ea5484a3382ab103620ec41892f4837708bc349818f020a0a5c03b80d101720e3c0dd8a5f12fe150c0f493db041d06ee117862f01720e3ca9081bb0e3e242a0ddc0b9071e548440b87f7045e18bc815822b1026206ca33874701a208040dd81c50a8600bc191898f11d24f8cb5c93a92932183415341bb83ea1d1c117862f01a20f240e38877025204cc3658a9d09ee254a082c2a9052e041403b80b9071e08bc1e48ac9145e18bc0dd8321149a063c55b854314de0e343aa952115a2204c485955c864306ec1548105145e2b2414b8077054a08bc31780b9071e29bc3aa95212056204c2c78803038a0c84a2994ad156e2b441de899d0556148c54642ab8eaa02e41c7822f096a02c49f141bb845e0414564862f055228bc477829700ee034405c838f037629bc3aa952128ce40ac40b881904561fdc44a82ab149a0a940b88323133a1a1c1de8ad1097652749f196b92932399c3078075065b1dfca6742ab831e1a4c55b817313390aa614b8105045e01dc06880d908e202e41c783c9042208340a286e305522b245538a6f0a8a07d4a90881b0556071c0b8817d133a148455b42ab841a08440a286e3154e048c095832d06b22582154c30d01720e3c11786e30f962b24537818f0d260e34a909467156e2674568881b02e65194365883128450a5e0828211041a0cdc14b82b726fa25841a28a6e852f0a5c19d834514310a5e14b893f067224da14bc10509fa28bc19c8a6e841f13f449f4105820a0cdc1a3833d06920a5a082c0770172083c12b8259050a041419742a7809e00c404485eb0556383415382a9260d0aae3e892e50ed60aac3dc432f81720e3c108820d065e29a43a896b52cc2205c55188ab028a16c4515432f845e18bc3a685d92162411435a80e52a89041610782590d4a084410586691ec20cbc2ec8a69159a13ec082849c865f1a9416980b9042208341b28145065e0ef42ec8a6912b62a8c1b98998865f19a453b88db1555083e107866b0cd2067c05c821104160a1c14282b9228a0b9c2f842b985ca47c483991fb0f2e4c52107c19f00ee036423880b90422082c10691f322c2469c1438285248242042f593150f7a1f0441787c911062224a668df9054a48d44c1922f08f648f40728ecf200e096c91f419f8422082c10791c722660b948e84077842208340cf8077124e129c482832f26fa19ec479834905721432253c4a71236248c03b89270e9a08bc31780b9071e0cf43418b67121202e41c7838d121a24ac33486cb0955129e03b8927033e0844105820d031e24242dc937d120a0cf415284a68b73067c03b8927031e2424108820d11e616e41a489050a1a0cbc33d82b981720ef448682b9125501de0cf86e3120a01dc0c7890909fa16e61528211041623cc19d84a7a3e6451417d85f080ef13f4479819f1236129c371890511a602e41c7801f002e0204349890928a65234094833b045e08441058201041a083c15291f31fde471c8ce9145064601dc132822b0b4a4b3c3439488894f067c25384fd0a1b23dc47981130be243a2253c6e3120a0ce4486419f924602e41c78337121a548440d88150f5e22340cf89270dc60d8c48288f3094e24240c783b3123623dc254c17328b5129e47981291026200c05c838f054a514c2c7891b02e2148447b419f921a1d54117862f01720e3c0cf8359120a1a0c253892b076a24245b3851f1235129e05c8bbb0cd224240c783b3123623b447b419f8d4a243416980b9042208344798365028a245c34083730572067c47b44a583ee07a44ca449d81720e3c56494bf0a5608bc48f8ac1157a298c2ec862f0f9d108e3a98648820b041455e84b91245041625d84b7123d0366211810501b22a64253849d157a14a4544449b8cf657b450e44239246041606c84a5093604142948910820b12a42948a7c81b302e41c7842301b204142dc87110a1916e60fb875310864f62286c423020a296406c8ebf045e03444ac84131d610416082890c88ef03444ac431f83ee1d4c9d641058846036405c838f0e21036621180b9071e041406c8a952d62298a06cc1050846036405c838f0a5a262cb58897e855f08bc31780b9071e283c4f389ed0c1e5ae2082c0d9084602e447b891f020a067e1de892a820b24343a3822f0c5e02e41dc88ff020a206444a96810c1e14c4488410581720e3c108820d07a651e419b833911e64df448240d9845e108c317819f055e244c48f89090a5624ac3a38171045e03642a380b9071e08441068105121a0f5c40d88131d7a4d04a568123053e19ec190833512090abe11780d1084618bc05c838f0422007c1058587055e1b9c1dd831f27521d54b5c94ab2d6a1654058881b10261e3c9a0886326b60a7c02785eb1b1216d4442888b105e1f243e38bb104664c54b588413080627c4152914a863f02e41428287055e064c014801f004a005c531852f08ee252a157c423033e064c05c83bf055e28dc53b8a59064a151c3a386cd03d208bc068862f0792143449f835f10ba0a5c40487930e4a)) (q (ReplayFast.packedGroup 6 0x1332082c5a32722566207ace811a9e2f341a48cce81b3013c028840680ef194c796402fa9a62e0c1ca8b84804b0d1c334860f0d15007e17981511e35005e16882cd05fa53ca007c0770172003c00b892b077623fa00bc00f0172007c1dc83ad0776005c52889a3159a05c40fa822f01a202e41c783c904220834317875527760aac40d881315224d0440188b326b6009455d854326561b440e387fb10ee048c3f68a32804b02e41c7851724122b1200fc077001e08bc06880b9071e283c1de83b513ce25bc4ef81f5140a18bc3aa93bb0556206c409881d13da4d04459801f0a4627e200fc6d10049005e05c83bb14ed003e03b80b9071e08bc108820b001e234c47f89230e8e24341dc83ad11ee240c48481eb102e206c40988150d9a05c43fb87af10062234780837704c60994aea860f0c1a4d84b1981a100720c1ca80836106be0d543bf892711e624144279482801f005c223807701b211c405c838f003e0ee41d6800f14d2266452581f5005e147455a402f8e960f5c40a888d103620c436696ef25ea5054464931725d2063a007c0b901b201dc00b801f075a0ee42238471071e08bc0078979146e4eec9f9881b1026291c41893410a2e4d6c521883b25e9003e3a3822f0c5e02e406c8077020a005c00f83ad0772111c0688471071e0f24108820d0d9a00bc00781f52772206c409881d268222cc07a898f0a8605f40e38877054e048c33d833512e903d611780d103ea18bc05c838f2772204c9a088b301ea23a4401949702e24d6c1328263102a223440d87af0d9a1d1c108820b17ca38cc9b088c9015a213c18387bd06be0d841aa821512a62adc51287650d6d03d60b880b9071e4ee440a888d1026200c40d88310d9a1d1c117862f0792150c45f92f510ee232402a83e11159003e3a3822f01a202e41c783c90422082c100820d11c625fc1928a5f03d2150c09987af1062071c7a9849925ea4dc407a80a9015a063c41e87f30f8e003c10a8055025e39e4891418f812237e4af741338d9a1d1c117862f07921f94405887b1166525c33d831d14320d54af8402f8a3a005a014c4bd063d007e223822f01a211c405c838f140a279c317874703ea4ee440d8813103a20c49a0935b1166007c1d989df0d9a009429289f8804b08bc1e48211041a150c0be8877038e0a9c33d8123066a276a00fc6e701720efc4b78367031e20ec97a89f8802f041403b822f01a202e41c782110052007c1058025041a005c09989ed11ca2a241dc83ad0c5e1d1c4c3894b147607a49dd86cd02e23c04131881b102620743c79341100622cca4b819f0a8a00bc3b28a7f10c623e40a282ad1439067e366822f0792084410694ad038e0a9c24d4133817204cc25a8a0507720eb44cc8a69149602c43a5963282671b9c099819f038904ce05c838f045e0a5c5024105892a0414099807701720e3c117822b140a2a2414bc3b9133229a4058874b27c508ae117862f0dce01dc05c838f0052007c1058025041a005c0cf81c5130e27b44a581e927524ee42e685d910362a343c7836110c601ac12f41c5845e18bc05c838f28ca183cb5c897e833f02e41dc82ae8267125405c838f045e2444491862f0e8e183c9ac8647123622440c7888d1d862422082c49501b202e41c784bf020a247ca08890c820b04140fa822b094904162bf822f01a201dc3a3810510e21e3c077855b00d608bc31780b9071e082c10689ff077201e44ca8a6312ae4ea41af8846820b02e41c7881b2772298c05c838f10364ee411780d10c5e1f9414f935b10161d1c03b89e70a8208bc06883c901720ee41d6897f113628dc192858d292e1fec50c407780ee04cc0e2899903d20aa45158105052e036423880b9071e08441058a69050e0a141e8881b102620c44018321033e0c8c152949723e645142d282b88647292c0c7838d156a2b34b7792f5016220ea190c2110416095c1b1895b00f2069a0e2c2a9026628ac14b807701720e3c53483b303ea0f4452588131006514c2908ab483770bec867413382661d4c3aa874714c614ac53b4133826602e4117862f05520a5c03b838f0052007c0128017037628640e2894b096a0c841de8a7726b22192190c367045e034405c838f064a25fc0f480b127310716152836701720c841de832512fe148c0f48a5f0da20712190c2a506ce0b4c05c83bf14ee1b3411581c502fa149452f41c5845e034405c838f07920ddc403880b101220343fb87e311660a9c0e2871f06450a9e483887e845707dc2988a62837704cc1b380b9045e18bc154829700ee0344169838f079207d4a9094672056206c40988151032200c4468895037608ac1df82a711c228cc366820f143a1494512854302fa071ca568055115a19b446142a7817204cc1b382d300ee0a5c154838f2a42204c40181bb04560efc40c88950a6e02e41c7945306ce0b4c1df8521045e2aec1078a82845702e41c783bd12ea514c28f898e83770a5c05c838f2a42204c401807706ce0aa4169819305560efc0dd8535143906ee05c838f28a614d428f8a82826702e403b8133076a245451b82ab0a6a28ea099c22f020a0aa414b807701a202e41c783c9037629dc5198a5103ea548434986351036268c2a18173038e04a4099896709ee2aaa0ddc22f052e01dc16980b9071e1d1c0dd8a37077e54840c98819112a) (q (ReplayFast.packedGroup 6 0x1a0c19e9480917f3d846d384151efd226e58c8ad9067e2c52448d05d0816418a388c7111ad51fb668587ed1ac5222e03c8bd090f307cc56f4865a57e1ab495d485da23a440c20c8fbe908f1c2c0e844a5894a211a427d621222521268269055089e413a423c3431a0d21162b081fe9087210c8808fbd081a442a421c8430832102c7dc48439f6e104c87c483b8d3e1a6c2c845ff8bfe0742404d3932ac1201e8aa915d0816455a3f9d09b2122102c85447099b4e069c20c8f60828f008c0a347038e061c240e846bd8d7a1b040e84635a10e18d484147ed86862f423eec09b01bd1f2e0fd81b28f7331e419f8b9e8f6b10549084797801a372420c8f0a8eff381cb4e925d0816493a3a0d1e323d51ce6821954f2042102c81642a1a3ae1ce41508fe88e73102c2068fec8cdb1a443624027804e19b4921472dab7641f230cc619211d1c9e598833f16911c7e37d873121a51c46688834317ad1bee3ac870e8dc713bc9e446df8e621c9c36246cfab361b3c7e6841b22e51b3e20a84171fad1aee0d681a9031d1a4e2a690c08d170bbca614687828e063a337c0fb2da519b692884192015197690c82fb21b918d620c8f9c8a1b1434930460d8d22077a2f9d16708323f2a2f8c4b919ad16f60af8163031d16e617991688b6306040c7458f87960b0412a802c8b1b0cf4685457f868202aa2b3c0390f321e149b4454f820e051a2a6c2ef05e646322a5ce65042906e6a5e95b30371152616982cc8a470dec1bf82908a1b0bec878450784060814103912d04ea466a16bc50705de0b5c86b4507a1c60b8c8f744f7860a09fc18344df8316061c01644cd8142110a253c5a9274d129619f834b1a2d127625b88a2893712e49c64475839a4ffa239c96b2ac510fe06d84c8887342ac4b490ba851710e436f828b092510f69b985f908dd109e2d39598880f0b9ca9b4403813e063a1d7c35512610e362d0821680a301444c6433580a2251a197c0512dad0c9602885f286470144a3b432180a2532a15cc0510d750abe0288e5e855b014479742a980a2254214bc05119d1095602895fa84930144b09422b80a23b4a106c05127110806028943483c7014498941df80a224a20e8c0510e81063e02881e2831b01444c684028007002400180b681ef00ec01c90b8817b03dc0ca811e80a30834028408d8c824c32028c18d017a02346658ead0a9e153402894250816384421f8f4108a2166443c804100d608040998f571e92208441588270ca603ec425879b11023774097958d25fe0ab433a418d8a9a014405e82010a9219bc72980411ef23db4329818f0a021a94b6a818c831f19bc7298f6d00a23de40a488a7031b095474541058ca60eba05ec66f017903660ce80b2817b083479340778b7a1eda028c0771b9e02f46f98051066e08040ef872d0a9215340e887390a9e05a428086a50d8a37840c686531ba6041477b822a80ef02f402883370402077c39685490a9a074439c803502d2140435286c5031a0aa42d294b700ee194c2068f48817b0abc6df80bd1cf9014615780511cfa0abc0288dbf017b1064046818d081a3a0a028c2b9031e014405e85490a9a10642068501011a05240c682a91e92229c72540bd8d86379a028ce47031e00d41018249055e08042a5854f052e24647058f1f07c2022c79f8f2d0b4a03ec028808d01b202f2028c54f0a96246478f83e10402063478c8051285d0a5e14b8e0b1e7208049ca87c50f0a1e642d080351e5a0f8c07d83211e3e50bc764806d02390c8623984611d8e4c7c7934297840215242a58e0b1e723cfc9a38f2d272a01dc07d87c325d62204283418f9b9e09246da8201031e53f445a8dd7087a37b2124c24906423ab46ed4249855e0c84192832f011a03641248201052e21e419182030b36501c20c87bd0f8a1f1c42583e11e7e3cb403b80fb09b21ecc213876a865f0cbc3378f26865f06342068566864b11d43378f5886430c94046849519960c82192c25905710c8620d8dce863f05cc9c042b983be07446e38169063d0abe12582b9055e371c18fc72d0a92153439c85010d8a3bac0c6840d1dd90ae610f824b0e5a1ce415c824f0d890ae6157824b0402077c39c80ab17460ccc120808d0d5a37cc20c8f3e855f092c9b742ad83ce4c82153c6531ccd0806157827f054e0c7c10082ad0d860234207866f1d150ab6100831f054e15242a6850102ce39f42068dbe8403080415382fb0559080618f83ed054e0ae410082a885730ae4046840b063f0c94190818d09be023418f841905710c96741818d09be02346df8323883239f2190ce4b05f63d5a18fcdf305f636e215ccf3f05f6391a157c2b9055e3a7478982f51cc50ae615c82af1cee0bec72042b9855e0bdc17c8e30855f092c153c2a71dfe0ae477182f705f20aba15cc2a71dfe09fc73882fb1c790abe738824f10f10ab612c887885572b6c19c8ade855337cc79f840d1ead0a9e153824f054e21e417582f31c690a9e1538e9d05e638c2153c2ef05e2398a152c2f128510a5e14b8041006e36e214bce470066373a132c5a705de3a7a131c33b1a1508be223876c845708ac793840d1bb508ae20484111b9d08060b38200841b15242a78b5c840315242a686c30a010716a59888a83431f1c305419f8cee15c498e418fa80a3932099c59900824c3a097d3010082) (ReplayFast.packedGroup 6 0x2496492870e831b01440c7818d01b600b22c6c58d06720d1c68f4a5d877225ca034c13500d1296e41d93d294b3556c30a4957924212e45224403818602fc09a936c8137026c201438d8c2a4c8c1c644098812255c7e644098812105c7e74a53a1e24594923812124b529463568597003d0fc61a18d008557139c35142318556226a0bbc3f102ee08c2527d4291f9117c62f88b18932f50444cb4a4d88fa063a1fdc07903ee4ce4ab0414382860fea525d24724a6113c92f4a499b9237bc3798de8948f10248174a318bd628c21fdc0dd07f52916b1d966715e526364c68f9a94872e046108b85068630f21f8d22307e23ff2520c5eb1ca928fe04e8442927f076c49f4a3d813a063a51dca3b146f28f451b8bd0947b0d241a28d62947702ac66b834b175928de1a38bf0946b07a45724a33a71a2f6a518c5a12a360872517d00705f63eca516c2712cb128ae6038c81072632424d0c28505020c2a485d4d9259d1f364d092252d3e487a017c02f12162f5c1c98bca86a730cc3e6415386a6054c10e4a27adb2289a114c62f045118de9f58636945320ec1994a27a8560ffc5b885c706651a8e0e883350d4519e60ce811a8ce70644028456b8cf215ac3394a2585ee485232ec65d22a5288e08382ce9443338467189591635287625a84b116452866497848a942f58dc1ec8a15ab163672509d6691aa1283e663839519f128261c8839f1a6d281e22b924a8f9b1f34696839b1ad5281690391fd0816482a501cd371aa20e4c624457b8af6101200bce21002e538a4ffcd2907323592286c2f72cbd10e62869164886f10dc6678c150742339a11cc239087110de21b8d51074630da21bc39d086d24de22b893693630b748b34611aa8618423e6cc33187915ee3e68334835f074c4d841ab835e06ac0c740178af6005a4cac2f51c9923ae39b88ea820f041c4ca484f8e761cbc36248499092213c229845b21f527ee32a8e66923f0424083891f059527e62fd84428f6356943d84611a2de184483045ffacee12422fdc5fb0bfd0566089815893ef4ab422890ac93eb102488549d9a506276495447038696577a0efc1df0e0602e22fec48d091607340ed85fc8f63044c3d849f395c22f7425e8bda93e3338c58d84bd19c127be2bb950293db380c22d8ef893cf187c33649cd808627324f1c71b2829277e3ac866c93b711eca75953a91cb0f3447249d988a242a24ebce4d139a08521bfc37f13ab544416849d187761c7a21ec5810af2162421e4927807a249a4e6c03b007e41323d2c0a30f4a53e24e4c19d0acd27162cd8fc6938724bc24849c1a426485c20592108e671cc439985ca937f31146a68d792b5e36024d7c751135d26f641d89349377360c6a783a1188d26e62c48f2885bb26e417a82dd21b126e68fb82e321e526d68a490bd05be458a4d8c1cb036502362ca808c81b30bd406c49af86962f624d4c1f11351025e05c809692df12ecb5b40bd807202f248ec5a11b111b763a6891c87df12841f743f3807a0fca1c3c6dd070d233e330896e8c6f07b4467428b8c6e0a2a4d6c00f005926ae1f0942e935318bc7af49a7840e5b7a37ac74d0de9013601f804c8ee708443b9468599ce331467086851829269617a82f721d1186622386189343268422a93be934348cc224923a918f195446346fd8dfa11ba1abc35727a509f625c827c933b1534a53444588de14742224873860e21cc1854921933a26841cf83a118310cc619895d91241268eb0b8c3c9343335c1d18c38933b31546b2839d19f123a64748d64926b576449a4999868e0cf4683499386960d045e147ed93261fb23dac7b5242d098e1318997932e2eb419c8bbc932f0cfc1a28cba932b04240c74991a42248542049212870f0b0c1c3498f9a9e19a46a8498d9ffa116c802498b9316263466b83971a51263676e839d198d262e61c8edd185d0f961f28cc282ff05fc69741f383e62f324c3c7492c9a156a4bfc2a3292d232646481d092f30e6c3424975873e3422081d14d230e460c89e810322c9210e35c884305ea009a4b7c37d059525ae379903c92d3112c80c485b90b60f624b3c1eb07b1258692f908508b6491a4adc45508b2420a4abc41122d5254ea6c821c91cf0cd447349518b0210124a5c3e128c1251e2098fd2927f074c05289208313062426649239cb2248c82d493788924282498c30928f60b42495c12911f51a1e0f1868691c30aec470492980864162493c04120911a7634e85ca9247396482f491f8796063a48dc035264d245e91c89170836105c91149179ffa10548014915a53a4a1420592ba9227106c7e74911881e10447eb401f8066007a486cce116b6333a485c02f171d1a4ea7784a517722f32252c4a529d11536349854d05e2446a484c4330c09241e2d185a72c6a4652482cf6f1b4e10340d34903987a304c19e8c2091ff054409048eb8e6223aa47cd225200a103491648f7a43e1ab494348f38b7a004a478c6ad23b923be8719237247a487c980939729bd23ae302883a8347068cad895b522f9051e00d814691d3335c3348d6291cf014420248478e0a211a472c83b03a1238e8b0914505ce42e246dc8db1f42106484e48e186ae4f9a448c89120b5236e846909508263e7a131ccd704c62f42469c5f50dba1642464cf350d3a1642078c1bd01e116362c68d629187)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4592512d523144a456254dc1f72b9d234e469838a95330bbc17482f121ed23de47b9282951304e4499c83b12652a1e0588c00950b2ccc0588a429503091ca154a1d94ca0d2c5c849f598260d2c5bf49bf99b20d2c5d749a9820e0b224d1cc3109761cf639e8af1167e0e4c57f4979975232dc6678c631352338a096c12d015524c65fb8b8b07422f4a1b9caff169a2bac1b98b7a8e7f519463041e183c21cfc247490d83aa062424641a79ec23dfc20d81a6906f119424648318aba27c23d4d3012ce21c6e20a89f48b2f2a1c41b91770b2e45ca24bc4ad092e12bc5af46eb92ca1242372d0eb05f64932359c6b3164a12e467a46b3897612dc59145fda48e1db48b245078a0e306a2c9c5c51b8114266118c37170e31144d48c028a0f2fec6098b7f1352303a263caab036b06d420a84172089130687e911708323eea21ccb2316522bbc4bc8b1687cb53e42fe406980d200b21c1c71b2cf1040608090f124c20b9c8fa43298c5e31a2192d05108a2443a170c74f0d650b7e54d924c84cf00dc0208faa831728e466c417f817e030c01641018202435c17c920c82030b7c170911a803707540e681b2802f0404294817f06aa062c4dc89ef05a60404276827b04ae096414182870512157479986cf1fd63e5c1848405042a006c00e87bd002e0b444178367153108e62ae968882ff05fc296810082ff040412b818b04b20a1c14182890a5205fa0eccc1303b2305a0bfc4fb09da13e42ae96890d9e291421b8a9d095e02acadc80b102fe304c0ecd4fb16fd05fe60b80b1163d05e61938329070607640c7412dac0e268a080c18b04ae09ec141828705120404352825906c20d6c4f896890d9e3fac3d484ef150e4b3c3e287c30f0a20a4440817f088e109c0bc81b505ee17c42b583a1299e04b20dad02308364a420bfcf3313de26e49388405155600740da82cd1fea47f420c920a8207040c6158a7b02fd040e53d83e5185504060c58257050e02e413d8283051227c4080844704b2040c169853706be3cccb4486cf1fd61ea4a1482150f8a1e140bc8b5d0a020fe400c83872c4a12dc6184179ab72533c0ce90fc825b2a9420d8f9e82070a1c08082590a6e111c4f8818b04ae0a0c14483372d121b3c4908a450f522a1c96784b90f8a2aac41482f7261e02ac9c692830bb23362080c239064a090c08182d3031609644dc89f104ae09ec14182870512181c19b8f9706120a8c93896890d9e3facadc850715562a4c4df8a87043a02240bc87bd0f86064c290812d101e02cc0f28101074a0d9c16880f3098e25540378fba820320bc044938d1262285c5508a850dd60e5440d82672cfa20c443193c70a1201bc080432586aa040a11cc35f0207062c4dc825913e2095c13d8283050e0a2430383370eba040c1b283cd0472148428086a1064a18942c992711f2e064c21c96890d9e4b3c3e1880f09820d9ca5d83a503ca2a0a260c6e5141e0744a828627098108e629e94f324e25a2421c8a888207062c4dc825913e2095c13d8283050e0a24303833702920d6454f81930a421f2c0fd937903aa075c0c18e21144608e450e890d0206294c7f595b915022a1c507808903ee02ca54fc149066e14f4a7982cb047228745448a5290f718bc43d41798a7a53cc1a98c31005e589494c8179271a18bc63949bf937e04b40f28aa3271a285c5198d131af615f440b4a81847259445418cd918c22c646618cd5288a335a4dfd60d154626fc540938d0c5e326a540d60d15462a7c4df4931950232ac3178d9e825b04b44984a7dac3a1d243a98da292cb036c4b2468594fa1a12558d4c50ad52ab66678c37072e349a48cc4851231062e295862324e2062c1698259154e1b9c12b828305123e5c3678aab1ae24adc81b84192501062e12c8aa70c46095c13d8283050e0a2419b853924e23e5c30384392d121b3cadc8a89150e4b3c9a7818a95574af494384192079062e7f5862306ce53cca49818b2cfa388454a927695530b1c9bf4aa78c4614ac2654aa5a0c650a484a42ad820e0ab2551cd4d191228e46a54a8396b633d45418c6895431e2c96d87f71032285c6858d6328d62f4254fcf0d27451a761fc869c949b3ae45264a9d88720bdc17a95c095334d7454a8a98943b28744864a8993162a249c683db18252a264c59601271a2a24b3c4a9ba4b2422a2e0c5c106412a6693b927b0836406254bd4e704392a5654a8415082e40ca54ad2a9083240c2226d27b089a4252549c3dd07c64a02548c66128e92a3e66b8cbb18d22eb44d48cf4951b18bc6444383831e0e0c5114a898c5e3182543c8370b4a166c9484a8195023594b3c8d6895034e34540448385920cbc16581070906560a507ca0f13ff27fc1cf83911a81283e5078cd6950b34646cc8beb1352328a541c62f27452a069d18d9e94ff02c40754a7d99ce30541cd8cc494ef430c17c919294e70b2cac1832e874f0d9c1d349f188d6132a464c03d20c11cee39887370e762322266c5f70999247e48f82cc8a1b28744f844398a1a10e250eca1d28191436286918d05f24302537c45108b64ac2535cd4b2d36310a534c0ab17560d2c6684a6598c232541a48b968807100c4b94a63aad64a9493a8413252119ceb2b8d6a8897115422592448af715ec00d801d0ce5297e2c680ab19ae0d0465d4a5d880629720fec1fd2d55) (ReplayFast.packedGroup 6 0x441423591210d76116c68190568d771aec8638cc51f82441420c824f223d331612690c70d771db4882446b85061aec6658fc1218e11ac66291050b4e010c13d90cd259e1ef44419105098a331c206910c88d711ac6624ccb84b6447c6629105218e169c144827b20ae4334a8987bd1106332c205910c9997331ca1284ed0991331e882847108f644542288090998b446c2f091048d770a2482b405b8132003c0228e2f00b604d435d45e1882e10547e0825b223d16fe2df883c8b8316a4b0585e10b8227ba192d0fd21820c94a14405da4024a44173910080b70a34752805b00ba1aea5a8cb5715c22d04a7d8b50996745548ae841522b131e672795811ee9316e294850098b3393c0ce8f04985b1ab4a284aad883240da551c2a7104129f67c686f31f0d29ae7a8840b1f0d280e0be8ce492c302ac660834119b9256e11b8a5a885b00f421644ab94fa12aa369c1fb001e0ecca5d9379018604d2100d21524ba1ab49304179840205e2325c95b12c1190e55685090c86192c1c98bcd06be2ab41c796c88c97190c5e3864b09fa34d2325cd270c862f1c6998aad1546280c1c78a6b0da6192a535cd33166e12ec2ec8d270a122a8c5018683068255442958a6a8da70d7c10f86a5166e1b4c63f8a3d8976176406896cf147a1f82369c13901720b5449985a9199a091c11646438c8614241c986d28c87190c556835518b51b4e32183371a4e2cdc62c8a6b11a234ca321c1490c862f2c28483931546280c3218d351a4e0d2c59b8d330dfe206c43893550a5634c2321caa314060e3c38f86d30a120e4c3218c7e8a132bd45518a031a660e3c5568509185a14ac621450986c212ec38f821f06c20c0c05c86070c3e186c4ef85cd12760afcb3f850909fe310a38fc9250e3d190e0f88aa314062ab41c780b90c0e187c30d8d3313be18bc2e68643067e192c10f962d127530b669a8af50bb23a5c6014aad955a31e46168391182931e61c9839d1989316e5518a030a56192c3698d35186e079c6938397199e0e3c53596a10afb21b410f857c8da72a8c501838f0172316453586d30df634cc303861f0c361a4462d85cd1d6e2d0262dc01721a53166551852b14051b4e5518a030da61b5461b8d27072e333c1c780b906c224ec36f4c55814e09841484aa39546588c61b4aa38742364249fd30105e62a8c41348eb927e23ac19948ff85de23fa097c2f3025d30fe2d280352a0d0476079811c986730fc9078c33241a10549024c3f84b63fe49028c33082e4832619d205187e1f1461991511052109c624c44729fd30fe61991510c164812033c067279130d634b90d2986730cc1268ff89867481420c824f241d30be98a8d930f7e15b4a18478181124b843c08889299a02ec1cd8d88814302844794c2b8d9a0e6ca3f4c178fb6203c1d54a659f121bfa4d2c9a514ca0d1c1a28b9e97d7297cac49468924b02e43ac85dd0bbe249254fca9f1a952f961418a2497b30c3c65946b18ea21ac2485c5a112152f2e5a08c891a9e35342c58bcc977b249c9874a978b4a0bc454b4bb9a99e51046c4491f9b822ae20bcc179123d0a9e1f182a6975712ec5b540df94460b3c01180de97072ad437f4b8190de07049d54b71825651722c5c0d10c5e162a5b5c1ef00f21d441a596cd29312da68d990af23712d9e2f5826c924f27344934b5f868a23ea4eec9dd27992cfeb3a88d883e707cc6a581f117b507ce0fc81f296633d8c7608e12964f16942d39226962f532455c4affa5ba03aa306c5a90c1a547a173c2e72a71037e02d80de95e313a42804ad3a02a493420c926695a31c74ab94acf8c5e3e92566cc45096e310a408d117257a0bec8c446e58dca458a20ec5d92bca204420e4acb8b6a08ca564c5a11e992b1e19a84048e171c2c3ae4ac585a60efa560c6d90df52afe2f58ac08d6b176435a4907920e4d1a469c0b911a518ee55f8c1283bf18ec0ef4ac399b24ddc67a473b8e7613aa560c59d0c2e4c249804abf81560d046074abd86720d1c690457f8afe32f255dd28f083640823b8ce6710410b5e16b8770936303ec09742dd85ba4edc4d84a6f94de114c93d4ab9a792097a55bccd9271a33d255ac5d91e2928d610e96852d1d21e60c78107013d1ba631e86e8856b0ad443c4a07856a281c0f78b469427079c51a4a099412284a503c2b510f22f42073c1c101cd256e4ad8a06956711547d3496992d24082503ca0721112aae3658d5a90f307dc43c4aa596322d6c5914a9d87ba0f7c93549d99e1a2e12226c44d13b103c60788ed894fb1b34af54a2d953a335a36dc1d10b961b6a49bc9f501550dce1b98b68889b24dc22649e78fda59e40dc47278e4e2b9a4a7c61b0e0e279a1bfc4092aad027e04f837e811b1164046469d8c721a72456c55114f91b863708a2c8e331c6445647fb878a1fea4a6c4bb1299163e108858e8b1712ec4a743b18b160ec249cc0b9127124ae19f892a954722042b54aa18112152a3dcc7b91929152e01d854a818b03140244a9fab22592a155c7070e020aac1904a83a46e48f4918921f1aee41f251ec06b044e097a266c4cd147a388250ec3592d55269650e80aa8cbb339c66783951989062e5418c610316335a2dcc65d153226942dc90ba934b0bb417590c68cbb19744d2916105f242e239dc7290e752a760fb8b18944b2894a9182ed05e2)) (q (ReplayFast.packedGroup 6 0x66e44385da810701f403f802c801b073c13f80830336075c72b81cf050e003405381d70336073c13f8e911c3e56047c641d784a6095c18181dd03ae073c0068dbb050e26646f4430383ba020a129c1dd010607741298e6f001a029c18189ed0ed90c0e14381ce84a7073c14381dd001a020c1298303082a3a1a181c4151ee2116c63c425383ba094c0a4800d18920c0c716950d128d0c0e00682ff98921db2129c1cf050e00340ee819b04a6020c378822704be16d41e583cd05fe0c0c74a8e991f06004c1838e2d13aa4c047468aa31cd10c0e00681dd0336094c169808328520bfe22d84571ec63dc407e8a6a84a7066c1e6884f1745077613f81ce83af073c13f8083001a066c0e78419014e3a441438e1f0ed9073e0ee819b001a073c00b8ef3082a20c477741cf83360cdc0e7884f03363c2c1298e9105d20cdc00683cd06063dec0a481211cad073e129800d0e1e1cbc0418149039e075c05381b3066e0f2c18585b901560bfc2ec96008e5f13f4387c253066e066c1e6884f06070c2c5d142ff9ce638fc0908f0884a70a0c0eec1dd04a60934041425383ba066c0068083050236c20eec19b001a0f2c12994f904ea0bfc0ee800d10a60c0c3cb82f71f1a10646f74303801a39343e0879711120c0c7ae84191ba90c0e6d58a7d0832292217fc00d014e0f2c12994f9166209d417f8257001a029c1e594f91662066c2dc83032a2e3a447c68f0b0de64f02181c5b90336213c053872f0e6a1c3c185830301563b7c3568f0e86070f2c0e781d703660c2c08142ff8eda3a52129c0a7052209340538291001a066c480872f0e6a1c3c0ee845b04a637146f78a49157e36da129c45b007a0f2c20c8ecb1f1a3c2c3798bb9032624420eecf87083237a20cdc24f03ba066c12d8dbb001a105c74341dd8aba1dec0cd81dd1ce6003426589f10992118474a84711d0a167c3f786f31d3107760cd824f05fd066e3bd89330de20f2c1e6821303ba38a470282531c020b9412c8e0306060c3c0cd41dd84b61dec12c81dd001a281c223845729fe3762503c2130b7250a20eec25903b9280e07c811683bb00343bd8213079a16e4501806b082e24cc0ee81cf03ae1db422381b3061605a428394ff18b1280e00689998b4e010c96789678f8a20a445a477b8ef6093c041825b04b200347168dbb2a1a39bc0a882871d2a116c4a3c12f1d311dee143800d0b4e093c04195130f8a1dec3cc893304b609643b686f113da116c6f48e5d02a24c1417790d0800f05440034933814e0a04041491b8eaa259a282c2590a6a095c29584cb2d1113067248dfd0a090f7e848819d248d067e379859d033d0786260957f0982106c0f0407787be01da0c5c18b218200cc7e9429f8c5e0a7a45cc3bb1171244e1ad88cf0d79244610f8102921f220445d4441813a2594220483b9076113c22990951076113c948883b089e243c88089110ca64a22488c8970f86220445d82852491001ea6180071235243e41d8453089e45cc1409094907720ec850860714dd20ee93d883b22220a048c292b3132a1f0c44092fb255d23f66de92f890770a1492a47fb8da2280a3e6c8fd15110ad6503855105691ec60f68a12813f042404f472587c22a7232ec1f9153518e61d187b08bfb0dbc3fd45e1a65a285a2c3c4611499144e504865c858f114ca3642358442088c1388773058e20ec11a43fd86c20eec38f41bd837a3b62192c21f06aa25ea11ac2232c5616441fe823486430f1c3a286830e49079e0f381e903d62b7a16bc90f05ae244448942d7928e45e20f0cfbd082a3eda0c5c035007e3eea06dc0db05ae144c0f086070c72123c0ed80cb0916170c2e485870b0616042bb801714520a2433687430abe0c844ce84fd1f065834ade828703162a3c28385fd064a226c0ce8a1a86430c842e3c28706150c8635d86b283c318e424585c703c2111c19045138c72122c1fe82d701b6144c2f0463b8c7646242cc916e8c77166c2d392828bc318e424781cd03aa0a1c0d942d781b618e424583fd05ae144e27e828c85af036c27e85770c72122c247825708de423c2e485c30b02076c2c38a2901b601ac06585c70b063e0c27c90d324e20b5c18585e10dbe144c29e45e1a4e20ee416bc2cd05ae2882252c4a50eaa1d2c6c044a59a9a1d1c6a843f98972286a06dc5e10c72123c06d81db039a0754065848b07f20ff42e185c907da095c31d84a48d770a1c2dc463b8b92170c14482870b0215dc2c38a290a0206cc0a4807f005a03cc2cb830b0b7202ac359832504021cb4a61819d19660c2c2dc863a894b16042bb858714521294142828d0292029c0358933061616e405586bb17d61f32499c0a7018e14d418585b901561acc529958b1242286c52244a5a8e211bc8479271094a45643b6921e894b49c403584a50d2601fc01680f3117e24cc64f8b571af609f46a749339332176419294c3231122fe6a68d7f0682345242dc2fb2521178629486390916171c0f085e106430c844f746bb815632dc58d8cdf199e4fb40fa87510682216a2f0c639091e178424585c90b8624cc2bb908f0b02160c0ed858704ae28a435d88bf059a13ec7c146bb8d7602aa499c63909160ff427d828c8d77338c58d8c63147a333a2f0c639091e160412b857703b6161c499858309f63e0cade446ba20a11ac2f0911a88d7) (ReplayFast.packedGroup 6 0x21ea284caf50d46311c27a8341068e310c6118c1509721a84470850928211a8e62284ff18861a8c43a881d15ea1d54b5a8643071e26144c486b78f1a300a351caf526aa310a211d5f7084517f657f936a85870eb416183048ba700d4b4344d7807e135c45345b3a50e49d4208902289af225c3e188810f8a1e643de884b05f6169407d86531ae2135c97f93fb1c4513ae2758481120116ae17789328b3b45fc8ba840d1fb115d627386a28a8f2e345c2834716fd151695c918b2476446494288ff2075150e50b936c8a83068ca6096708a23512407543ff83c21b3c17a9688860711fc1ff409981320c0a190c0990641135604c86e889a702642fe44c381324bf2231c099289d113e04c92ec88770264781411581320452217c0990d6d10ae04c94ac885302643c941c78132071a145c0990edd090604c87768433026443f420b813221f20e5c09910ed02560078095008a072a08dc1930235072e09a93250a5a284c261409580c20a3202dc46300b5024e049809511e5028623080a0827f0bd421740998132340c0e5405b9c5e016c296847d0985026609f8e091bee04fc10c8e27008202641058e150396150c07e8e0f1c3a4be442688fd081a1fac6fd8db309a608fc6ff420b889e20d4ac741cb8132072c3b287150a8623f43bc41cb827e0a04391413f827e026410c87210e2a1d9c01e84d4827f026438b85450a8210ac2ce813f007a116c67f930f085220844168f5b08c2157407e8d731e8e219c27784f10816134c6898d7b0fa62f6a09fc547013210ac2ce85430a823c742e98f2b07c6194c6ef884d0ed21fac230855d098611ec78b84d31d5604fc0518aaf1d8a17ac2ba85b304823cc209fc5471e3a157404c842b08c2130c23d847d0ba61444145843b0a3e15142a0813f1ae6365c3078d94827f3c5c7958ddf1096227442687eb0ca6082c09f81cb0e7616ac7228f311bba104c77482511b9904fe2698eab0416063c120813f1e62011c2098dcc8ba710ac04c8e7b1b5a3caa2a3c0990856151c41c8df889ab116c67f44d38a8e151475d442b84323cdc01e80990b4608647c08ddf0ed2209c624930e88531144b3d84d284330a0c144821910621c8a10cc287043220c446f4219813208646f287bd1096377c4188714843320c43b241a1843e2e8a04cc0991f2a5b9c10c8f69034237c479e84d50851086679e81a11be202647ca845109a620f43e384191f1e093c13d8e9b04323b420d0c6f71c56235c7b48f3d03423a6c2d385470a86022c228842b107a095c3e38efd0ba611aa46bc4d52dca3d542058f3c8def0264b7041a1add6026604c8e9b049e3e3c0d08df108323cf22dfc64d05a1068604c824d1d35026604c8f3d034210a62068f54834310a471585470342135607e86f688533cf404c86f708521ef4441844f1ed2118c2068e171ea9113e22796ec8853546404c41a183423da204ccdf11e7a0264715896701324c5471540a193b6027604e80a0834316fc6fc40999e7a1bdc0d08f690132235c788846b1f0a26543de884b09a906862a385430bd2113c21481a1107929be01d8de294d701e4443940b02a9294e28a8d489227244c5b44a4daab245da524c83b257528d63568eb31195288e1258290944307d4b564a17801e01fc03e85b09427003c24080610b61282661b852d1a95056e03c81ef10da21bc3d092db02b60704443491b8e8e33aa471c29f2686246a172c8891c750b8eb588cb88437086c51a41bb91c606ec23582e3186506ee17281ba940f05c41bb49f9848a08b404049139226115c22d91c4922741bc22a906c801b003448948f3801a23ca02dc00d00b5170600685c08143003405040df801a037a306c00d0c1927b60068ac682f300340bc41df801a077a4d4c00d135127660068a7290f3003443c46db801a1b6a266c00d09990aae00682aa855b00341564483801a120a2c3c00d0b0d15ee006857a831b00340c646a3801a1a8a4eac00d144525fe00689f8820f003408341ab801a06aa2fdc00d0bf51a1e006868691cf00344734847801a211a2dec00d0b791af600686bc80a300340284335801a0cd2197c00d065d0ae600682b8855f0034157497b801a3cd2154c00d05510a5e006829684ab003412a4249801a0922106c00d0419078e00681e283a300340e8418f801a063a4a3c1ed2a164cfc7a9493385e211aa480c1db2c85026e006809b04e5221e0f792d690f7522c2ec84b715a1214ea3582a30609213e1a596268f5b07a40f58b408b6300340fd85b08f5712ec2508b4e866336141964015802a0b141984797843e0d844bd477bac063182184c0f9033a045a182c30904960c1239ad0eb006f00dc7da824d006e3ed439a825b21e51cd685d840b082a43b4878877b0ed900de20c90f3006e093c85d4037806e1cd487a860b0f8a20a41f5873521ea111c22a94ff21e11dee875873521ea113c07e90ee8e6b1cd487990eb082a1dea39ac7350ef720c48784735a1d6105c12d8fb48e5f01f40b4470f97660e845bf46f18de21c3c65a83a119811c3e1d1839d1a211bc66108c0f073e30a226fd4a9116e109640181a592fe0c1a073c1e9034a1eac3d687a125b6039c0aa43cd83de10921e5c92d2ced0c0e1e4887a85c301f403f84de84a7106495d41dd8d5a11aa05ac3e1011602d20ebc1e72b4a27620e7c68305c1))) (q (q (ReplayFast.packedGroup 6 0xb4c3e58185035e07ec9c7852d032614e429b8a0913fe13f447482df249a133422d9268924f0b4c296892709fa358a493c52d03f64e3c66b86a50a7223a44ff908a924702acb3180ab1a8a35aa34dcb350d35213e13a827706151a6e66c8395199119ce4b0867306720d1c69240df80fa09144fc937d0d36037a3a8c0f31f060524a61472f8d5a4632254c3a30951150e1af85428cc316849864137826e1cba03bc20500ed17163aa87508607171418145d38086174a00ac023002915de0f8884e846b0d642bb4183a8ea060c33083848423084411a4639832618e226ac63f09a90b3625d8b8285530b34154814085b70b6c17990b6923711ac61982d90375171e14185c6889b1ab4226491983aa270a480c9e31f490ec6afa869f0d360ec20b9c1731db121363a4948e83e724644268be1179a246c1ca8bc717320e3c48081f317b62f744a289492b421e34570491b979a24045ed8bdd24122b82480cae1179a07d448c884d17c22f74491891b09f22f7c07a86930bb22e6459f80d10fc20e3c1ca890092470cdc48dc4f915c22f745e6891917062f7a48ccbdd09762b82426c919123621342958bdf1236087c1dd8ae1123214e40e187ad179a2f745ed887b24121a4caeb8642923714e40e187ad17ba246c5ef80f50a5621ec5ed491b979a2f7429c81c317520e749dd881b10e213e45ee8bcd093a2f6a48cc52b13e62f3419b8a329203089c1c48bc6831306242de48fd8c1e246a479c09326490b9617287c0806f0bbc174803691e30bcc17890c491df46cc4c1926c91cb12e46b048e181a201c674b93550b9a01c443448df81a207d43aa96b5167e204c2e68071a68201c412f487faaf21c0c5d7834717e915fe2bf887e91af547c14848c991923174abd80aa919331cc630833d192921fe6868cd9067a359a2bfcabd0afd158e2b1968890fb0f5c9dc875090ef0f5c9dc8a1490cf2ccc15d86930372290cb4a87ec909b062c1fe48399a9a12ec5a0483598c632241a28b988fd72e341a28c3c8edf50445918cf50ede31a23d5c7ab008600ec84847ab919245ba395c25704b659da06ec0dd090e036e06d84048073249c01c40f78d6e03dc01f90588073273482d803921791a460fa8690828f3ae44bf8a3f028e063a394c69712691c9e3d58d6f09462d52386c3b90609198e33187b68d9312e40ad948e8d231d2c39596908c1b16e418586b28b631684617453f81562ebc66c89af19dd13d626484cb086a124a1e5c447299d08ae2e19568841b23c48f041df827254f205cc0b928aa16c20c5caa70506187c30d8297051207f429a870d01721c1c38086070dce127c2dc8ba3177e226c352894f0d2212ec106825b0c1a24ec0ef89790316193427a848512462a5c4fb928683fb07f43868283061507f60fe870d04560a5c29c85350c0e03d4b2384af079601ac14185b9015626fc4fa85d90c8a1e4453f43cb83fa0a5c386822b0a6a03d4b2384af0b820a0c4d2825f0b72034411380ab0fc226fa115c29705121c3405c87070e021b9c3528c3504561a5c1e5824f048e096c41881410c9a50aca648f9709eb0dfc54b84f483fb07f461a824706b907f630f81fd0c361f320fec5350c3e09ec2bb870d01721c1c380861b12720a0c52d88e51552091431385c102725a8c9b681fd0b720794418927101560804b00948b13151436286853f09721c9a286c4bb096e2cbc5a3833f15c90fa632e83db18710a5e38387010d920fa42d4829687d314ac5538c270e021c1c19a89170e1a370426d86230dce0a0c18585b90a1a48f490f923722b223bc1f48d708d931c3405c894f0a72147c29585350e021c3437384ef0572096c26592712b0a2fa448c94c900222a0a154c7290e621cdca3a82a88cfb0bb4175846a8cc719f436486630e8a072c99442678086099a0c3c041007e554a084c38f0212061c180810289eb13d494f47d3964631a467c8cf5175a03449738791110d1e4e3dc8793148a1dec4908e972c111e4ea088793183207a459147b9963233646308e9719ad1e4ea088c69167e33d23a8c7510e96368a3bccc95160e324c64b8c89180231f43a680b12c211dde1e4862f089d1dbe0fa8b3e8ed3338c6678b3f18c51d9e01c94e1022e02a44aa42cd85922a441664765a4e2132c95c473b85ea0bdc23543cd87e20f32391c0cb14411c8659984bb03711c5e14283048e2b0f1c1e183c51a011bde1d094108dd3414487e845b22311ade86f86b721c61ba441890e68dd31adc87186e91a06412a374c6e9133242e2267c471099d1ba612790e5083209347d946b7a1be1adc20b8fb28d6f096c20a90e48aef003c2bb858112b516ce25b95a08a1314242d58a2e8a133f2498c8faa89eb16cc20b8a4687e32ed41a583f0879b341469642bb8f722e4ca7241c3879a30dc0e1875115ea07d41ec881711560aec62088d518890f3661b833703860d041a38c23182a311457a81c3180612ec2ec81f501a21f8459f8227071e0e2432142bb838630dc15d834b0a122e1a15dc1c30576310c61b8acd0f050aee61b81c309ea2e1c3748c44838730dc0e18c4515ea26144c4949124120e3c35b8642838731146238c4315ea13fc5c38079097630dc0f8875509e6282c6208c2302560d6c1e68345182a300c317886303864b6c1138819056e4ee415d86428dd32eac57a46a383ee) (ReplayFast.packedGroup 6 0x188c3bf8b79074214c457d430996920a44a3888b908de0e3c1dc83ad16f2108428b8afb167a1d2c5b696330faa1fea170cf3304ae309c12280df043e068c169803f0c76046c10b87bd0f920b84502830906e22454489845b061e23ba1b8c25706e10c26502821f05a63ccc12b8309122a0dc614383008613068c31d82170f8a1e1408d803f0f561d04a67873303d21f0444487c30ffa1f1c7998257184e09140358a6f26a24c3448e83c506e20dbc068862f0e8e2534077805f0f123694187828b039604ac32c85bb0d1d0b8606f821f03460b4c31d82170f8222243e188810f8a20a43c28741023600fc3d58f3304ae309c12282a305c20a1c48a871b1f2229bc9a887a90612533c0cc82e2861324547998257184e00fc721860f0bb21dd2171c741023600fc3d581a31e6601aca678733123a0344a4b95c701dd0b8606f82c9843e3ccc139c257061509863bf82170f8a1e6408d81490cf21c6a06fc03f1e6609840a48167184e1c6c12681a305de275c58e87c502361e6406f86790efd037e79982610e36059c613824d03460bbc58e8149007e00e44eb87c50f321f0c3fe87c1111209cc1708a050e82037c08d863b050e57e448a85bd14de570c1b382c885c31d0408d8f33049a18ec0d182ef048a00fc5018193033a1dfc14389150bd629bc1b383bf0dce247448589131c8617646d2427381be00fc79982610e36059c613824d03460bbc4eb87c50f322c7408d803900fa058c0af81490fba21e413b8a0506121dfa06fcf3304c2091403e807f02c6059c9be80df0ee63ccc130871b02ce309c12681a305de2c743a0811b0c76091403f8163001e4f4c06f873106ce0b84537838b050e2452130cf3304ae309c12682450346032413080ab14d22e8c43f9647134a0fbc51e942b19a50986799826104ae09340d18c2701922c7431d82170f7a20bc3a0824500263e0c02f8273050e1dfc22282e3140a0adc1b48bd885c70b2461a82e2888b1d041b394f326ba5af421ed2a9252a102c93b42e3859e040c29b89b884e73ccc01f826104ae309c12681a301922c74352863b02361eac3a08f83052224541c78a6f06ce09cc167864d2daa3e42139cf3304ae0914613824d0346032458e86a500be18ec10b87c30ffa281415b830f11362efc171834e84c309cc13882611e66004c01f806b04ae093413d8c27034618640648b1d088a20d458d8ccf19c64d6ca00886284e73ccc0098f83007e09cca7c85e30b1217e421e908f059e1c9c12b824d04ee046c48a81a30efe4b1c9e086e70a2509a609891c3081646ca08dc03f0fe5045612681a281930bbc38d405fa38646cc20591bc807f3ccc12b8c270e360a040d182ef050a00fc0498045048a017c7c1830b001e2c743758737126a2efc25d889a80bf3ccc022809305120a04a388257184e1c6c0d182ef001e01f4016c751005900fe0bd8c270e363ccc0498045001e017c0a4811b0502068c31d803f05de528c3de87c30f8220bc3fe888929a20a241428279122a1dfc3a085eb00fa00b40798541032603242238d89263a1d1c37683a10736054c1a682690bb21a0c317811482370a0402f82790e8205ec613871b03460bbc01f8149023628c41448914823705ec613871b03460bbc79994a30f8a1e640498045088e046c064405f80be087c0bd94dc80bf3ccc1268f33008a020402f817b184e1c6c049806b03460bbca5187c30ffa1fd443f8ba30156591c4d2830d0b1628f41a647f585de029c3948bbf113603ac96d886f26aa13e4131471bace21c6c3fa47a9900a390c3d49282900b53d451a47f5ace243e420791008fbf398472694a3220115060d1863b2ce20bbc2a047759f2216ac2b54733834618ec3a087d50fe5137674786928897112c25c84bb17dd112e57384b715c9082e36693d326fa19ec1518805041509760b886cd098502862258733252611ac05092bf1c921054961825d04ca4902050c733252611ac8598213120e096c12b92c324821f7c3e288290142102c95340a18142137495a47338e660a3439980450426241c0b3800f012611ac920802d0b561d42399c25b25860184953840b2525112e126919485970c2c165438587161ccc46943778b86547a16fcf9f15664cca16dc259150103a61d180e8837706ec48d82f105b506f60f480b111f906de525844b24ae11249254181895e2daa09ad3cd10c24bd2085c8b3197e0a72074c749037a518a063c92d057102fe29680bf113e335a05fc539001e05f416f8045017e04d403e817f0302042c2968d6505be003c0be807d02fe0b4c27e8d630546031c1628d29141e14843668d5b0eea4caa063c2df0a5a003c0be8045017e04d450b80cb168e031c6a584af00d613f46b180a71a1616343419567115e22a43c787f501d206dc9a542df82fa09e429682df288e35941bb847506be335c0fd8a1d03aa0cdc27e8d631a161a0cab388a90fea14b468583b3070a0a8c9f784f11aa90b7e296837708ea0d7c16f4377801e0ddc1af8a5c86ef0ddc266c6d306450dde29682df89fa07ec50e8cd71a16358c6948bbb0a7235920bec52d099a13c46aa82df071e14e42908d651ab61b2c1d98d2902fa13f41bb48b7899618421bbc52d1aca335c6b188e926ca1a0423588bd116e22ac401837705b2559a266c3b905bf14b40d7801b05be150c66b42df924e)) (q (ReplayFast.packedGroup 6 0x111c01f942901be046c48a91b324da159c1ef830f04d2079c13b82e314de1d0206fc5290a1902e602b802d01be3ccc126947102f6309c0d180c927ca09ca02fc379097628c2016c17b184e3ccc12681a30192091406f805727ca00fc00786230c420a1c13d877f005a05240af807f00fa020c05c871b13ae00e407981090f8a0e143cc89a3022e067408d402d850e1dfc13d817b184e3ccc12681a3019200641868057088e00fc0168bbf113600e425d821502361d043e280890f0a36bc38d402d850e0b2200ccf3304ae3ccc613811500ae00b4311811d00be006435281cd02fa0a1c13d877f03a612e40d98d0d1a460e840ea41b3871206ca0eacd1d0a5a30920e9c77f043e068c6138057088e046c31d8741011209842a581b903260e2461841cd823a017c79984bb0bb2046c94d91c3250609344c1803d14ae068a00cc02d00be015c2238f33003212ec08d824d050e09ec0d1877f0e8202242a5819d0e35006602b802d0c46003c06f811d02fa0a1c13d877f00320e1c0d9c53718610066310892f003213442e5869f1a4105f602b802d0c42188c00780df03aa047401f8cbd19b228a4143827b03a61dfc0d7838514f500b661380571e6609340d180c9005a05f429486b282fb3ccc08e803f00ae093401c81a328e2085c3e288290f7a1f24223817d122900b67998057049a068c61380c928e2037c9f2800f005a3ccc08e803f00ae09340d18c27019251c410b87c30ffa037c23784310842017c03581b3039a0aec0dc862f01a225643f685310a5e075c521894d069e346c09a8d24839b3ccc08e803f00ae09340d18c27019251c410b87c31102037c2378433001e1a9418441b3a856073202fcf33048a015c02f80df27ca003c7998257049a309c0d19471019200b4799803f00ae017c12b8c27049a068c06481b3162a51c410b87c31102037c2378433001e2b6c599963f0613574c2d684d10b22193433a8f9083673ccc02b825701be4f94007942b036604f404181cd98b6199cae996c683673ccc02b805f04ae09340d18c27019251c406f93e5001e1c6c0d98751010506ce0e69646822b032408a405f80ae111c01f8f33023a017c126827b0e6504761228f3280bf0a1c02b86210c46037c3bf811d04f6017a08ed455106d017e00789a3148a0e141c3891880af3ccc12b824d048a309c0d180c900ae017c143877f06e204740d9830886e3017c143877f04f6015c799824d0346095c61380c901be11c408d863b0e82544c04487bd0a96220c0c980910c8610f4a79809d1c4106ce93884bb19c606cc68a430980be0a1c3bf827b00ae3ccc12681a304ae309c0648245007e1ccc58d8b2d24e206ce1c4852d0c85017e02b8f33049a068c12b8c270192091401f9471042e1ef43e287c9105206cc3d5891500be05f61f588ee80bf015c0be830900be35320becf330366037c238811b049a068c12b8c27019251c410b87bd110624546fc843d013a015c01f800f0e662d0458d827707ca1e9419f82c1010607ca02fc057007e0c2402f81e903ee07bc0e1817d03e5017e02b8309191203443178f33049a068c12b8c270192333c0d98915023651c410b87bd105e0914035894d01de353c02f878913a20c5c9a084a51aa24d6c21594cc86130f1c79981b301be11c408d824d0346095c61380c928e2085c3de8883122a37e421e809d007e1eac3e2879900ae0914007806b067e07d402f81f3061e0c540b18083140a1c6c0798107022e032c0ca82e181de4b6c21441b380ae3ccc12681a304ae309c064824501be04740d9848d0916076c39b8333165a12ec68a41b3907249c4007809d05c212ec6718d15027a50ac0418d7503e653ec0d98d7e85c3003c58d8b2d027a50ac0418b5103671a5c3ad95d30b5a1b6c4bf411d907249c408e833f09fe07ca08ec30d117e12ec5a0834116ad015e01f811d1c86015c20a81b280af3ccc184824d0346095c61380c928e2085c3de87c9105a00fc7218245122616d406f84710236245422d926d11de015c1fb830d09b60dc4280852d05c10dc6799824d0346095c61380c9042e1efc3b187c311021a942ed860f0ee90c26799824d0346095c61380c928e200fc847809d04e7003c016c07f00fa00b438d41b3881e49cc22c908c823b3ccc12681a304ae309c06480df007e003c0ea81b3029201fc03e871b0072275c48687c50b7a1e6408e89648367037c143877f04f63ccc12b8c27048a004c0d982731c4253cc28d84f90a56075c0178c310e7a0d4c2c581810ef10b865428721023509ce246848b03b61cdcb3b96c9276107562bc85890bee28620d9cf33048a095c06f81b3285614040e6c66703b617fa0d9d271056a181c7998257184e06cc313967713cd06ce938811b1e660a1c3bf8607049a068c12b8c270192037c01f849103aa07340d9871b033a0c2c28340df9e660b8406f821f04ee09ca170c0df043e068c01f82e116ba125c3938309097612845a18371050e188c3bf8b61074214c457b437196861d54148947111720ee41d68b6115ee2ce436696330faa3c02184c2e1092e1c9c7998b5d01be087c0d1803f0612128c6a981f506e20a4445c846f071e0ee41d68d8f013a313469c86cd0e961bf4b1994150bc6364a1b8cd53092e1c9c5ae82870c461dfc6c783a10a623132184c21f034600fc5a48309050e) (q (ReplayFast.packedGroup 6 0xe0c4c343ef8a46063a1f2cc61172e044c60043dfabfe1dea1e7c3b515810f2e1cf9410875350ac61a85008017176400543a7acea19121c6d61b1ad50ba61d089008597005c2e3417d843e098a0bdc33f18f502ee5f9941117ad028e5d6954b174d01de3078900809b01e40be400b85ee4b2a001d03b12d6403a000c001088e02ec8ed827904d6423c94080a30a0609dc1f2916f2122491c02690fc800309ac94283e522de02ec8ed827921224c543e1880f0f8a1e1413b92471e42000c23794f906ce43f41ef82f51b5e00041d280050012002c042808703ea1d9c207828b0f12221a001c26b250a0f948b780bb23b609e484893150f8a1e143de884b071a49dc051850300ee000c1d38ac90ae2136494040778176476c13c8277071a49dca7c8367074e01dc941826b250a0f948b79091262a1f0444486150c7e18f40bd83df21f905ee135928507ca45bc05d91db04f2424498a87c3101e1ef43e48277248e01dc1d583a905d2487c01682cb048605ea1d3c0bb23b609dc923826b087a4a121c6c26b250a0f948b780bb23b609e484893150f82222413b92470bd24c7494342cb87ca45bc1748257243d01de12d80768263111c0cf407787ca45bc943901b04d64a1405d91db04ee491c9a987c3101e22043de87c90de60bdc13c80351e420964123921f23660b2c03b890b071a15b4847945f29f20d041d340778f921694098862f07ee107432885e700ed0b2e9439285248e1bcc1f2916f05ee15aa098c04f006a169462581310ade16dc20e867084d702ec13d91da81770fbc94280bb050e491a06fc89d1c4502ee1f79285002e487c1f2916f05d24a1c05d86e701be4a0c47b8ab11cc1037e05d83ef250a005c90f83e522de0ba406f86e7250e005c90f83e522de096c80d8ab1187d037e1f7928501761a9406f40bb87de4a1405d8289212102ee1f2916f250e16941f79285002e487c1748f21007602246f287bd0f8a1f0c3df882f0f0a22043fe876304d62ec49ae93630ada15c42f685ef05964a0c47b86710bb61d1c23186471132223c420934108ba02eca8083a111660c5c1a742cb87ca45bc9438de50f7a20bc135935d24ee0fbc253928484d70f948b792871bca1f143c2803b07de4a1400b921f06ce0da48fe826b05961a9447b8c312a3e064c1e589ee85970d9c6f287c30ffa22043e2878500760ba41c780171862064ca67844713720b2c186834f072a15aa135c36923fa0db41b383e522de4a1c6f287c30ffa22043de882f011216941f79285002e487c174838f1e42104c4dc82cb061a11142fb8f4b11ee0d3c1e7862f0c5209aa222c3e522de4a1c6f2836708260e3c1b491fd07de4a1400b89b905960c341b687c30ffa22043de882f0b4a487c1748f2124ee229431783f7069e0f3e1fb83cf072a118c327867088270fbc942836d07ca45bc9438de50f8622043e287850f7a20bc044803b002e487c1748f21088e02ec1cd846524ee104c452443d8de64a1a1f7d0fd250e0fbc94083e522de225c3e1888121224bec142924687df0fbc943442981e61aba1f7c3ef21f9104e317856b07ef1a9c35586ad089d0fbe1f2916f0b4217ac01d808905f64d441f7819503320fda207c14d0296487c12b901a87ef0f948b788970f8622043de884b0f8e1f1417d82031e422a4c9408653114e03ec97c8e230f661dacb4686cb0e8a19fc319812701ae130a1f7c3e522de0bec44b803b0f8a1e6497f928087cb0a04141827f21224a1492390fd250e38dc940408f8112023c97b43c3975e025c60d4389811231b4a0142c9947621fc16489a52d2a591a1c3d19322ee102c8c0438588b6336a1b8c7351092190a063c447018e41e47cd841729fe41f2063c44706e2116c1c282971e9617044dc85690bea031a1c2c44720fe4b4470b88f886e3111c06c830fa9fe41fa06cc28724220a2483c86b7050645541878ffd04f6473c0448b2701b20394418921e861f0a1c908828920f20a0c8aa825b24462fb43e287990d6e489c778922086132ccc25a869285f333d419487d285c710cc24942dd85ba11ac17b8faa85bb0bd417c8fda859324dc2a383490fd509ce5d38ad91722237c5d74269838e1f9414f420f8962083a130c60f1d6d085e307820f8a6e07ca0f3c3b9052100b606888f5144200b440941d5a0fa067490a41d38d6222c43f841cd8b42254a0dbcd1d068235820c3c187217906ce3b68fc883474cf481a8968832f192c99a81b682fb07dc25c9561170220220bdd283236636a480d41558d821d7208ec17905b9046e03089ec822f0cdc28485ab149a0bcc85f840d2179025e0fd813712e601fc04b40218eaa045c40c96b5025607d41e180d108520dac010411781a212d496d8886804300843c5811680431d543d0811725b61e3c40c889900425ad208bc0d1096a221a047c60f182e2d9a010c3c303ea03440958021068a045c145808f26820a7c19f84b50eaa4c0c10788d916ce1f6c3eb880f25ca0eac706819702a9045e3aa84b50f12204c44793e92d6a4c0c10780b1182e5332010c4b501a21d540104115876a44ea084d107222e104c7dd40df8a6a1702064c1c7101502e606881e9279a0e8401fc81b11be1e3c67d402da682315414e40198e3602e4799824d034605ec61380c9005a51c410b87c111121f143c287bd0f92091400c830d00ae) (ReplayFast.packedGroup 6 0xa0c1328017030627c45124183850e09ec132860705f21e4c3dc88a30306504443788950c8a1a6c67e429785c612ec25b8b4684cb09942968296867721fc25d9646855716a416a85310c49099613282978d6609ae00b82830d75099627c8265092a005c13582972bfa13ec43f82ab06ee0a1c4c842ab802e0a1c3da429784d6359c5a48c3b1ad219a425787451072145c6ae863909f62f4a135c4ad097609ac41c8b4b15e62d3428b874d0cd22d1431c84fb15bd09ae25d8a45095a181c2e284fb03ae591c27683d506e62d4440d89750a2e1ebc57e8b6f09522ba2132c4fb09f209ac276826484d72c6425d8cd884cb09ac1328a4509765822135cbaf09762b62132c0ab0aee1c0c40b88ab04ca2c9403c853e84cb12ec46a8b1e83fb0cec00040db8156005c4d2964710fe28f42c58ba680c70a0c007825b00c620c4232801900c213bc06d840080c70a0c12d8287001e111c00b8831061616e430680ab00c609aa0eec5d92cfd037624080dc831713f4055407b8c46003a031d429092d003e00b806300f60a0c12d9271099609ac31d8289050e186c30f84c30916062c03e807f061602ac24b81dd089a1d44220800e831704bc031407b85120a0c93884cb08ba018c00b807b031613f42e0407b899649c403181fd04d6005c03d891683fb005c12f826b08a2015c54a96d927921c0438381fd090a25ecace82aa8167005c14b406385960a0c9388287002e132c0318a25016617dc144827b08ba181c21e8eb907161a1421c80b11822304c60f8557183102ce1419271050e005c265828904f6099413585030326289431d845d1fd61b3c26380891c9a02cc3e2879903c219bc2338079206d140e031809d0a423882031c4cb05060a1c13d828924e2005c512826504d627bc00b806284cb26e44f78f4b11ae09942fa82b880c7015c22680ab09de59dc031444d892e50a44fb844d1b95139e25c8afa89b316aca8a82f3217913165bd8da31b4219cc4688d6a867750a41bf4231913608c41a2833b1655130e00b828717c9129e77386e104a5128e2be956283bb077488b4497892e4622250c28508b907760ee86b6892f1cbc8ac42e391ca2d22152c253054a0b8a120c3c901a2090216fc49105be1164810449185be115c999426783ea2be2016c62f0059061e13385d3030d062626284970001003e00781888107003c0414069801e01a20bfc00f02fd100e00784028883003c220448d801e23aa245c00f13bd11a60078a5c831b003c0c64453801e26f2224c00f0cd90ebe007893a8687003c84f42ef801e0eba152c00f125d0996007892c84a7003c2c841c5838a2472128d15505f6489a023c28520fd010e8048043008e092c7e54119916a208422d803d0b320f741038a41157e173c08c40439ff6011c7e582531f3a010c01982650506404c45a88211106102c80582510992289caa384fb034109461298f9d04ca11c423d82a4808f08bc1298043006609443e38f9d04ca15741a19013008e0bbc013434390620992129cd0304c9010e129824f066e3f2c80485a7008616e472687c510520d0c223930e868753fc13242ef9c2e4032152cdf920190996b458265049e3f2a132d68b2012403c132901308aa0a941294265a0125a2c80780171ff6099415284470892403425384690a3249c2152d015054a4022132d009201e3e7422b80171ff60a9480a425384b23fea128c59b0b5e544c7ce423f819607047b3423d83d65bbc09a83a108a6504a097c0170315048600b825e823318f402d40818cae196c0e5407b8d9e09940f0405b8c12198a022c641298d00de37982528067011490b801724ca00dc92480331332459a01bd08700b600dc07e848c80b749241409167008a485c00b926510761cd4ac09266808f20f42094045808a00ce39a92670066498a022c73522ce0bbc02294292491011602292490e6a00dc22d883b210e0a048b3805b24c623fc8084045a4ca1cd49248045088e0a0c1329166808b53fc01bd25d2d12492401b908708ae011c8b38257094100deb4480452492011c8b3801900c2020439a814902ce485c01b812124c5011e126924924ba105c80840338066404403d8251242e3124023407b8066404492e92490506499422a804704a2485a023c07b006640449249301104e220441087c9008e03ec179812f1c4605241a1823f235a260ca16925080f7168c924403389160464019807b249201ac22b845124ba124492a411982a2128a03dd24901f6111c26184a2806703ec92484c3242e4c04410882b0efa1e6c01983e3023208f48d68205009e1d7c03d80a90915130e0a8812e8947092c90b44a1a42e00dca1444919c2e009a246c05b004d122e1409086839b4c440e687c30ae2243a22ec45d20fa095cadc845d04b241f222ec48b066e1172245c48b04b63e8a245d0512122122c83088ff214d117683e848b20c242a4396845c8917424412790a9049a10647d1445da12242b42d1804305e2232c3e18881215a388c8534445815655b443d8ab510ee335a01fc1f501a200fc1eb431581a2086426187e7062a22ca21ec50f0a79062603f8188842b182c10a8e610076425208dc1d109ce046a20ec52d24e1049e1d1831e824b0494093876a812f0d7c1dc8096882729846fc41cd8de60732207c76d000107560ea86b687ef341ca088d128707))))) (q (q (q (ReplayFast.packedGroup 6 0x224c44788ab085623546938337075a0c2a081c0f11a9e01cc6a38299191101ce06784f300e61a845a08d4f179608b441c8227191203443f08d4c80e7353441c80730a56033a039c07301e313e40674073819e353c5298d070d0612946a88c890c5e0f1c36585d9089d01b631780d1079207dcad0895914723a5c090886910ea01b4039934126b622cc2f5808901e2269c075832c81e310ec1458e0d024a1f42075c0d101d5033e26580ce81d705c40b6810a819f2a7c6a58d4d19122d0406889591d2e1064000407199b22c6403884bd19ae12d407840718206336458c80a301d6033c27f807081d703ac58c80a319ba3364296852918261cfc66740eb96322e9c03c80ea820702ac66c8b1918c20344317896f0b1622645d3878f019e304c0f4948b01da335c05880f18a52333a067c52d03f628b466b85f1019e006c2ad80f110da01ac42c81692d5614dc091813b196a334c34684e5081a132c00040f1963203ae66b8cd912b2034463040e7897a1a0429381c1024101c66308c1319ae2c6425e8cdd2a1621bc44a92db10d2200c9a08753145a27944f4862f01a211dc9ad896f053e221c03580ab044e2e9c1ae8363196a01c413f878d1986040c0b884d32929033e58c874f0e9202ac0518cdc81534d54435888d266e21a44018875097a1d241e295d5292e05c47a986cd119a02a437c86550a76090414580cf071102be38e802a814713f405784f9014614d409781f3095e02c4070c4cb094102be27c80ae819b04ac0d840af815e01e429c95a5025e0e3c0518057019a0d143d18158815f1544097838f0972504406680af00f2028c29c80db055e015a066c0af00ae028c0898079025e0e3c07380b12c5102be05784fd17a102be25c80a30a72036c02b812f071e03840d1815b02e24d543a9895910d221ac43780f10fb2033c0668803266e4b6c28f80eb023602b436880af27ae043c1f08091040e1eea157c12f071e044c026875309de147c6ab8d5d02561e7c1fa41a38146015c03d81a3022601343a983cf1a55068e09784fd076a2f12070c4b900f203840adc4fd17a5038603d80e1079e056a070d35510d64cdc051812f071e05c407094a106c614d40f9415b89fa2f12070d35510d64cdc43488030ea6028c02b812f071e0f140b885552942038446281230a3e046c995945305460af429a83f6823713f45e740a38a72028c08d8af302b601e427e8b8482b730ec579814788ee300208dc0a30a7204bc1c781832821028e29c8057025e0e3c61c8af909fa2e2403c8b8916be04ac2778c4e80af04bc05188470d2a1c1435e82b90eb209fc08d85350996015a051c1470d6614e406d812f071e2b0c0d185cd2cee0cdc1ad836301462a940ad80790b66335c4958cba83471dbc3dc411b82362ae20a3c3bb025f14d40978257025e005c66689250a721bec36a86d906b61d6436b83630a5607fc26592710a0a13bc0a380010c86292420c81a2825f1c7c03d84ff025d00b63aa802c85572f4456f8b97127a25045e2875305431e342ad428991162d1a13dc5f322c509ce1d684a684d305944224265802e288a0eac52b00f507460509046839f0e6c26f41b183de29aa0d5c57503a1069e22384c0830b12c4b0f400f801e1d920b0c1db09d500361b0800c8213054434540bf9c86000420c8490803714e427e852d0a6e49c412c81b10a5a1d741af816702c20cdc0fd814906b202fc0c2801b0496073c0d594bb0212069c0558ab7154a111455a86ff1459042619789d9091240fc08488a705ad073e1af83370a5a07ec13282688363125400d825903f6340ca5d852d0996111c264875d06be059c0b08193035609dc13f848105420d6424189050d722a8446d401b8a5a006c080c5370995006e0c2801b06be0d640fd938f13520d8c19b852d020202ac0ea80ab066e01ec12c8ab70bb24e7a0c2c1670362340c12c827304d25a2205fc35f06c6059c1ac8337017e06146818259098d02fe1c780bf0f4e55342a9886d10d622ac44681cf1ace35ac2c29361071a1b2c2928d5e839f1ad40e78d0c817f14b405f85c507a6205c40a88ab111a09ec67a8d9f2ade367213dc815111a2ad45b98da10d2216143078d9b0a4a35ea0c2c35f06c6059c1ac83370a5a07ec9c787cb030a09ec05f8a0f0b8a12ac1e984c5156a367a13dc33704ca09645694273866e0d8c3d3835904e606a415742658f4e0e3c9c789230f0609942a9869b10da176443d8423115628b438e956684e7032c00d80a7271a286c5a48b4b16561764a944269871e0d7c19b852d03f602fc50784fd271e171405382670e461332133cb23073e2dd2132cd690d462d32100c43f09e907661e48317063209a20c1cb65096e139a03dc07b0596018a090c4bd2892142a06dc3db0cba099c1f4406381b6003c29b80db0506018c00b818304be089c0ec82870242099430384c30156587410089210ef6291406896af19fa306c37b8cd883b3036c4f8418381b60a1c1418265002e17342dc879281b715740c18265098613ec09080ab0506099400b964710fe036c4d2858b0556096c5d3870f04e5060e13284c309f6060a0eaccfd16520b3466e4183824202ac1328017050e0a240ea84ed0a5a0762090c18304f6006427c806303061b8c090427b89f227c2090c2830241060e27e84f9001e187414383af0b9a) (ReplayFast.packedGroup 6 0x1c4040802b013304bc1c7920880db14d4018400583ee4d540929209271a21a4437887107260d049a08895000900c6038802b03ee020401893f318de18bc0548081005601c401893f301ae31ba018c029013201b2014c071005607dc040875303962fec01496b500621bfa04cc02b03ee020429b809909fa18bc054d48b0155026604081cb005631bc631860f03ba062a036c06d00e202040e5938d005501b601580810ea6072c036871d0c4e18b43178c65134a2fec5c8935510da216429b84cb09de0fec11f8c6680db00ac0fb80810132307c5bf957d00d9026604c8071005648240404099805607dc040809918de55f429b8c62813300ac0fb8081039600c2047c08f021a4e02036c081039600ac4b8896d00da2fea047d35510d64cdc0fb80a902221262018d5a110d24d0443888750c5e59e4a9887531d9a11dc9ad88b30062023c1b5836d04820264075814f0d520d449718e0c81af00ac0f68081039656840c9807128221bdc1c7812f148a2844506878d14f500163a9862f11b228e42ea86a90132179c30b8885105e1f2406b826d000a0354565829e81af0a7414d80d7046504962e7862b2a650206359807101022ebc0158757164a04ac67e86f7183607649da881b10e204920ecc1fb0d361b4ca5d8323014e032c50d412b810200ac3ab8b2503ee50441c7812b10de21d496d881d07b20cdc63593e9014e0f0c058853519c504ae3ab8b2503ee156a092cb2503ee5072040c02b0eae2c9463580d107f5015e122850104ae50aa015c08109fa02ac0158a5f164631a40688cf50c5e04e403881f500560cdc0e5807b0bb21f844a68b3f044e01ac1c7822d26da33343c940418d9a05c41e2804106320c4c0e395dc80831b341e2821903aa20341889496805700ac67a81cb164601c43aa81e3293100ae0158cf503962c8c03c8bad06c602ac03885d903ea07a2015ccf503962c8c02080b318d218bc03881f50dfe00ac40985cd268222cc113825f04fe07641668419175a02ac908840300ae2482040c1d917590106092806b00761adc020825b0101049659180ab19ea0b34038408180ae049467c806b0076093467a89fd14022c8c03d84ef09fa33b45d68b71025602043ce412599ea072c03d8447024a132c91d408190ae51c43a39429261e201c8ae915f1cda20841f685d10c7a18243db808109c507a6194802a83c7034463441d998d22c8c67a81cb00e22dac05580a300f207bc43181b325b620649dc8537124107560f4825c838314a459480710a2a2bbc0e08b1a83971acc29484bb0d6614ac5948b1b00e214b45778515038308f459041b380e21d5427e80d10c5e06cc010927103820fec0928ce08383070403840218366034431780710042070625d88870f225a02010c0710eaa14ac0d980d10976221c3c492db26822064279935b2d6a008429684368043183c0108cf0836707cc3178071014607d45d9957d28ca2eb40b7c52d16fd03be55a8b8a81db06e43178b3301a20f2407687890f1e4d0444c829f0c92072c18b86a91a1d03b659980d1110d03ae31780d10792076418a40ad9486075c5d1821f037218bc59980d107920cdc05c8bd5176e250449e81b30d060c840b7846325b61f8c30480ed01de02b407541b3837218bc59983c917aa2edc341831483631c444c9966e808f011c90a41ad90b644020d4d23b03a24ae443282f31c45068e18481b8833b0a1c0318283002e0c2a031c1d500c50666721942882db0d2c0f9415b82b612e425d8d9e82bb1b0c0dd415b96f212dc5ba4159897612dc5b9413fa2ea480c159928a82772fecb198c5e81c7038c679412599f2183c67a411b83e62fcc3078bee82172bac5fb8bf917e6180c5d040d98b3e4c2c1f540c9843e21fa043c21f1d01021613b90b480c316ac478919480ab1064019405387a2206c3c7938d11f6506c5a9403d807a24a201dc03b04b602ca01dd2210166046c8aa89e100c2036491280850326021c83c86b7033a06540cc922301f60f8c9088277239e17ac8aa803b04063b941229513234a37443de85b50f6e3614a0c805300aa0322043c46d11e50216059811b00c245544f0808520f20a14908846d11e61adc0d681a905ea078c214817e810b046c03091550076036491186b7010a09dc908813f0f8a1e14a7f844708c22e9490e40858aba455401d91cf0996118426780a7244a4874aca8df925e6533a030c11b000245544f0922300c201ec9389225088e190435b815d0f82222433091cf04ee1832030d2230166046c12291a50b6a00048aa89e109f60064030828d0d6e273483c815d0f7a1f143e187c10f921e14407888901b2489483f8641021616c40468ecf0c2a48748e785730bca179c3a2827729f21ed41b382f5033a36bc1d289c5000a0024043808503ea08cc217876682370934059410f85f61ada059c0b31ff9042e2ca82e5259d02ce08590050166046c800810f00c6049422b8f9b051e0c2a092c10b200a02cc03182d3021e293a08dc10b10624012087c10b05064012085c10f02160a04087cfc91ffa043c4cc8f9a821f3f248038ffd0d6e560422a8d032001042e13a8fe31f363ff401e859f0c0e263445a88250f02010c13f81b28207116c22e40f1819e14ac039cd4d1aa203c441c8103131e01c46a680f11a9e01cc6a388390e8a1a0410f8a8d2bca)) (q (ReplayFast.packedGroup 6 0xd7cb644097992a025c9048cac836706cc4d281b304ce025c136874f172e14e41f294428367099c04b8c930776087c0d9830a84db3254133c26d195a14e4605828f04ce0cdc15d83b1190a0e4c344828a84cf099c9c6428f84da14e46058cad000a26944a1828b8a6a327a136c53904ce11cc5be826d134a4e32136c09704ce11cc5ce941111a20e4c19b8b9307622e52133c097096612f429a8c9c84c300841af849e8043025c0408c97195e12f42398ba111a2008490483370682001463d8261181a099c147426187260c94643425d800a0d1c9c641fb82260d2435b4097962202045898097000a2c3c583834703f62bb44a18535161107ee04085391625025e588808116262c1c29c8aed04da2c0c1aa83b1160a0e4c9bb40818102030c04b8b0903f614dc57641fb81022c1c09bc3a104ba5042061c1f9160d025e0408b0f1ada21d440e809715da02049e68b06812f02045888261000a087c5878d6d10ea2074435888d0c1e1d241dc8b0711ba2c1414596c1005207ec04b86d3026e0434061858e85172c1c19b83d884c32c3c6b68875103a207c583408184c232b40408c9505160a64002839f24110a661af826705310a2e1308b9f192a32b44689209066e1c0c15d839511823212130c28b04c22e74b688c9284c30a2c0fb8261134a21ea130c28b04c202041dc81b30781098625e828b010207dc239853703e6183c130938d0d5a0e0a145c08103ee0a2c25e801b04ce4d5443a881d051e0a6c3f886310682232463886d30a850a6e1478c731186001414cc54302be11a2147c1fb0272285cb55428b9926006c0fd81f704da31dc09c96ab00d6285c065949109724ce2136c34116b5099e065847500d62562040c0811816302425e8c010f060d1c1a09209000a287c5fe40818102324c092c4b90ded020613381f7097a4d549f9886910d603c44db8c9510062234092826d18fa020410f83ad10f60cdc1854081a7e6325400286690a3a0202136c7490d9a0e6c4a388cd1856525c37c86f5118d02066498081191d099e25986f7192600ae25980b103ee5074435883f0c1e0984015845e84bb12dc587424197422df4a0481f283bf2f545c68bf913ba2f22071c5a5043a1f143c287bd105e07141bc94cd01c6533a076c1df2d5102b607680ac847f04bc3ac83fd076a0cba032c24f048e096c16d866700ca2c5a01bd61d0b8a22b46b1400380060004b448037098d014e0f99271071e0ad40678345271a2154029423391c228ea10cc267168d085e23c8487090211ba107c4cb24e202fa0dac4bf144d043e24a84fb021e0a5c0da824f0496087c48b8347000906d624a807104b20d7c36781b52d120bdc0024209843e0012101c259049e01c20e9d0b11f52106484c40af815e074a0fec73b14ed07b65bb95a116e5051e0a38c3a83d335a423b8c9683c72a1c58341dd875a0012060c0c1135907662ae8e4283970ee400241c187760012047c1710e8e12f49f8808e833b067481d41b3897a32545cb84a306aa31ca0c5c2ab17a5060657e899f1336507c62b416f96ba13240fe415986be00120a7c0330832484205ac04f01f2082405a413b89922d744ce412b95a60bcc39a411180f22f54b588be6820314b4080410f82b2367425c8b7680c301848af810f2481043618092cd000903ae30285ad04a5035e9459021251e440c528929281570c1c0dd8004815349c42188b5c810312f4a1340718b7200c6185800480571064288402995be01c4575802915aa02043d8803103e62b9c5728d6d10ea207425880a9271a3d9401583370592219c1d88adc81532b9c01881f301022b94258802915aa1ec451c8ad6805701c4575802915aa02043d8803103e62b9c5728d6d10d64cdc434885f00f600ac571812f079e0e3c56e82c71d4502062958aeb00e300c40f9802b15c600a456a823d15bd00c656f802915aa14d457583a10a522b94225941080572b9c015851515ca12c428e81f280572b9c28f8aeb15ae00a456a802b15ca2b7c1d093df0c1e145c0f9402b8a3e2bac0148ad50dee2b7a014c521005600a410b8ae6805314b45728ae7041e2b8c365852d15ca00a40028adf056a0e7c9e840298a6e00a2015c53915d500a60f9852d15ca2b9c2588adf271a0cdc1e04021868e2342002c071010200a4002852b006202a405584ff004231ba014c0a9015600c4002852b005600a40d9802b18c650245fd40218056008400240a9805600c40e580050a5602a45b584fb176502a6018802b039607d405485d9074e183c015803103ea072c0408768815300ac01881cb000a2dac27d83a102de0012018c0050a5633f401880ab01522ebc06b8cef27f6306c002802b0a62060467140d789da0012054c4fb000902062948004806313f4002852b19fa00a460d83a100562ebc03c874b18d603449e780b10a52338a015c0050a5614b40e040298a5a0016002802b03f201c2002c081000a00c45778b010c5e14e45948029005500c6038802b03da0014040803101562c04317948a80db09bc4d64031800a00ac04081cb0dee2ca4a07812e805355f429b8b1a800b00c429c8081039601c401580a9015611cc03680310ea648249c6838f066e00a40028ecd02763a4c5c886d900d607241c584cb04f21172002c0a9015601b401886e700e202040e5802b0162001463140a98062) (q (ReplayFast.packedGroup 6 0x1dc0128b0719261d4c00a838f0a720ed4600802b02e23b6429a80ce802b01dc04b8081014609740128081002a13f45cb4015800a00945838c93097a029c373808f01020ac460080c30d2e0d6c0a0801502fd028e03b80970102028c057835b019606bc333823b00e1032e373808f010200943cb8005160e324c25e874918020f94074812700e6147464740af80ee025c05780a3004a2e5c061c025000a2c1c3a48c1d18e502be03b809704ba0202051c077012e13f4040409780ee009404b802b160e324c64b87530252001429c8c01072e02660b88ed90a6a03c204bc025192e009404b85350a72078c078409780ee04bc0d98025013231cc04b84f11919025e09781b302720d640128129000a025c6498b07097a07dc9aa80e7024217f443680cb01a601ac4558c8b03920454a49887b0dba103410882ed05e2458a04cc077025e00940948005012e324c58381f7067a21ea03bcc91004b028c012809900ee0d7c10f80af29e207d2057c099004a028c057807704c2030c60393cd1026200c10f835f06160eb40d240c3804a227c03bc09900ee028c0b98b9a813301dc27d80990a5a2df204cc07709f600a429580c30326090203bc077013214ac0618b1301462eac658409980ee028c0a4817303ea026429c8c068133028c0a48173161a030c04c8c9b096a02bcb0c881b102e1fdc012807703ea0eec0c980b1267628ac192885318e9026605180770a6a07d203bc0a3029205cc06180770186026409294091756028c0704125818602640518bab0a5a302a04cc1370a5a2bb411e828e80ef02bc5d58b0c804b05ec04c8197004a14ac1ef800515da303433480770386145c3488c04804b05ec04c852b07be00140cb8025030a14ac58980c30eaa0d1c09283d2804b030c3aa817b013214ac1ef8005032e0d1c1e98815111a009433488ed0a52145464c41978a56028c0618b11181632c4a0480e18a52327a04cc0a3013202be654809700410266002817b068e036c05180c30eaa17640fc839d2b56206c438849d161a272c4e384bb0f9e0e9c05786290c5619ac3328099263607d422380b101c201ec01982d50a6a147c265819683f32bb42998c0682f7028c296817b0a7207d60108caa82f714b400280a3018602046548b0d013307d425d809882e706cc01040a3818605cc0fc84b709fa05ecad08875103a028c002839f28f2482401440a384ce028a0bdc0a302e614e404784fd16262e8424d8345067e00141928c7a814705cc2a8807b01460f3c06184b702f62c4c37b8aec82f705cc0fc80c3096e568443a881d0aa201ec05183cf24121bfc1ef879702f62ff419f84fd16f905ee0518797018605cc2a8807b079e4fcc63d833f09fa2e82051c0c302e612dc3aa802b011e04bc051838f15da04a4002851f16160c7c9de88692a96200c16c932a82e705ec0b9826d0a6e326a136c52d02f713e40bd42418a5209020bdc26d053257fc14580c3180e05cc64d81f52772206c3d7817b0a3a328c254829a8533001427c8c0705320a6e27e8b9a85330a2c061817b279a204c401821f06c21d545058c750f2e06960d2802a851f14a4584428b82e62c242948b0c82e705ec1458b0d018612b40b9860f03d60ba2145c17b0186183c0fa84b5281213e46038267000a0e7c480426786c20f020bdc26d018605ec5898cab04ce07d49dc84ff0976206c5d0878f00f229fc2968c0c84db14ac0518b0c84cf0614655417b871e04bc655817b030b14a4650417b871e04bc27f8ba10a5a0e3c0978b1300f2030c25d83df181a02c41c98a6500561e5c0bd41738a5a2bb209bc5151615049640d84b512ed01de06184b503ea01dc60640c3961e0494657852b194e1d5c0618539025e147c604838f194a14d40b98c9c8187049465780c30a723022061ccad024a32bc2958ca7161e04dc25980c2826f0494657852b194e04a40028757068e56ac40d8871161e07d42ad41298a5601ec1dd83fd04ce09840d94125826e30242968ca70dce023c0408125173a1d2c587812918ee1e5c1458004825304945ce874b161e04a419f93c2826f2c3c9e6881b10e204dc4268ca6826f4f3440d83a1161e14a464e84af12ed030e0618c9c824b1b9c27e802109f6329a061c529018614d465740c3994e2c3c29b8125181102662ec8669068e02ba047c0210056023c64b8099071e0e4412e80048133023c64b8caf24122c4a047c0210056030c0478b0f139e274c60484b90ab1023e0158137097a02644d989b718020e6c04793f12a162e5c002886906c6087c2124137960e04dc57640c380561b341368b0f160e030c1ca81850a6e2c22136c021005607dc1368c93072a14dc64e84b3283a552c43a8337103a13f45ce947907820012145d48f265e51e2136c1f700561b3401085510a6e02640678185071e595412ec3612d9102661ca920880430084136402b8056321404c8021051e320204ccc8300563214582852b190212f40d98c7d04c20972015c02b0132321a015c29918fe320c1478c81160a0a2c002836100560f045ff42998132321c5828c83051e320429b8bff27e631f2147c52b190e0a3c2968bfe851f2c146418c7d281214a463f409998fa320c582852b01323202145cc83160a320425e83cb18f909b60408cb084cf04bc04bc0970a72302a04bcc950366025c1c7839d000a) (ReplayFast.packedGroup 6 0x5c1098013030e0b4c12c821b0f8222243e188810f7a212c1aa824306be0d84003850109b6024c16080950136029c26584c9018a050c06040a780260784053942929be111c96092711559029e000927102622aea04dcf45098d02567a296888127018c00b8213120e0b4c00a80070026340cb4484c7005e1b9c29a86771f2616fa011c00700c609941af81ff002e084c009818705a6096410d87c311020d8428080230c9a1624161809b09d2298c39c88bb004d008e031836106be14041aa800704ca027c0098213009207fc00b82590b5a090c00a809300460b0408396150c0250fca7c8581012a333429a816106e249c410780012b02131a04ac75d005e06ac013409385a209cc137869d135a13240288018811f2ccc3f688e10371018e003821300e1017e19582ee800f0a14003805f05fa001412c80170426018c20c841705fe2042031c013008a1db202fc00704b2001c17e80050426004c0c38017120e4b3c3de805f0486018c17d90992376013c946827707c603ec6c291e080c70bf40028243035a084c0098187002e241c96787bd10ba11ac86485b521fe09dc15390ca80bf004c7db82fb2045011622394ff0089001e109800705a616ac03186b700c20bec12889992101011616f9332801309dc7f34007850e001c00482130026061c483821d0f8a20a4a7f804528521ba420b82de808b01142138455020501161098013008a017c20b854480bf0b7c0ce4045ab02074420b92be800f002400282a3002653fc00080071f6e41348818459109e0202003c005001253fc00092710ac2084c0098187120e08743e28785008a0a8c047805f0126084c4838013018e12bc0034093a9fe0004938852b071e0eb41dc8839094a070c0f583d71026200c04980e5263e2d641ba8b368127424c26b909880bf000400282130026061c7cf82df00be213c7f3408fa44a425c81080e5082205440149273045605a2040c2130026061c0404009888e084c0098187120e08743e28829084e111c1098013030e241c10e87bd1106024c230855d099211c4109890700260254047800920f2104c90e409580264a4c912910320420544453928a81270014151800108de14a4039408188d6413407190ca80e710841c780a9075a0ee41dd8073052d011614380450102024611794ff0331020600984150eda111ca7f80be808b004c0229291203e488c8808151114e4a22022c013008a0204a7f8013122e004c00084c70c82106c3568f9f05be16c2040cabb29fe0002022c091042a1efc3b187c111121ef444180130a52011483c8177122e104c07e921c808b111c10985970026011423084c908e2023c004c0810212002407d8e3924f1023e7cf84132031011622382130b2e004c04784c70d5a0112048c01301ae4892023c9591475004e048801300c60014035816704b6029c1428093153200ec35b82f5006610543b68047088e02544e040ad888e49c426586e8813b41348818dd1219502467c182570026084c04e809104f20a14752828d05520432053c2570123004c03180050b5600ac04840a3977e08c423b8262813b095c223809180260014035876d0b5600ea041c0f100ee12945ab8d7f137600fa009c257002501de0b680f0802701dc27d801280ff129407881c3117e1eb401f8b3f0bb22d5a025c71300fe01f4122823513f204f4398873701060274075402f86a61cf4618858b005d004e109830b04b601dc04882d309f20e3c14383ad07720a142ae8213002a09143ef87bd0f9214ac05189131c86423c83f80a7061a50ac565804b0026145400c89510885029e0d18098814750a40f980f100d600ec00084dd06962d44050c4bb1afd02660dc81b1079a2ccc3a386cd007e02b2048c52900ef268412d82d30fbe1f0c440807724e2132c22e800100f6084ca38806b0eda26640d486e8811f111c2074081a09a104c87d407784b6084c03b801505a60c2c4d0884f07820e3c1dd808f09fa00dc06d8149042600e43ef87bd110601eca3884c908e21254223806b285200ec0408461041a024493d86ad24fd023e109830b0776091403b89a1109e023c01b8f83075a0f04169825b0fbe1ef444184c908e21254223806b00ae1474ade9429013200ec10683f116c606c452187ed01221b344ae408f8782084c18583ad00f6096c2d684c92ba61b7c48484490e86023c03d821304b616b435284d104a6026632682d304b61f7c3e188810f7a220c03d821328e2111ca14867508c2028484c841324fd023e12d81ff01b6084c185838f05a61f7c3e187fd099212541f68481011d025e1e480d105c1023e35280131f06111c035851d09de50a40c886870076107c18688330d320d3a040c06b02a60f5c40d88710f1e218c0f64077888e103c14b807b042613dc18589a107820a8c1c783ad077611bc21080a900e74ddc0c1815b13ba04d469d402b888e0c3a012c11d000900863d781c70296126200ac02500e632545838021172e07bc64980150a56325c3a384ed191a176403c83b725e231cc4d28529004a0c9401580150a56325c6498b0701e206f42968c0080e713e400a402189f600560128077002a0e3c5838c930ea601cc01083bd076a300404c802a80e713f40128081192e01dc5838c93097a005404783b318021d4c1c783ad07ca0c7c6478005172e06fc28e80728103)))) (q (q (ReplayFast.packedGroup 6 0x44ca054c0032279029e0019130813f000c8a0409d8006419a04dc0031f3102660018fd0812b000c89240938006450a048c00322c102360018fce8103000c85f40638006430a02ec00320c9016616982ce80a7000c8c74051800645ea027c0031fa9011e001916c808b000c8bb40418006463201ad64701a2011c43f402d90fe08ccb234023805203445f88bf504522f5200dc02917122f4405c8bee801f036c61c8d291aca2d1c68580d10081003612b800f001a006c12580230a6e132c1ff40238aba0ffa00dc27f003600340078023050a009629b802f00a5008e296800c8037006c006c24b00060034011812f004a003c169833704f6005427c8a4512ae24843d386c9259200b449840238496008c001852b009d008e0078025001a092c001827b05a604b41698a4505ba07f403c85d912610036001802304fe1b3c35c80352a8e11fc00640238006011413f8025001e008c027c1570d9d008e001828505a6090c1b281ff04fe012435c850100460512022c27f0006157436740258496000c022800f030e13f427884fb02ca210c1ff810f04f655dc1ac84cb0992120418184470a6a000c06d82d302aa04b449086f1004a05e42ec88c314b226d2022c00306b20d8c13f800f05a613c427d8165006a57e4467870b11ce1ae201ac27f0e12003a017c003088e22da010c3ef13a9003e12b8003000a0d84007824b02021b3a007c00f00060082007cd030006003c010c24b0d9d003e001824b2aee092c0ac82430042000c002830500921574a7f8501099214d41488143002a003c017827a8043000c002824b1f2e50e412182fd0aba53fc264844708c209dc2388851004200d47ed8fc31f563f341f38fc50b6a4c041ee8770806b000c20c912920b645dc85e9171226e08142da804f01120f8ca9740218006418c7eb90c3225e453c05a91848027000c7ec918b082e45d2004c02901a20f245c681df17ea2f045fc8bd51792238c3178747063a0c6c0ea4007805207cc0588b8528222e22001c0070426000c0554007808a001c00980171f7e00d40e880210011011612c804500a2000c1828285006a005c169841918920662022c05105a650a401ac0170026001c81080350006480c109825928e24a3c02c841b008a0a1413c805d2495011600084470026011202cc0170026001c8108259006a084ca3880032406016414282792ce601768ef8369027d016600b8013000e408412c928f006a0144169821328e2087412191b9009e425c20d87bd0f9236a4001920306be0cdc88180f9135649f4901910301f20004182870d04ee075c8ef8d85052a118454593a314a9011610781890f2a11ec02c402180a2000c38b400780a2000c182828500a2001c00183048013004c0229580800f001c12c805105a6005c048805104b2002412182d30426004c0c396850f7a1fa41af8361002e000c8db805d24024a44203827703ce22e4010801523ba075c0ec8293006e018a010c25900a24a440019201048646dc84a82d32d0a1f143c285a106be005c109827703ce00548ee81d7002207143778062801344044cc9052800f00840098017008a0144010800704860b4c1098013030e5a143e088890f8a20a43de87e906be04cc1c782130026061c0018ff31f3e408c7ee8655080e16d4036894b20321184000808d0011008602880070426004c0c38355002e09dc0f388b9075a005438a80210832111ca7f841b00010086028835f03ae090c16996850f8a1e143de87c9105e0d8419b80030832106c000855d006e00846199099237647840088e0d00c65332010c0010aba00dc0eb87e90b42000c04091a120d6465c1738011038a28c4a67836f053e238c3f288710042156c5e840818aba00dc0eb87e90f921684001804f0b6a38340408011012603e417389ab00c6476423094fe8127000c8e582a723fd020683b907105ce0a5414984d2800f0144235824305a6084c00981872d0a1ef40018277000e3edc7d68fb11f5e0f742da89fa800f005c02888b904b20d84049855d006e02b4028835f002e084c0f381d7002a090c12c82d30026061cb4287c50f0a1ef43e4841901024324003904d2196027400880628127004c0f0406d81e224ac0f94063852a134a028c00500a2000c10981ba80ab03c40f981f1167e01e45aa4051800a0964001801304261c22011c3270eba0efc1bd837d058a0cd40c6401181a2035405b400f858201b2005c7210131001e00791008007018c0038003000a0964005400fa19238347db400b8026084c39d86e500aa010a001c00b00c609641aa80170326084c009818705a6086c3e1880f11021f143cc8907000e14dca7f81e12d12131cae4811f01e6003c1b383ab083a000a007c2d10a5a193445d800e8017008c03180170426004c0c382d304b2086c3e188810f7a20bc1aa835f06c213b4005827904d2157c29480110a9e09540088063000e340c00b801301263fac00c81e12d12131c1b3935d13da4bbc54a927925f649f2005c06306aa0d7c0038265013e004c03182130092005c0c382d304361f0444487c311021f142d68907002a001c04a82c3058209bc1c08271135a026c053800b0e720d0c0d5856500a1002e0cf86f3039a002c0ec40a788d6298c0e981a71391026e27680272d12158c124847f035502562958013005e08e2011c0630046) (ReplayFast.packedGroup 6 0x31409a847f0275005e00b825e8033056409388e1024100460048005001a0044032800e80230014006825f0dc60472004c00d00e2000400a80090b9a0e3c03d8285005e003400280110026072c0ff8f9703ba09dc48382470d7e059435282b5028a0a8c277851d0af604d40b8816d0206000c23087250202006400f8051081a031a00cc09901e2026c046804f01160412009d27107ee01540364011848e177c2ee8667056e01940ed80fb020605bc15284ca80130024005c00d00610026002800d04be005c006800504be59dc36f823704ee01ec0a280fb021a0474b6d80ea800b00140068070800b00140e08009006e072c0ee8277050a0e3c122800104b601ac03d80150792003402b800b015e00ec06980ad012a03941ee8599005600f49878089040e17ac52085b5082a0a4c14a8821070a03644ac805b007e358a004c009050a00e43528001000a072c0ff825b1f06003427795e70272160c3268589123e01eca38802f003205ec08481790992161c33a889d1142220c414841307d6011a004c28500721a9413b824504b601ac03d80150792003418686970cce0adc091802f28e21b143a18009015e00ec06980ad0d6e0254072809107ba4c3c10385eb01120fcc3b085b505260a5455f88210f6e0e1432781d48013000412d807b28e20a14017800503ba09dc122806b056a00541e4800d0012074402e809f0196035406b80a7127e022420a8293085a06540b488c5012e2cea004c07b28e200bc151838f0006002400880e301d203e42da819b261900469878e551482208c2b6943101c1000e00180b501e617ac1f9876119e60362004c07b28e200bc00483eb01c603e402285d1018e0a9c06f4009879220ac413879b10021e1c440834f2772206c4098009013a02dc33a856b0c9e1352004c3c9017a00440e3400584ee0a14035807b002a00040068013006a02bc01d80d3015a00140c983f2800b004c0008277050a096c035807b002a003402b92d5015e00ec35b80d3015a03dc0728005005617ac1f98a410bb20d9c06c81130dce0022009c01d00260a1403d800100490076122800104b601ec00683a90e5608fc0dd4013850a00e413b825b00d601ec0068ac506ce0014017947100c213649878821105e004c179809d0ec2024a009c003299a02d2002c07b0009000627e8000800b02bc01d80d30ec202b2000c4fb001a01c413b8285000a091400a825b00d600040068013003a0394092803b082a26740dd813b090204b42de401d8b1a05cc23b81148027057c0b1826b26fa08b411a84e10e621cdc32f80190042132423e80ea800b000400684fb000a17341019527030e005412380ab0a1203b40f2800f0b860034000813b04d60a14017890700c202ac13b838f09e2101400e80590a920ed49e980370cf6029426c8417261e267441284cb08f6222428e81010c26036431795310eee2cfc555400f822e04d2002c00d04be13c49e4811c800300340aa84fd0002096c13b8287001a012c143800104b651c400680ab00fa058c0e084fb0eba07741428277002a0f240a48039005e001400784f10802164c06e82ac801f05e400786ad0026102c0408f1b00a1004e0798f1b018d003e07180631362014a002c03928e2039435b80af012202b407380d3017e046478d4001801a11d40e084fb006e072c06d81dd050a09dc143838f002a052405582a3000a1734123802f0092241c007830d023e04dc39b80a500d2289c0618013091e01cc1e48001015202c4020845d00fe02e2061c02f092a132c23d851d02960d343fc87ff110620a45de80cb0186104c023414b90fa2cfca0888131b3e314469f8d3d1006281a034c0690402040a052c3c90d6e02bc04880ad01ce0254069807f87e60a5455f820b0ec1003e143800509f60a140179527001a07040ee81cb002a04e400e85cd08ea00dc06d838f09e22c5c0a58135020605bc03f84610e4a124c31380a5001e108c5a48c3b1ad234ac5338636814b504459f81b71b39001600680ab08ea07240e084fb0eba0a1413b828704be01240bf8017065600140b085fb0149005e757811c801b005c12c800c80bf27ac1cf839d171d00d61698034805b0b4c016402185a60082002c05f000901ce039800481db0b4c07640a385a60862042c2d30145012e02580048007000c042418585a60cea0bfc225000905ee001889082f3000c1c3417785a61c0a0b9c2d30afd05c6001859c82db000c5264169839e00120b3c2d30de105961fe800482c31f34002415985a6098a0aad6c90009054e16989568297000c204414589ee00120a1c2d3132d05061698a44827f000c308413d90e6001209cd5bd000904de1ab8004826b000caaa413385a62482098c2d3119d04b616995f882530b4c481412785a608c2092c003100d03d616980f482430b4c5df411f827a001208ec0030d7104561699468821f4a5c002410d80061b3a084c0032abd041e00195768207000c1bf41018006214207dc2bf000903e6001913681e7000c85e40f180063f0a074c0032251039e001915481cb000c8ae40e3800645ca070c003227d035e00190c481ab000c8c840d380064162065c00322e9031e0019170818b000c8ac40c38006416a060c0031f9102fe001915a8173000c89640b78006418a05ac003209102c600190c0815f000c8af40ad8006)) (q (ReplayFast.packedGroup 5 0x34000827f049e001412680b3056a0054104839f07320a5c0c5839f056a01e40a080a300122d22002c24d029e02ca001c00104fe04bc11080150446093c11d820904ea0a04141800d0006001c005800f17ae0ce40028bc2801f01e41a28b4c80170ad4000827f0412002c225800f073e0e640c5400f800e002c014806f00ea0054068844b001a000413f8283050209d4104823b049e088c110800303260ad40978033001e0a245e989410f4e50741fc862f2afa175c07f8a3910d24bdc1989341100610ac0ba8719053d003e22582b5000209fc097801528222fbc56785370235002e003800d000209fc141828104ea082411d824f044600541108003056a01e41a28b49168e0026317957d0a6e033a003c00104fe082400a812f000e00240148bd704fa2fca004c3451aca07a45a640078002082413f824d00860bac0068283050209d411d824f044600541108003056a04bc1cf8399052e001c3d3818b1012048c3338084800f000411d828104fe00340be80058d2e06bc1994003825e0934001815b000e010c00280ba800f0504099805f05d61e9c0264003825e09340018007028201e402f4007849a04bc00182b50066106c0028029000e2f445c28bd327e2062a003c029056a1d2ca08814327c65ad45f78729091a001c76d843517c500160a887348007010c1cf814102660e8c0a34001801a01c40048011001609ac0018001001a0a14002800f0026061496a80f5036a1532008c00d00e20024122800104b601ac005826b000600341428005002e4b5407a942b18b5002e0068031001a000c00480110396002c009c0c101ce105c009400b800613b4143800d0002005414280050a56002a008c00d0062096c0358003001a004400bc03b01ca1054009c55d0189004600184ed050e0a1400281cb001214ac00a8001001a002e294807716a20284041400989f2000a002c55d027d000e006807100060024002801500020034142827700f6140401680af01ce006406980ad2a4e0b6c3b081bb06ce53b2001c00b0002072c1428009000a005400680032a4e173403d802f03fe0e3c28082db011e004c09a85c315e2085c09e818e800701ec142802f000a3e5c00081cb03fe070413b8009056a0054006825f023a51c4083810d044e2bc42e480671d5e5b6424a95412db61204087818f05460c34238816b01d6000c36380190022005c08540198182039420c80e6802f11c424a8005050a3e5c0e081cb03ba0e3c0048001056a01ec00a800d0022030c0118c2d003500460a8814d0132026c04b96c4801300340388009000a0054000800d00220064060801702ba039c09884170572) (q (ReplayFast.packedGroup 4 0x29c4536941e80233334116400f800209fc097852b049a00340018403002a08241a3839d2c0a0604629400b8a561b9c0008281050609fc126804300665a2401396730c6a1064264859501fa11c43f79244800f0004126827f001a000c2018015047608240038911001613ec004c0db0266054c004400b868e0ce4b03835d02cd00263d3814100120e8c6b48a7514f20a82004cc3b130225f41504007849e093409540038002093c104827f049a0034003852b000602cc002800900f214b402f40098a560022001c001041219f40078001049a09fc1048003030a5924006823b034250ac00a80d1001603243178281044608841418275091a001c295824f006617645fc8bd502225ae43078087086a10cc229400f8002093413f82090cfa010a005c177069201e46ac804305d60332003c0030002093c104827f049a003415a800b016600140038539001e00441448bd510f62f4a008c44b073a17840778b8c801f0ad403c800f169607ec579400f873a178457e8183156a2bea003c001049a0034003800b856a000c00a8001041209fc0648035030a592451b862f00f2522c5ea895f12c6507ca0883911791000e27c8002801314b40a04003800209fc097824d001a000c003c0b3000e00240148bd709362fca004c15b00f22dd49c68b4c800f) (ReplayFast.packedGroup 2 0x209340068003049e001c27d800502ae245a002c00104fe00341278007000a093400184031222005410481410266126c00440078002093413f800d0006100c00a824f0476082414180070a5604bc06d800b001e00442c68173025218bc08a948b2c5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33715 : (runProg 6 (evenMask 217) (s33715,get4 s33715 0) p33715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h84 h86 h88 h106 h108 h110
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33715 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,Z6822,(R u1 Z4 1)⟩,⟨Z811,Z4407,(R Z7594 u98 98),Z811⟩,⟨(R Z1813 u100 100),(R (R Z5091 u87 87) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2744 113),Z6050,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3774,(R Z6981 u122 122),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4600,(R (R Z7748 u98 98) u105 105),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2010,(R Z5450 u87 87),Z2010,Z2010⟩,⟨(R u63 Z3024 63),Z6199,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3995 u72 72),(R (R Z7134 u74 74) u98 98),(R u1 Z424 1)⟩,⟨(R Z1335 u74 74),(R (R Z4799 u72 72) u87 87),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5587 u96 96),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u110 Z3211 110),(R Z6494 u98 98),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4147 u96 96),(R Z7264 u122 122),(R u79 Z646 79)⟩,⟨Z1491,Z4908,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z5815 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z6667 u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R Z6846 u98 98),(R u65 Z27 65)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4438,(R (R Z7646 u98 98) u105 105),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1871,(R Z5116 u96 96),Z1871,Z1871⟩,⟨(R u86 Z2798 86),Z6091,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,Z7013,(R u65 Z238 65)⟩,⟨Z1155,Z4680,(R Z7784 u105 105),Z1155⟩,⟨(R u36 Z2036 36),(R Z5480 u87 87),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3063 127),Z6246,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4036 u72 72),(R (R Z7172 u74 74) u122 122),(R Z485 u42 42)⟩,⟨Z1361,(R Z4821 u72 72),Z1361,Z1361⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5650 u120 120),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3243 63),(R Z6541 u98 98),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4184,(R Z7322 u98 98),(R Z694 u46 46)⟩,⟨Z1516,(R Z4965 u87 87),Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z5871,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,Z6722,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R (R Z6873 u105 105) u122 122),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),Z4492,(R Z7687 u122 122),(R u84 Z1000 84)⟩,⟨Z1920,Z5159,Z1920,Z1920⟩,⟨Z2871,(R Z6128 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R u86 Z283 86),Z3879,(R Z7046 u74 74),(R u86 Z283 86)⟩,⟨Z1267,Z4714,(R Z7840 u105 105),Z1267⟩,⟨(R (R Z2077 u100 100) u120 120),Z5520,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3116 108),Z6306,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4079 u96 96),Z7200,(R u79 Z555 79)⟩,⟨Z1401,(R (R Z4850 u72 72) u96 96),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5704,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6572,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4348 u87 87),(R Z7369 u122 122),(R u15 Z735 15)⟩,⟨Z1553,Z4989,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z5966,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R (R Z6747 u74 74) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z6910,(R u65 Z118 65)⟩,⟨Z1023,(R Z4536 u96 96),(R Z7717 u122 122),Z1023⟩,⟨(R u110 Z1952 110),(R (R Z5420 u87 87) u96 96),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u113 Z2956 113),(R (R Z6167 u74 74) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z3923,(R Z7109 u74 74),Z354⟩,⟨Z1295,(R Z4742 u72 72),Z1295,Z1295⟩,⟨Z2205,Z5555,Z2205,Z2205⟩,⟨(R u127 Z3165 127),Z6451,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4114,(R Z7237 u122 122),(R u108 Z601 108)⟩,⟨(R u84 Z1435 84),(R Z4882 u72 72),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R Z5747 u96 96) u120 120),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4375,(R (R Z7452 u98 98) u122 122),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5028,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6008 u105 105),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3536,(R Z6778 u122 122),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z6829 u98 98),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4413,(R Z7604 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1819 36),(R (R Z5099 u87 87) u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2755,(R Z6063 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z200 1),Z3813,Z6990,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4610 u120 120),(R (R Z7756 u98 98) u105 105),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2022,(R (R Z5455 u87 87) u96 96),Z2022,Z2022⟩,⟨(R u63 Z3035 63),Z6207,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4002 u72 72),(R (R Z7139 u74 74) u105 105),(R u65 Z449 65)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z4804 u72 72) u87 87),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R Z2316 u46 46),(R Z5603 u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3218,(R Z6510 u105 105),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z657 79),Z4155,Z7275,(R u79 Z657 79)⟩,⟨Z1496,Z4917,Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z5828,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z6703,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z6850 u105 105),(R u65 Z31 65)⟩,⟨Z934,Z4456,Z7653,Z934⟩,⟨Z1892,Z5126,Z1892,Z1892⟩,⟨(R u63 Z2808 63),(R Z6098 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3858,Z7019,Z249⟩,⟨Z1239,Z4688,Z7800,Z1239⟩,⟨Z2040,(R Z5504 u87 87),Z2040,Z2040⟩,⟨Z3080,(R Z6254 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),(R Z4044 u72 72),(R Z7178 u98 98),(R u15 Z518 15)⟩,⟨Z1371,(R Z4825 u72 72),Z1371,Z1371⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z5659 u96 96),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3249 127),(R (R Z6546 u98 98) u105 105),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4316 u87 87),(R Z7343 u98 98),(R u110 Z706 110)⟩,⟨(R Z1524 u22 22),Z4970,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2568 113),Z5942,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,(R Z6730 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3686,(R Z6884 u74 74),(R (R Z87 u74 74) u98 98)⟩,⟨(R u84 Z1004 84),Z4500,(R Z7694 u98 98),(R u84 Z1004 84)⟩,⟨Z1925,Z5164,Z1925,Z1925⟩,⟨(R Z2884 u24 24),(R Z6134 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z295 u72 72),Z3883,(R (R Z7058 u74 74) u98 98),(R Z295 u72 72)⟩,⟨Z1282,(R Z4722 u120 120),Z1282,Z1282⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R Z5529 u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u63 Z3125 63),(R Z6326 u105 105),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z565,Z4087,(R Z7217 u98 98),Z565⟩,⟨Z1410,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5720 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6580 u105 105),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4354 u87 87),Z7412,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5000,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z5986,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,Z6752,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z6921,Z139⟩,⟨(R Z1045 u22 22),(R (R Z4542 u96 96) u120 120),(R Z7732 u122 122),(R Z1045 u22 22)⟩,⟨Z1960,(R Z5427 u87 87),Z1960,Z1960⟩,⟨Z2978,Z6174,Z2978,Z2978⟩⟩,⟨⟨Z375,Z3955,(R (R Z7117 u74 74) u122 122),Z375⟩,⟨Z1299,(R Z4749 u72 72),Z1299,Z1299⟩,⟨(R u108 Z2224 108),(R Z5563 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3182,(R Z6455 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R Z612 u74 74),Z4120,(R Z7247 u122 122),(R Z612 u74 74)⟩,⟨Z1452,(R Z4893 u72 72),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R Z5751 u96 96) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z6627 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R Z4379 u96 96),(R Z7460 u122 122),(R u15 Z760 15)⟩,⟨(R u36 Z1725 36),Z5035,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2706 49),Z6022,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,Z6784,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z6836,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4419,(R Z7633 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1825 36),Z5103,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2775 u22 22),Z6068,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R Z6994 u98 98),(R u1 Z213 1)⟩,⟨(R u86 Z1127 86),Z4618,(R (R Z7767 u98 98) u122 122),(R u86 Z1127 86)⟩,⟨Z2028,(R (R Z5460 u87 87) u96 96),Z2028,Z2028⟩,⟨(R u127 Z3045 127),Z6222,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z470,(R Z4014 u72 72),(R Z7149 u74 74),Z470⟩,⟨Z1344,(R (R Z4811 u72 72) u87 87),Z1344,Z1344⟩,⟨(R u110 Z2330 110),(R Z5607 u96 96),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3232 63),(R Z6531 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4172,Z7290,Z669⟩,⟨Z1501,(R Z4952 u87 87),Z1501,Z1501⟩,⟨(R u113 Z2540 113),Z5853,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,(R Z6708 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,Z6856,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4464,Z7660,(R Z940 u20 20)⟩,⟨Z1899,(R Z5135 u120 120),Z1899,Z1899⟩,⟨(R u63 Z2821 63),(R Z6104 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z262,Z3864,(R Z7035 u122 122),Z262⟩,⟨Z1256,Z4694,Z7815,Z1256⟩,⟨Z2044,(R Z5508 u87 87),Z2044,Z2044⟩,⟨Z3093,Z6260,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z530 15),(R Z4062 u87 87),Z7186,(R u15 Z530 15)⟩,⟨Z1390,(R (R Z4835 u72 72) u120 120),Z1390,Z1390⟩,⟨(R u110 Z2389 110),Z5676,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3253 127),(R Z6559 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4324 u87 87),(R Z7352 u122 122),(R u110 Z717 110)⟩,⟨Z1533,Z4977,Z1533,Z1533⟩,⟨(R u49 Z2595 49),Z5954,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z6735 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R Z6894 u74 74),(R u1 Z92 1)⟩,⟨(R u84 Z1010 84),Z4510,Z7702,(R u84 Z1010 84)⟩,⟨Z1931,(R Z5187 u120 120),Z1931,Z1931⟩,⟨(R u49 Z2917 49),(R Z6143 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3894 u72 72),(R Z7096 u74 74),(R u15 Z308 15)⟩,⟨Z1287,Z4730,Z1287,Z1287⟩,⟨Z2099,(R Z5534 u96 96),Z2099,Z2099⟩,⟨(R u63 Z3140 63),(R Z6347 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,Z4100,(R Z7226 u122 122),Z579⟩,⟨(R Z1418 u20 20),(R Z4870 u72 72),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2454,(R Z5724 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z6594,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4358 u87 87) u120 120),(R Z7433 u122 122),(R u79 Z746 79)⟩,⟨(R Z1627 u24 24),(R Z5008 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u36 Z2653 36),Z5994,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3505,Z6756,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3762,(R Z6936 u98 98),(R u36 Z150 36)⟩,⟨(R u86 Z1058 86),(R Z4547 u96 96),(R Z7738 u98 98),(R u86 Z1058 86)⟩,⟨Z1977,(R Z5431 u87 87),Z1977,Z1977⟩,⟨Z2987,Z6188,Z2987,Z2987⟩⟩,⟨⟨(R Z379 u24 24),Z3971,(R Z7121 u74 74),(R Z379 u24 24)⟩,⟨Z1303,(R Z4756 u72 72),Z1303,Z1303⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5576,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3190,(R Z6470 u105 105),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z621 15),Z4135,(R (R Z7251 u98 98) u105 105),(R u15 Z621 15)⟩,⟨Z1465,(R (R Z4898 u72 72) u120 120),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z5802,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z6646,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z764 15),Z4390,Z7576,(R u15 Z764 15)⟩,⟨(R u36 Z1773 36),Z5052,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2719 49),(R Z6027 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,Z6807,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z6840 u98 98),(R u65 Z23 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4426 u96 96),(R Z7642 u122 122),(R (R Z887 u20 20) u22 22)⟩,⟨(R u36 Z1834 36),Z5111,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2779 u22 22),Z6075,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R (R Z7000 u98 98) u122 122),(R u65 Z227 65)⟩,⟨Z1148,(R Z4638 u120 120),(R Z7776 u105 105),Z1148⟩,⟨Z2032,(R Z5476 u87 87),Z2032,Z2032⟩,⟨(R u127 Z3056 127),(R Z6230 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4028 u72 72),(R Z7156 u74 74),(R Z481 u42 42)⟩,⟨Z1351,(R (R Z4815 u72 72) u96 96),Z1351,Z1351⟩,⟨(R u110 Z2377 110),Z5643,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3237 63),(R Z6536 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,(R Z4178 u120 120),Z7298,Z682⟩,⟨Z1507,(R Z4957 u87 87),Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R Z5863 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z6714,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z6866,(R u1 Z40 1)⟩,⟨(R Z969 u87 87),(R Z4472 u96 96),Z7670,(R Z969 u87 87)⟩,⟨Z1911,(R Z5144 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6118 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3874,(R Z7041 u74 74),(R Z271 u22 22)⟩,⟨Z1261,Z4704,(R Z7821 u105 105),Z1261⟩,⟨(R u36 Z2048 36),Z5513,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3097 u44 44),Z6284,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4072,Z7193,(R u79 Z544 79)⟩,⟨Z1395,(R Z4841 u72 72),Z1395,Z1395⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5684 u120 120),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3258 127),(R Z6564 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4328 u87 87) u96 96),(R Z7360 u98 98),(R u15 Z728 15)⟩,⟨(R u86 Z1543 86),Z4982,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2608 49),(R Z5960 u74 74),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z6739 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z113,Z3719,Z6905,Z113⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4522 u96 96),(R Z7711 u122 122),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1940,(R Z5191 u120 120),Z1940,Z1940⟩,⟨(R u49 Z2927 49),(R Z6159 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3903,(R Z7104 u74 74),(R u15 Z320 15)⟩,⟨Z1291,(R Z4737 u72 72),Z1291,Z1291⟩,⟨(R Z2108 u42 42),(R (R Z5539 u96 96) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3154 127),(R Z6410 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4108,Z7231,(R Z589 u44 44)⟩,⟨(R u84 Z1428 84),(R Z4875 u72 72),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2478 u46 46),(R Z5741 u96 96),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3291 127),Z6604,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4366 u87 87),(R Z7445 u98 98),(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),Z5021,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2664 36),Z6002,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3521,Z6762,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3767,(R Z6972 u98 98),(R u36 Z159 36)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4551 u96 96),(R (R Z7742 u98 98) u105 105),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2002,(R Z5441 u87 87),Z2002,Z2002⟩,⟨(R Z2991 u42 42),(R Z6194 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3980 u72 72),(R (R Z7128 u74 74) u98 98),(R u1 Z414 1)⟩,⟨Z1307,(R Z4764 u72 72),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5583,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3200 u46 46),Z6486,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z632 15),Z4142,Z7258,(R u15 Z632 15)⟩,⟨Z1471,(R (R Z4902 u72 72) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z5811 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z6652 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),Z4402,Z7586,(R u15 Z768 15)⟩,⟨Z1808,Z5056,Z1808,Z1808⟩,⟨(R u113 Z2733 113),Z6034,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3581,(R Z6817 u122 122),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z6826,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4408,(R Z7595 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5093 u87 87),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2745 113),Z6054,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3794,(R Z6982 u98 98),Z194⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4602,(R Z7751 u98 98),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2013,(R (R Z5451 u87 87) u120 120),Z2013,Z2013⟩,⟨(R u63 Z3025 63),Z6200,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3996 u72 72),(R (R Z7135 u74 74) u98 98),(R u1 Z426 1)⟩,⟨(R Z1336 u122 122),(R (R Z4800 u72 72) u87 87),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2295,Z5589,Z2295,Z2295⟩,⟨Z3212,(R Z6495 u98 98),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z647 79),(R Z4148 u96 96),Z7265,(R u79 Z647 79)⟩,⟨Z1492,Z4909,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z5816,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,(R (R Z6670 u105 105) u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R (R Z6847 u98 98) u122 122),(R u65 Z28 65)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4448,(R Z7649 u98 98),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1873,Z5118,Z1873,Z1873⟩,⟨(R u86 Z2799 86),Z6092,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,Z7014,(R u65 Z239 65)⟩,⟨Z1235,(R Z4682 u120 120),Z7794,Z1235⟩,⟨(R u36 Z2037 36),(R Z5499 u87 87),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3068,Z6248,Z3068,Z3068⟩⟩,⟨⟨Z512,(R (R Z4038 u72 72) u120 120),Z7175,Z512⟩,⟨Z1364,(R Z4822 u72 72),Z1364,Z1364⟩,⟨(R u110 Z2382 110),(R Z5651 u120 120),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3244 63),(R Z6542 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4186,Z7332,(R Z695 u46 46)⟩,⟨Z1519,Z4966,Z1519,Z1519⟩,⟨(R u49 Z2549 49),(R Z5872 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z6724,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z6881,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4494,(R Z7688 u98 98),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1922,Z5161,Z1922,Z1922⟩,⟨(R Z2881 u24 24),(R (R Z6130 u74 74) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z290 86),Z3880,(R Z7050 u74 74),(R u86 Z290 86)⟩,⟨Z1268,Z4716,(R Z7852 u122 122),Z1268⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z5521 u96 96),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u108 Z3117 108),(R Z6310 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4080 u96 96),(R Z7201 u122 122),(R u79 Z556 79)⟩,⟨Z1404,(R (R Z4851 u72 72) u96 96),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5706 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z6576,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z736 15),(R Z4350 u87 87),Z7380,(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4990,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z5968,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z6748,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z6914,(R u65 Z127 65)⟩,⟨Z1037,(R Z4538 u96 96),(R Z7720 u105 105),Z1037⟩,⟨Z1954,(R Z5422 u87 87),Z1954,Z1954⟩,⟨Z2966,(R (R Z6168 u74 74) u122 122),Z2966,Z2966⟩⟩,⟨⟨Z364,(R Z3931 u96 96),(R Z7111 u74 74),Z364⟩,⟨Z1296,(R Z4746 u72 72),Z1296,Z1296⟩,⟨(R Z2211 u44 44),(R Z5556 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3166 127),Z6452,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4115,(R Z7238 u98 98),(R u108 Z609 108)⟩,⟨(R u84 Z1440 84),(R Z4889 u72 72),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2497 108),(R Z5748 u96 96),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3320,Z6622,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),Z4376,Z7454,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5032,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6018,Z2700,Z2700⟩,⟨Z3540,Z6781,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,Z6830,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4415,Z7615,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1821 36),(R Z5100 u87 87),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2761,(R Z6064 u98 98),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R Z6991 u122 122),(R u1 Z201 1)⟩,⟨(R u86 Z1119 86),(R Z4611 u120 120),(R (R Z7757 u98 98) u105 105),(R u86 Z1119 86)⟩,⟨Z2024,(R (R Z5456 u87 87) u96 96),Z2024,Z2024⟩,⟨(R u63 Z3036 63),Z6208,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z4004 u72 72),(R Z7142 u74 74),(R (R Z455 u74 74) u105 105)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z4808 u72 72) u87 87),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R Z2318 u46 46),(R Z5604 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3219 110),Z6522,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z658 79),Z4158,Z7276,(R u79 Z658 79)⟩,⟨Z1497,(R Z4918 u120 120),Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z5832 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,Z6704,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z6853,(R u65 Z32 65)⟩,⟨Z935,(R Z4458 u120 120),Z7657,Z935⟩,⟨Z1893,(R Z5127 u96 96),Z1893,Z1893⟩,⟨(R u63 Z2811 63),(R Z6099 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z251,Z3860,Z7020,Z251⟩,⟨Z1245,Z4690,Z7801,Z1245⟩,⟨(R u36 Z2041 36),(R Z5505 u87 87),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3084,(R Z6255 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z519 15),(R Z4046 u72 72),Z7179,(R u15 Z519 15)⟩,⟨Z1382,(R (R Z4827 u72 72) u96 96),Z1382,Z1382⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z5660 u96 96) u120 120),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3250 127),(R (R Z6547 u98 98) u105 105),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4318 u87 87),Z7346,(R u110 Z707 110)⟩,⟨(R Z1525 u22 22),Z4971,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2571 113),Z5943,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3454,(R Z6731 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R Z6889 u74 74),Z88⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4502 u120 120),(R Z7695 u98 98),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1927,Z5168,Z1927,Z1927⟩,⟨(R Z2885 u24 24),(R Z6136 u74 74),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z300,Z3884,(R (R Z7072 u74 74) u98 98),Z300⟩,⟨Z1283,(R Z4724 u120 120),Z1283,Z1283⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z5530,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u63 Z3127 63),Z6338,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,Z4088,Z7218,Z567⟩,⟨Z1413,(R (R Z4857 u72 72) u96 96),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5721 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z6590,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4355 u87 87),(R Z7413 u98 98),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5001,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R Z5990 u98 98),Z2645,Z2645⟩,⟨Z3500,Z6753,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R Z6922 u98 98),Z141⟩,⟨(R Z1046 u22 22),(R (R Z4544 u96 96) u120 120),(R Z7733 u98 98),(R Z1046 u22 22)⟩,⟨(R u110 Z1964 110),(R (R Z5428 u87 87) u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2980,Z6182,Z2980,Z2980⟩⟩,⟨⟨(R Z376 u24 24),(R Z3963 u120 120),(R (R Z7118 u74 74) u98 98),(R Z376 u24 24)⟩,⟨Z1300,(R Z4750 u72 72),Z1300,Z1300⟩,⟨(R Z2241 u105 105),Z5564,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3184,(R Z6456 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z618,(R Z4130 u87 87),(R Z7248 u98 98),Z618⟩,⟨Z1455,(R Z4894 u72 72),Z1455,Z1455⟩,⟨(R u49 Z2511 49),(R Z5752 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z6631 u105 105),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),(R Z4380 u96 96),Z7471,(R u15 Z761 15)⟩,⟨(R Z1737 u42 42),Z5047,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2707 49),Z6023,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,Z6786,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z6837,(R u65 Z20 65)⟩,⟨Z864,Z4420,Z7634,Z864⟩,⟨(R u36 Z1828 36),(R Z5104 u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2776 u22 22),Z6070,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R (R Z6995 u98 98) u105 105),(R u65 Z221 65)⟩,⟨Z1141,Z4630,(R (R Z7768 u98 98) u122 122),Z1141⟩,⟨Z2029,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z6224,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,(R Z4018 u72 72),(R Z7150 u74 74),Z471⟩,⟨Z1345,(R (R Z4812 u72 72) u87 87),Z1345,Z1345⟩,⟨(R Z2347 u105 105),Z5621,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u63 Z3233 63),(R Z6532 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4173,(R Z7291 u122 122),Z671⟩,⟨Z1503,(R Z4953 u87 87),Z1503,Z1503⟩,⟨Z2541,(R Z5854 u120 120),Z2541,Z2541⟩,⟨Z3403,(R Z6710 u122 122),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3660,Z6860,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z4466,Z7665,(R Z941 u20 20)⟩,⟨Z1900,Z5136,Z1900,Z1900⟩,⟨(R u63 Z2824 63),(R Z6106 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,(R Z7036 u122 122),(R Z268 u22 22)⟩,⟨Z1257,Z4696,(R Z7816 u122 122),Z1257⟩,⟨Z2045,Z5509,Z2045,Z2045⟩,⟨(R Z3094 u44 44),Z6262,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4064 u87 87),Z7190,(R u15 Z531 15)⟩,⟨Z1392,(R Z4836 u72 72),Z1392,Z1392⟩,⟨(R u110 Z2390 110),(R Z5677 u120 120),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3254 127),(R Z6560 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4325 u87 87) u96 96),(R Z7355 u98 98),(R Z718 u74 74)⟩,⟨(R u86 Z1534 86),Z4978,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),Z5955,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z6736 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R Z6898 u74 74),(R u1 Z100 1)⟩,⟨(R u84 Z1011 84),(R Z4518 u96 96),Z7705,(R u84 Z1011 84)⟩,⟨Z1934,Z5188,Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R Z6144 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3895 u72 72),(R (R Z7097 u74 74) u98 98),(R u15 Z309 15)⟩,⟨Z1288,Z4732,Z1288,Z1288⟩,⟨(R Z2104 u42 42),(R Z5536 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3151 127),Z6402,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z582,Z4102,Z7227,Z582⟩,⟨(R Z1420 u20 20),(R Z4872 u72 72),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R Z2475 u44 44) u46 46),(R (R Z5729 u96 96) u120 120),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u63 Z3272 63),Z6595,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4359 u87 87) u120 120),Z7437,(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R (R Z5009 u96 96) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2655 36),Z5996,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3506,Z6757,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3763,Z6959,Z152⟩,⟨(R Z1075 u87 87),(R Z4548 u96 96),(R Z7739 u98 98),(R Z1075 u87 87)⟩,⟨Z1989,(R (R Z5432 u87 87) u96 96),Z1989,Z1989⟩,⟨(R Z2988 u42 42),Z6190,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z406,(R Z3974 u72 72),(R Z7125 u74 74),Z406⟩,⟨Z1304,(R (R Z4757 u72 72) u96 96),Z1304,Z1304⟩,⟨(R u108 Z2274 108),Z5579,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3195,Z6482,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4136,(R Z7254 u98 98),(R u15 Z622 15)⟩,⟨Z1467,(R Z4899 u72 72),Z1467,Z1467⟩,⟨(R u49 Z2519 49),Z5803,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3335,Z6647,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z765 15),Z4392,(R Z7577 u122 122),(R u15 Z765 15)⟩,⟨Z1783,Z5053,Z1783,Z1783⟩,⟨(R u113 Z2727 113),(R Z6028 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,(R Z6808 u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z6841 u98 98),(R u65 Z24 65)⟩,⟨(R Z888 u20 20),(R Z4428 u96 96),(R Z7643 u98 98),(R Z888 u20 20)⟩,⟨(R u36 Z1837 36),(R Z5112 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u86 Z2788 86),(R Z6078 u105 105),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,Z7002,(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),Z4646,Z7779,(R Z1151 u24 24)⟩,⟨Z2033,(R Z5477 u87 87),Z2033,Z2033⟩,⟨(R u127 Z3057 127),(R Z6231 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4030 u72 72),(R (R Z7157 u74 74) u122 122),(R Z482 u42 42)⟩,⟨Z1355,(R Z4817 u72 72),Z1355,Z1355⟩,⟨(R u110 Z2378 110),Z5645,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3238 63),(R Z6538 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z683,Z4181,Z7300,Z683⟩,⟨Z1510,(R Z4962 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z5864,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z6719,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z6867,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4478,Z7671,(R u88 (R u84 Z997 84) 88)⟩,⟨Z1912,(R (R Z5145 u96 96) u120 120),Z1912,Z1912⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6122 u74 74),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z272 u22 22),Z3875,(R Z7042 u74 74),(R Z272 u22 22)⟩,⟨Z1262,Z4706,Z7830,Z1262⟩,⟨(R u36 Z2049 36),Z5517,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u108 Z3105 108),Z6286,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4076,Z7194,(R u79 Z545 79)⟩,⟨Z1397,(R Z4845 u72 72),Z1397,Z1397⟩,⟨(R u110 Z2394 110),Z5698,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3259 127),(R (R Z6566 u98 98) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4334 u87 87),(R (R Z7361 u98 98) u122 122),(R u15 Z731 15)⟩,⟨(R u86 Z1544 86),Z4986,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2609 49),Z5962,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,(R Z6741 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z6907 u98 98),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4530 u96 96),(R Z7712 u105 105),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1943,Z5192,Z1943,Z1943⟩,⟨(R u49 Z2929 49),(R Z6160 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3915 u87 87),(R (R Z7106 u74 74) u122 122),(R u79 Z341 79)⟩,⟨Z1292,(R Z4738 u72 72),Z1292,Z1292⟩,⟨Z2189,(R Z5540 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z6426 u105 105),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4110 u120 120),(R Z7232 u105 105),(R Z590 u44 44)⟩,⟨(R u84 Z1429 84),(R Z4877 u72 72),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2479 u44 44),(R Z5743 u96 96),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),(R Z6607 u105 105),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4370,(R Z7446 u98 98),(R u79 Z751 79)⟩,⟨Z1659,Z5025,Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6004,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3522,(R Z6763 u122 122),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3769,Z6974,(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4552 u96 96),(R Z7745 u98 98),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2004,(R Z5442 u87 87),Z2004,Z2004⟩,⟨Z3018,(R Z6195 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3990 u72 72) u87 87),(R (R Z7129 u74 74) u98 98),(R u1 Z415 1)⟩,⟨Z1308,(R (R Z4765 u72 72) u120 120),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5584 u120 120),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3201 u46 46),(R Z6490 u122 122),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z633 15),Z4144,(R Z7259 u105 105),(R u15 Z633 15)⟩,⟨Z1479,(R Z4903 u72 72),Z1479,Z1479⟩,⟨(R u113 Z2527 113),Z5812,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z6662 u105 105),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z785 79),Z4404,(R Z7587 u122 122),(R u79 Z785 79)⟩,⟨Z1809,(R Z5088 u87 87),Z1809,Z1809⟩,⟨(R u113 Z2738 113),Z6035,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3582,Z6818,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z6827,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4410 u120 120),(R (R Z7596 u98 98) u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5097 u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2750,Z6058,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3810,Z6985,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4606,(R Z7752 u98 98),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2015,(R Z5452 u87 87),Z2015,Z2015⟩,⟨(R u63 Z3030 63),Z6202,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z429,(R Z3998 u72 72),(R (R (R Z7136 u74 74) u98 98) u122 122),Z429⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z4801 u72 72) u87 87),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2312,Z5596,Z2312,Z2312⟩,⟨(R u110 Z3213 110),Z6506,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z648 79),Z4153,Z7269,(R u79 Z648 79)⟩,⟨Z1494,(R Z4910 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z5824,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R (R Z6671 u105 105) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z6848,(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z4450,(R Z7650 u98 98),(R u84 Z905 84)⟩,⟨Z1879,(R Z5124 u120 120),Z1879,Z1879⟩,⟨(R Z2800 u120 120),Z6094,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z244,Z3854,(R Z7015 u122 122),Z244⟩,⟨Z1236,(R Z4684 u120 120),(R Z7795 u122 122),Z1236⟩,⟨Z2038,(R (R Z5500 u87 87) u120 120),Z2038,Z2038⟩,⟨Z3071,Z6250,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4040 u72 72) u120 120),Z7176,(R u15 Z513 15)⟩,⟨Z1366,(R (R Z4823 u72 72) u120 120),Z1366,Z1366⟩,⟨(R u110 Z2383 110),Z5652,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3247 63),(R Z6543 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4188,(R Z7333 u98 98),(R Z696 u46 46)⟩,⟨(R Z1521 u22 22),Z4967,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2550 49),Z5879,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3439,Z6728,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R Z6882 u122 122),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4496,(R Z7689 u98 98),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1923,(R Z5162 u120 120),Z1923,Z1923⟩,⟨(R Z2882 u24 24),(R (R Z6131 u74 74) u98 98),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u86 Z292 86),Z3881,(R Z7051 u74 74),(R u86 Z292 86)⟩,⟨Z1273,Z4718,Z1273,Z1273⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z5523,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R Z3119 u122 122),(R Z6311 u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4085,Z7215,(R u79 Z557 79)⟩,⟨Z1406,(R (R Z4854 u72 72) u96 96),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5707,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6578 u105 105),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4352 u87 87),Z7381,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4991 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z5970,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z6749,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z6915,(R u65 Z129 65)⟩,⟨Z1038,(R Z4540 u96 96),Z7730,Z1038⟩,⟨(R u110 Z1958 110),(R Z5423 u87 87),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2969,Z6170,Z2969,Z2969⟩⟩,⟨⟨Z366,Z3939,(R Z7115 u74 74),Z366⟩,⟨Z1297,(R Z4747 u72 72),Z1297,Z1297⟩,⟨(R Z2214 u44 44),Z5557,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,(R Z6453 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u108 Z610 108),Z4116,Z7241,(R u108 Z610 108)⟩,⟨(R Z1443 u96 96),(R Z4890 u72 72),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 Z2499 108),(R Z5749 u96 96),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3321,Z6623,Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4377 u96 96),(R Z7455 u105 105),Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5033 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6019,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,Z6782,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,Z6831,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4417,(R Z7617 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1822 36),(R Z5101 u87 87),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2764,Z6066,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z207 1),Z3823,(R Z6992 u98 98),(R u1 Z207 1)⟩,⟨(R u86 Z1120 86),Z4614,(R (R (R Z7758 u98 98) u105 105) u122 122),(R u86 Z1120 86)⟩,⟨Z2025,(R (R Z5458 u87 87) u96 96),Z2025,Z2025⟩,⟨(R u63 Z3037 63),(R Z6210 u105 105),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z460,(R (R Z4006 u72 72) u96 96),(R (R Z7144 u74 74) u122 122),Z460⟩,⟨Z1341,(R (R Z4809 u72 72) u87 87),Z1341,Z1341⟩,⟨(R Z2319 u46 46),(R (R Z5605 u96 96) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3223 110),Z6524,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R Z7277 u122 122),(R u79 Z659 79)⟩,⟨Z1499,Z4919,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z5834,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R Z6706 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z6854,(R u65 Z34 65)⟩,⟨Z936,(R Z4460 u120 120),Z7658,Z936⟩,⟨Z1894,Z5129,Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z6102 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z258,Z3861,(R Z7021 u122 122),Z258⟩,⟨Z1247,Z4692,(R Z7802 u122 122),Z1247⟩,⟨(R u36 Z2042 36),(R (R Z5506 u87 87) u120 120),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3086,(R Z6256 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),(R Z4048 u72 72),Z7181,(R u15 Z524 15)⟩,⟨Z1388,(R Z4829 u72 72),Z1388,Z1388⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5661 u96 96),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3251 127),(R (R Z6548 u98 98) u105 105),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4320 u87 87),Z7350,(R u110 Z712 110)⟩,⟨(R u86 Z1531 86),Z4975,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2593 u98 98) u122 122),Z5947,(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3455,(R Z6732 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3699,(R (R Z6891 u74 74) u98 98),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4506,(R (R Z7696 u98 98) u122 122),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1928,(R Z5169 u120 120),Z1928,Z1928⟩,⟨Z2912,(R Z6138 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R (R Z7081 u74 74) u122 122),(R u15 Z302 15)⟩,⟨Z1285,(R Z4726 u120 120),Z1285,Z1285⟩,⟨Z2095,Z5531,Z2095,Z2095⟩,⟨(R u63 Z3128 63),Z6340,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z568,Z4092,Z7220,Z568⟩,⟨(R Z1415 u20 20),(R (R Z4858 u72 72) u96 96),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5722 u96 96) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z6591,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4356 u87 87),Z7423,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5003 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R Z5991 u98 98),Z2647,Z2647⟩,⟨Z3501,(R Z6754 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z6925,Z146⟩,⟨(R Z1048 u22 22),(R Z4545 u96 96),(R Z7734 u98 98),(R Z1048 u22 22)⟩,⟨(R u110 Z1965 110),(R Z5429 u87 87),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2983,Z6185,Z2983,Z2983⟩⟩,⟨⟨(R Z377 u24 24),Z3966,(R Z7119 u74 74),(R Z377 u24 24)⟩,⟨Z1301,(R (R Z4753 u72 72) u87 87),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5573,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3186,Z6460,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z619 15),Z4133,(R Z7249 u98 98),(R u15 Z619 15)⟩,⟨Z1456,(R (R Z4895 u72 72) u120 120),Z1456,Z1456⟩,⟨(R u49 Z2514 49),Z5792,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z6632 u105 105),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),Z4386,Z7567,(R u15 Z762 15)⟩,⟨Z1765,Z5050,Z1765,Z1765⟩,⟨(R u49 Z2713 49),Z6024,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3557,Z6790,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z6838 u122 122),(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4422,Z7636,(R (R Z885 u20 20) u22 22)⟩,⟨(R u36 Z1830 36),Z5106,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2777 u22 22),Z6071,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R Z6998 u98 98),(R u65 Z225 65)⟩,⟨Z1142,Z4634,Z7769,Z1142⟩,⟨Z2030,(R (R Z5462 u87 87) u96 96),Z2030,Z2030⟩,⟨(R u127 Z3050 127),Z6226,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z476,(R Z4020 u72 72),(R (R Z7151 u74 74) u122 122),Z476⟩,⟨Z1349,(R Z4813 u72 72),Z1349,Z1349⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z5622 u120 120),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3234 63),(R Z6534 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z676,Z4174,(R Z7292 u122 122),Z676⟩,⟨Z1504,(R Z4954 u87 87),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R Z5857 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z6711 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z6861,(R u1 Z38 1)⟩,⟨(R u84 Z951 84),Z4468,(R Z7666 u122 122),(R u84 Z951 84)⟩,⟨Z1901,Z5137,Z1901,Z1901⟩,⟨(R u63 Z2826 63),(R Z6108 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z269,Z3868,(R Z7038 u74 74),Z269⟩,⟨Z1259,(R Z4698 u120 120),(R Z7817 u122 122),Z1259⟩,⟨Z2046,(R Z5510 u96 96),Z2046,Z2046⟩,⟨(R Z3095 u44 44),(R Z6270 u105 105),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4068,Z7191,(R u79 Z539 79)⟩,⟨Z1393,(R (R Z4838 u72 72) u96 96),Z1393,Z1393⟩,⟨(R u110 (R u106 Z2391 106) 110),Z5678,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3256 127),(R Z6562 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4326 u87 87) u96 96),(R (R Z7356 u98 98) u105 105),(R u15 Z726 15)⟩,⟨(R u86 Z1535 86),Z4979,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),Z5956,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R Z6737 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,(R Z6899 u74 74),(R u1 Z102 1)⟩,⟨(R u84 Z1012 84),(R Z4519 u96 96),Z7709,(R u84 Z1012 84)⟩,⟨Z1936,Z5189,Z1936,Z1936⟩,⟨(R u49 Z2921 49),(R (R Z6146 u74 74) u105 105),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3898,(R Z7098 u74 74),(R u15 Z314 15)⟩,⟨Z1289,(R Z4733 u72 72),Z1289,Z1289⟩,⟨(R Z2105 u42 42),(R Z5537 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3152 127),Z6406,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4104,(R Z7228 u98 98),(R Z587 u44 44)⟩,⟨(R u84 Z1422 84),(R (R Z4873 u72 72) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5739 u96 96),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u63 Z3273 63),(R Z6599 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4362 u87 87),(R Z7443 u122 122),(R u79 Z748 79)⟩,⟨Z1629,(R Z5010 u96 96),Z1629,Z1629⟩,⟨Z2658,Z5998,Z2658,Z2658⟩,⟨Z3517,(R Z6758 u105 105),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3764,Z6960,(R u36 Z154 36)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4549 u96 96),(R (R Z7740 u98 98) u122 122),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z1990,(R Z5439 u87 87),Z1990,Z1990⟩,⟨(R Z2989 u42 42),Z6191,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3976 u72 72),(R Z7126 u74 74),(R u1 Z408 1)⟩,⟨Z1305,(R Z4759 u72 72),Z1305,Z1305⟩,⟨(R u108 Z2275 108),(R Z5581 u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3198 u46 46),Z6483,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z630 15),Z4138,(R Z7255 u98 98),(R u15 Z630 15)⟩,⟨Z1469,(R Z4900 u72 72),Z1469,Z1469⟩,⟨(R u49 Z2524 49),(R Z5804 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,(R Z6650 u122 122),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z766 15),Z4398,Z7581,(R u15 Z766 15)⟩,⟨Z1785,(R Z5054 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2731 113),(R Z6030 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,Z6811,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z6842 u98 98) u105 105),(R u65 Z25 65)⟩,⟨(R Z889 u22 22),Z4434,(R Z7644 u98 98),(R Z889 u22 22)⟩,⟨(R (R u36 Z1839 36) u44 44),Z5113,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u86 Z2789 86),(R Z6079 u105 105),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7006,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4674,Z7780,(R Z1153 u24 24)⟩,⟨Z2034,(R (R Z5478 u87 87) u120 120),Z2034,Z2034⟩,⟨(R u127 Z3061 127),(R Z6232 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4032 u72 72),(R Z7170 u74 74),(R Z483 u42 42)⟩,⟨Z1356,(R Z4818 u72 72),Z1356,Z1356⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5647 u120 120),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3241 63),(R Z6539 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,Z4182,Z7320,Z688⟩,⟨Z1512,(R (R Z4963 u87 87) u120 120),Z1512,Z1512⟩,⟨(R u49 Z2546 49),(R Z5869 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z6720,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z6868 u122 122),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z4482,(R Z7672 u122 122),(R u84 Z998 84)⟩,⟨Z1918,(R Z5146 u96 96),Z1918,Z1918⟩,⟨Z2860,(R Z6124 u74 74),Z2860,Z2860⟩⟩,⟨⟨(R Z273 u22 22),Z3876,(R (R Z7043 u74 74) u98 98),(R Z273 u22 22)⟩,⟨Z1264,(R Z4710 u120 120),(R Z7831 u122 122),Z1264⟩,⟨Z2050,(R Z5518 u120 120),Z2050,Z2050⟩,⟨(R u108 Z3107 108),(R Z6290 u122 122),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4077 u96 96),Z7195,(R u79 Z550 79)⟩,⟨Z1398,(R (R Z4846 u72 72) u120 120),Z1398,Z1398⟩,⟨(R u110 Z2398 110),(R Z5699 u120 120),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u127 Z3260 127),(R (R Z6567 u98 98) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4340 u87 87),Z7363,(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),Z4987,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),Z5963,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z6745 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z6908,(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R Z4532 u96 96),Z7715,(R u84 Z1016 84)⟩,⟨(R Z1945 u46 46),(R Z5418 u87 87),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2932 49),(R Z6162 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3918,(R Z7107 u74 74),(R u79 Z344 79)⟩,⟨Z1293,(R Z4739 u72 72),Z1293,Z1293⟩,⟨Z2203,(R Z5541 u96 96),Z2203,Z2203⟩,⟨(R u127 Z3163 127),(R Z6446 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4112 u120 120),Z7235,(R Z591 u44 44)⟩,⟨Z1430,(R Z4879 u72 72),Z1430,Z1430⟩,⟨(R u110 (R u108 Z2491 108) 110),(R (R Z5744 u96 96) u120 120),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6618,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z752 79),Z4372,(R Z7450 u98 98),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5026 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2682 84),(R Z6006 u105 105),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3524,(R Z6769 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3771,Z6975,(R u84 Z175 84)⟩,⟨(R u86 Z1107 86),Z4590,(R Z7746 u98 98),(R u86 Z1107 86)⟩,⟨Z2007,(R (R Z5443 u87 87) u96 96),Z2007,Z2007⟩,⟨(R u63 Z3019 63),(R Z6196 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3992 u72 72) u87 87),(R (R Z7130 u74 74) u98 98),(R u1 Z420 1)⟩,⟨Z1315,(R Z4766 u72 72),Z1315,Z1315⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5585 u120 120),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3202 u46 46),(R Z6491 u122 122),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4145 u96 96),Z7262,(R u15 Z634 15)⟩,⟨Z1480,(R Z4906 u87 87),Z1480,Z1480⟩,⟨(R u113 Z2528 113),Z5813,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z6663 u105 105),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z791 79),Z4405,(R Z7590 u98 98),(R u79 Z791 79)⟩,⟨Z1810,(R Z5089 u87 87),Z1810,Z1810⟩,⟨(R u113 Z2739 113),Z6038,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,(R Z6819 u98 98),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R Z6828 u122 122),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4412 u120 120),Z7598,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5098 u87 87),Z1817,Z1817⟩,⟨Z2753,(R Z6062 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3811,Z6989,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4608,(R (R Z7753 u98 98) u122 122),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2016,(R Z5453 u87 87),Z2016,Z2016⟩,⟨(R u63 Z3031 63),Z6206,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4000 u72 72),(R Z7138 u74 74),(R u65 Z446 65)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2313,(R Z5599 u96 96),Z2313,Z2313⟩,⟨(R u110 Z3217 110),Z6507,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z656 79),Z4154,(R Z7272 u105 105),(R u79 Z656 79)⟩,⟨Z1495,Z4912,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R Z5825 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,Z6702,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z6849,(R u65 Z30 65)⟩,⟨Z917,Z4452,(R (R Z7651 u98 98) u122 122),Z917⟩,⟨Z1891,Z5125,Z1891,Z1891⟩,⟨Z2806,Z6095,Z2806,Z2806⟩⟩,⟨⟨Z247,Z3857,(R Z7016 u105 105),Z247⟩,⟨Z1238,Z4686,(R Z7796 u122 122),Z1238⟩,⟨Z2039,(R (R Z5503 u87 87) u120 120),Z2039,Z2039⟩,⟨Z3075,Z6251,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z517 15),(R Z4042 u72 72),Z7177,(R u15 Z517 15)⟩,⟨Z1370,(R Z4824 u72 72),Z1370,Z1370⟩,⟨(R u110 Z2384 110),(R Z5654 u96 96),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3248 127),(R Z6544 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4314 u87 87),(R Z7342 u122 122),(R Z697 u46 46)⟩,⟨(R Z1522 u22 22),(R Z4968 u96 96),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2551 49),(R Z5915 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z6729,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R Z6883 u122 122),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4498,(R Z7690 u98 98),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1924,Z5163,Z1924,Z1924⟩,⟨(R Z2883 u24 24),(R (R Z6132 u74 74) u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u86 Z293 86),Z3882,(R (R Z7052 u74 74) u122 122),(R u86 Z293 86)⟩,⟨Z1274,Z4720,Z1274,Z1274⟩,⟨(R (R Z2080 u72 72) u120 120),Z5528,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3124,(R Z6312 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z562,Z4086,Z7216,Z562⟩,⟨Z1407,(R (R Z4855 u72 72) u96 96),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5719 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6579 u105 105),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4353 u87 87),Z7411,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4993,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z5984,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z6751,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z6916 u122 122),(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),(R (R Z4541 u96 96) u120 120),(R Z7731 u122 122),(R Z1044 u22 22)⟩,⟨(R u110 Z1959 110),(R Z5425 u87 87),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2976,Z6172,Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),Z3943,(R Z7116 u74 74),(R Z374 u24 24)⟩,⟨Z1298,(R (R Z4748 u72 72) u120 120),Z1298,Z1298⟩,⟨(R u108 Z2223 108),Z5558,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3177,(R Z6454 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z611 108),Z4118,Z7245,(R u108 Z611 108)⟩,⟨Z1447,(R (R Z4891 u72 72) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R Z5750 u96 96) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z6626 u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z759 15),(R Z4378 u96 96),Z7458,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5034,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),Z6020,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R Z6783 u98 98),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,Z6832,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4418,(R Z7631 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1824 36),Z5102,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2767,Z6067,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z211 1),Z3826,(R Z6993 u98 98),(R u1 Z211 1)⟩,⟨(R u86 Z1122 86),Z4616,(R Z7766 u98 98),(R u86 Z1122 86)⟩,⟨Z2027,(R (R Z5459 u87 87) u96 96),Z2027,Z2027⟩,⟨Z3042,(R Z6211 u105 105),Z3042,Z3042⟩⟩,⟨⟨Z465,(R (R Z4008 u72 72) u96 96),(R Z7145 u74 74),Z465⟩,⟨Z1343,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1343,Z1343⟩,⟨(R u110 Z2329 110),(R Z5606 u96 96),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3225 u122 122),(R Z6530 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4170,(R Z7280 u105 105),(R u79 Z660 79)⟩,⟨Z1500,Z4920,Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R Z5836 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z6707 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z6855 u122 122),Z35⟩,⟨Z937,Z4462,(R Z7659 u122 122),Z937⟩,⟨Z1896,Z5134,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z6103 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z260,Z3863,Z7034,Z260⟩,⟨Z1248,Z4693,(R Z7805 u105 105),Z1248⟩,⟨(R u36 Z2043 36),(R (R Z5507 u87 87) u120 120),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z3092 u44 44),Z6258,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z529 15),Z4052,Z7185,(R u15 Z529 15)⟩,⟨Z1389,(R Z4834 u72 72),Z1389,Z1389⟩,⟨(R u110 Z2388 110),(R Z5662 u96 96),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3252 127),(R Z6558 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4322 u87 87),Z7351,(R u110 Z713 110)⟩,⟨Z1532,(R Z4976 u120 120),Z1532,Z1532⟩,⟨Z2594,(R Z5951 u122 122),Z2594,Z2594⟩,⟨Z3456,(R Z6733 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R Z6893 u74 74),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4508,Z7698,(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1930,Z5179,Z1930,Z1930⟩,⟨(R u49 Z2914 49),(R Z6142 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R Z7095 u74 74),(R u15 Z305 15)⟩,⟨Z1286,(R Z4728 u120 120),Z1286,Z1286⟩,⟨Z2096,(R Z5533 u96 96),Z2096,Z2096⟩,⟨(R u63 Z3137 63),(R Z6346 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z573,Z4098,Z7224,Z573⟩,⟨(R Z1416 u20 20),(R Z4868 u72 72),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5723 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z6592,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4357 u87 87) u120 120),(R Z7424 u98 98),(R u79 Z745 79)⟩,⟨Z1619,(R Z5007 u96 96),Z1619,Z1619⟩,⟨Z2652,(R Z5992 u98 98),Z2652,Z2652⟩,⟨Z3503,Z6755,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3761,Z6930,(R u36 Z148 36)⟩,⟨(R u86 Z1057 86),(R Z4546 u96 96),(R (R Z7735 u98 98) u105 105),(R u86 Z1057 86)⟩,⟨(R Z1973 u98 98),(R Z5430 u87 87),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2986 u42 42),Z6186,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z378 u24 24),Z3967,(R Z7120 u74 74),(R Z378 u24 24)⟩,⟨Z1302,(R Z4754 u72 72),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5574 u120 120),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3188,Z6466,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z620 15),Z4134,(R Z7250 u98 98),(R u15 Z620 15)⟩,⟨Z1464,(R Z4896 u72 72),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z5793 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z6644,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z763 15),Z4388,Z7571,(R u15 Z763 15)⟩,⟨(R u36 Z1770 36),(R Z5051 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2718 49),(R Z6026 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3559,Z6806,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z6839 u98 98),(R u65 Z22 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4424,Z7640,(R (R Z886 u20 20) u22 22)⟩,⟨(R u36 Z1831 36),Z5109,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2778 u22 22),Z6074,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z6999 u98 98),(R u65 Z226 65)⟩,⟨Z1145,Z4636,Z7773,Z1145⟩,⟨(R u36 Z2031 36),(R (R Z5463 u87 87) u96 96),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z3051 127),Z6227,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z480,(R Z4026 u72 72),(R Z7155 u74 74),Z480⟩,⟨Z1350,(R Z4814 u72 72),Z1350,Z1350⟩,⟨(R u110 Z2376 110),Z5623,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3235 63),(R Z6535 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z677,Z4176,(R Z7297 u98 98),Z677⟩,⟨Z1506,(R (R Z4955 u87 87) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2543 49),Z5859,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z6713 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z6863 u105 105),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z4470 u96 96),(R Z7667 u105 105),(R u84 Z952 84)⟩,⟨Z1905,(R Z5139 u96 96),Z1905,Z1905⟩,⟨(R u127 Z2846 127),(R Z6110 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3873,(R Z7040 u74 74),(R Z270 u22 22)⟩,⟨Z1260,Z4702,(R Z7820 u105 105),Z1260⟩,⟨(R u36 Z2047 36),Z5512,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3096 u44 44),Z6282,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4070,(R Z7192 u98 98),(R u79 Z543 79)⟩,⟨Z1394,(R Z4840 u72 72),Z1394,Z1394⟩,⟨(R u110 (R u106 Z2392 106) 110),Z5679,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3257 127),(R Z6563 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4327 u87 87) u96 96),(R Z7359 u98 98),(R u15 Z727 15)⟩,⟨Z1536,(R Z4980 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2607 49),(R Z5958 u74 74),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,(R (R Z6738 u74 74) u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R Z6900 u74 74) u122 122),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4520 u96 96),Z7710,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1937,(R Z5190 u120 120),Z1937,Z1937⟩,⟨(R u49 Z2926 49),(R Z6158 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3902,(R Z7100 u74 74),(R u15 Z317 15)⟩,⟨Z1290,(R (R Z4736 u72 72) u87 87),Z1290,Z1290⟩,⟨(R Z2107 u42 42),(R Z5538 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3153 127),Z6407,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4106,Z7229,(R Z588 u44 44)⟩,⟨Z1423,(R Z4874 u72 72),Z1423,Z1423⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z5740 u96 96) u120 120),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3274 63),(R Z6600 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4364 u87 87),(R Z7444 u98 98),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R Z5011 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2659 36),Z6000,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3519,Z6761,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3765,(R Z6961 u98 98),(R u36 Z156 36)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4550 u96 96),(R Z7741 u98 98),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2001,(R (R Z5440 u87 87) u120 120),Z2001,Z2001⟩,⟨(R Z2990 u42 42),Z6192,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3978 u72 72),(R (R Z7127 u74 74) u122 122),(R u1 Z411 1)⟩,⟨Z1306,(R Z4760 u72 72),Z1306,Z1306⟩,⟨(R u108 Z2278 108),Z5582,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3199,Z6484,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z631 15),Z4140,(R (R Z7256 u98 98) u122 122),(R u15 Z631 15)⟩,⟨Z1470,(R (R Z4901 u72 72) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z5807,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3342,(R Z6651 u122 122),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z767 15),Z4400,Z7585,(R u15 Z767 15)⟩,⟨Z1791,(R Z5055 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2732 113),(R Z6031 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,(R Z6812 u105 105),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z6845 u98 98),(R u65 Z26 65)⟩,⟨(R u86 (R u84 Z901 84) 86),Z4436,(R Z7645 u98 98),(R u86 (R u84 Z901 84) 86)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5114,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u86 Z2797 86),Z6090,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,Z7009,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4676,(R Z7781 u122 122),(R Z1154 u24 24)⟩,⟨(R u36 Z2035 36),(R Z5479 u87 87),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3062 127),Z6242,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4034 u72 72),(R (R Z7171 u74 74) u122 122),(R Z484 u42 42)⟩,⟨Z1357,(R Z4820 u72 72),Z1357,Z1357⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5648,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3242 63),(R Z6540 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z692,Z4183,Z7321,Z692⟩,⟨Z1513,(R Z4964 u87 87),Z1513,Z1513⟩,⟨(R u49 Z2547 49),(R Z5870 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z6721 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z6871 u105 105),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z4490,(R Z7686 u122 122),(R u84 Z999 84)⟩,⟨Z1919,(R Z5147 u96 96),Z1919,Z1919⟩,⟨Z2870,(R Z6126 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z281 86),Z3878,(R Z7044 u74 74),(R u86 Z281 86)⟩,⟨Z1265,(R Z4712 u120 120),(R Z7832 u122 122),Z1265⟩,⟨Z2058,Z5519,Z2058,Z2058⟩,⟨(R u108 Z3114 108),(R Z6292 u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4078 u96 96),Z7199,(R u79 Z551 79)⟩,⟨Z1400,(R Z4848 u72 72),Z1400,Z1400⟩,⟨Z2401,(R Z5702 u120 120),Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R Z6568 u98 98) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4346 u87 87),(R Z7364 u105 105),(R u15 Z734 15)⟩,⟨(R Z1549 u96 96),(R Z4988 u120 120),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2621 113),Z5964,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z6746 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z6909,(R u65 Z117 65)⟩,⟨(R u84 Z1020 84),(R Z4534 u96 96),Z7716,(R u84 Z1020 84)⟩,⟨(R Z1950 u46 46),(R Z5419 u87 87),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u113 Z2953 113),(R (R Z6166 u74 74) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3922,(R (R Z7108 u74 74) u98 98),(R (R Z349 u72 72) u87 87)⟩,⟨Z1294,(R (R Z4740 u72 72) u96 96),Z1294,Z1294⟩,⟨Z2204,Z5553,Z2204,Z2204⟩,⟨(R u127 Z3164 127),Z6450,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4113,Z7236,(R u108 Z600 108)⟩,⟨(R u84 Z1434 84),(R (R Z4880 u72 72) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z5745 u96 96),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨Z3317,Z6619,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4374,(R Z7451 u98 98),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5027,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2688 84),(R Z6007 u105 105),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3525,(R Z6773 u105 105),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3773,Z6980,(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z4598,(R (R Z7747 u98 98) u122 122),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2009,(R Z5445 u87 87),Z2009,Z2009⟩,⟨(R u63 Z3023 63),Z6198,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3994 u72 72),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u1 Z423 1)⟩,⟨Z1319,(R Z4767 u72 72),Z1319,Z1319⟩,⟨(R u108 Z2287 108),Z5586,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3203 u46 46),(R Z6492 u122 122),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4146 u96 96),Z7263,(R u79 Z645 79)⟩,⟨Z1490,Z4907,Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z5814 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z6664 u105 105),Z3372,Z3372⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4406,(R (R Z7591 u98 98) u105 105),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1812 u100 100),(R Z5090 u87 87),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2743 113),Z6039,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3586,Z6820,Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33715 ok33715)
