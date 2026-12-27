import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s35938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 134155384815724) (lf 57349)) (node (lf 11142328850567594852366) (lf 117661435084816) (lf 108858631225414) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1135026961187029038) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 14966030344) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 900827138327379996) (lf 6174326796) (lf 3154255887)) (node (lf 137451705688242) (lf 7600878297068635340824) (lf 137451705688242) (lf 137451705688242)) (node (lf 1126021967331868874) (lf 136347495825460) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067553) (lf 1004418175557320724) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691175943) (lf 1135014320695902262) (lf 1098976173398310950) (lf 3691175943)) (node (lf 57729259987013) (lf 819740897712701468) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1008923970718318656) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 1004418177570586674) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663781805736280076) (lf 83570400100368) (lf 972891874627551288) (lf 85837127663781805736280076)) (node (lf 131405666967751) (lf 102258474123310) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 8265123242996786741326) (lf 16443662547) (lf 16443662547)) (node (lf 3195219) (lf 122608834805830) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 4026990600) (lf 1409359877)) (node (lf 1089973376620322962) (lf 1008926169741606928) (lf 7248609372) (lf 1089973376620322962)) (node (lf 66526963769431) (lf 900822184887795764) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 6375686156) (lf 2072701) (lf 2072701))) (node (node (lf 10035389073414974177288) (lf 109955994992675) (lf 114355383959564) (lf 10035389073414974177288)) (node (lf 516151) (lf 1116976278525181976) (lf 516151) (lf 516151)) (node (lf 778327) (lf 981896881167351862) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 12818251814) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 112163609403464) (lf 4026990634) (lf 31337759285257)) (node (lf 57729796874249) (lf 837755296893321244) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 112163608723528) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 122609640030264) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 3490037776) (lf 936856480001851452) (lf 188431)) (node (lf 62127843434513) (lf 102258876825646) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250566708) (lf 1117010363386036310) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3440987) (lf 122609103372362) (lf 3440987) (lf 3440987)))) (node (node (node (lf 108861718642823) (lf 13087146000) (lf 118753161871368) (lf 108861718642823)) (node (lf 31339772698647) (lf 8043483061248158040088) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 112163608395828) (lf 14564384921) (lf 14564384921)) (node (lf 140754468946164) (lf 115455096930316) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10403094675) (lf 107214866432052) (lf 801722101290909716) (lf 10403094675)) (node (lf 1728707) (lf 7896134288639582126104) (lf 1728707) (lf 1728707)) (node (lf 1013431976446263456) (lf 1135009369000771642) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260685) (lf 14966161446) (lf 3260685) (lf 3260685))) (node (node (lf 118757994471572) (lf 1117005970372755534) (lf 1098976173398392882) (lf 118757994471572)) (node (lf 12175256455500754599946) (lf 918844285615931420) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 9298140907827865796680) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3547567) (lf 118760074313788) (lf 3547567) (lf 3547567))) (node (node (lf 1826967) (lf 13690634256) (lf 1098992666072973372) (lf 1826967)) (node (lf 1728595) (lf 7516717102) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 122609103093823) (lf 16712130775) (lf 16712130775)) (node (lf 3162467) (lf 115455701016658) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2885804043) (lf 112163273506840) (lf 1098987168514752520) (lf 2885804043)) (node (lf 66524279136281) (lf 1134990677302951960) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903761928345) (lf 981897974504865844) (lf 136903761928345) (lf 136903761928345)) (node (lf 2105595) (lf 81370236108820) (lf 2105595) (lf 2105595))) (node (node (lf 10182728842672787832836) (lf 123158389325876) (lf 81370840268820) (lf 10182728842672787832836)) (node (lf 98531217821732469624815622) (lf 9298167903037351002136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 1008916274136809536) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 118760074313770) (lf 3424537) (lf 3424537))) (node (node (lf 14698111123) (lf 136352529055856) (lf 6174507064) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 8265069172313467502620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 1135024767532761174) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244363) (lf 972885278027612228) (lf 3244363) (lf 3244363))) (node (node (lf 15100813469) (lf 109955995140112) (lf 9002902928456405270596) (lf 15100813469)) (node (lf 14564352197) (lf 136353133035566) (lf 14564352197) (lf 14564352197)) (node (lf 113643749955258445950943320) (lf 122607492284424) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3342701) (lf 1098997069152944216) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 114354578096136) (lf 155655)) (node (lf 30240126951443) (lf 136353133035536) (lf 972891875701358672) (lf 30240126951443)) (node (lf 103366625961301253300994070) (lf 136347495825454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255266907) (lf 12818677768) (lf 8255266907) (lf 8255266907))) (node (node (lf 3154239495) (lf 981870486713819164) (lf 118753161838604) (lf 3154239495)) (node (lf 35738222026805) (lf 9150404799263056248856) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 900819985864589366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 81370236551188) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282175639) (lf 1135014320964337722) (lf 6174474278) (lf 12282175639)) (node (lf 44535120453641) (lf 112160655441948) (lf 44535120453641) (lf 44535120453641)) (node (lf 135255904018630) (lf 1117012562409111616) (lf 135255904018630) (lf 135255904018630)) (node (lf 3244331) (lf 105015306682418) (lf 3244331) (lf 3244331))) (node (node (lf 87971467575444) (lf 85765396856848) (lf 972892974139195448) (lf 87971467575444)) (node (lf 131405532717199) (lf 113254932578350) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 1008919573745631310) (lf 16309182643) (lf 16309182643)) (node (lf 3408215) (lf 122608834936902) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 13086654499) (lf 114354578456584) (lf 4630683653)) (node (lf 33538661834773) (lf 1117015860944044048) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882073) (lf 102262098051124) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558109) (lf 122607492284428) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1204243) (lf 13690757166) (lf 118753430536204) (lf 1204243)) (node (lf 11806492703664705601592) (lf 8043681219631762702360) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827031) (lf 8043744286519220420662) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 14965768230) (lf 3318163) (lf 3318163))) (node (node (lf 84626873552489231146975240) (lf 1008916280780783688) (lf 118753161871402) (lf 84626873552489231146975240)) (node (lf 119310502125765) (lf 8264979100320919928860) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960523) (lf 8043708267617806041160) (lf 7449960523) (lf 7449960523)) (node (lf 3359035) (lf 122610042732600) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 13690585104) (lf 107759387836476) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 963872580610506798) (lf 62128917192721) (lf 62128917192721)) (node (lf 138555110105330) (lf 9150593986731289870426) (lf 138555110105330) (lf 138555110105330)) (node (lf 3244381) (lf 1004418179583852624) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13745036271621) (lf 702645109250031640) (lf 134148203708424) (lf 13745036271621)) (node (lf 65424633258023) (lf 9297861658262689251352) (lf 65424633258023) (lf 65424633258023)) (node (lf 136903762043081) (lf 1008916274136809524) (lf 136903762043081) (lf 136903762043081)) (node (lf 17181942004) (lf 122610042732556) (lf 17181942004) (lf 17181942004))) (node (node (lf 12013756563) (lf 109955995041827) (lf 936830091722686484) (lf 12013756563)) (node (lf 11953940559313576148996) (lf 9150512885654113337368) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843877) (lf 1117004870257147962) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 14965735466) (lf 3440913) (lf 3440913))) (node (node (lf 6107144219) (lf 117660831318102) (lf 9002947954557074407474) (lf 6107144219)) (node (lf 120410416455883) (lf 900805694897848348) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 1117002666804641864) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 6979838012) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 123151745187856) (lf 118753430536252) (lf 1318945)) (node (lf 63228026183699) (lf 927851479636181038) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 14966161471) (lf 16577781975) (lf 16577781975)) (node (lf 3309923) (lf 1098993765584724050) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624270987) (lf 1008913529116033048) (lf 1098992666072973320) (lf 13624270987)) (node (lf 66524816023577) (lf 900803493190074392) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278171) (lf 1135020364117164084) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105535) (lf 81370236256276) (lf 2105535) (lf 2105535))) (node (node (lf 10182836931263069331460) (lf 136352529055796) (lf 7969930269934786052116) (lf 10182836931263069331460)) (node (lf 113812943986823) (lf 85765397004316) (lf 113812943986823) (lf 113812943986823)) (node (lf 133056612319426) (lf 113263388508224) (lf 133056612319426) (lf 133056612319426)) (node (lf 3244315) (lf 12818645034) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 702645106632753168) (lf 891820483057057848) (lf 1286173)) (node (lf 114362968260804) (lf 963856089681149980) (lf 114362968260804) (lf 114362968260804)) (node (lf 13577380161132323209296) (lf 1135026966556016730) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3359055) (lf 107759119622212) (lf 3359055) (lf 3359055))) (node (node (lf 352291) (lf 7516717072) (lf 936856481880997956) (lf 352291)) (node (lf 14161584277) (lf 1008919572671741998) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445145505848) (lf 107764957872136) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3457393) (lf 14966128732) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 936830091722391560) (lf 1138823)) (node (lf 92487031301390908245950482) (lf 1008919572671741968) (lf 1098992666073071696) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 100059853537332) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 134148203995144) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 1116978477548462108) (lf 107756703416332) (lf 13892706439)) (node (lf 68723570860085) (lf 9297996766251510611992) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 100063074844726) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050873) (lf 81371108990996) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159239) (lf 13690757184) (lf 115454224334886) (lf 12282159239)) (node (lf 48933703852101) (lf 1008892084880834588) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642341) (lf 1135030259721961536) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408175) (lf 1099000916571226162) (lf 3408175) (lf 3408175))) (node (node (lf 10738704532) (lf 112160655245328) (lf 118754504278072) (lf 10738704532)) (node (lf 8781650092566125265038) (lf 7516618798) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867109) (lf 1135020364117442638) (lf 68727597867109) (lf 68727597867109)) (node (lf 3539287) (lf 1004418179181199434) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4764803079) (lf 107212584452112) (lf 6979780616) (lf 4764803079)) (node (lf 64325524332597) (lf 1135043453861691408) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426767385) (lf 13690732596) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329235005) (lf 12818284556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 123158389325870) (lf 6980075532) (lf 5570207763)) (node (lf 1597507) (lf 9298059816646293913624) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537232) (lf 1116992771199991862) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211529) (lf 122608834625574) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252200188107210760) (lf 1117002671837872200) (lf 882803388063350834) (lf 84628054252200188107210760)) (node (lf 972891882211819716) (lf 900805692213428252) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7181262891) (lf 8043744296414825070664) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 14966128696) (lf 3522875) (lf 3522875))) (node (node (lf 1564833) (lf 123151745138704) (lf 108858631045180) (lf 1564833)) (node (lf 123709085573325) (lf 1116994970222805038) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147479) (lf 9298276025712291807322) (lf 8121147479) (lf 8121147479)) (node (lf 3318163) (lf 122609505992784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 878301993096364056) (lf 107759119400968) (lf 9740205138888510980100)) (node (lf 135252682399922) (lf 900803493190025240) (lf 135252682399922) (lf 135252682399922)) (node (lf 16711950553) (lf 113263388508212) (lf 16711950553) (lf 16711950553)) (node (lf 1056863) (lf 6980100108) (lf 1056863) (lf 1056863))) (node (node (lf 15944596496403) (lf 13690757172) (lf 1098959680723943444) (lf 15944596496403)) (node (lf 112163609419970) (lf 963853890657894424) (lf 112163609419970) (lf 112163609419970)) (node (lf 942183) (lf 8043744288718243676218) (lf 942183) (lf 942183)) (node (lf 3391763) (lf 122608700391466) (lf 3391763) (lf 3391763))) (node (node (lf 6107127819) (lf 119859854573658) (lf 1098976173398753330) (lf 6107127819)) (node (lf 120410282221707) (lf 963882480913006620) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 981897982155374670) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 134148203995196) (lf 3211591) (lf 3211591))) (node (node (lf 6509830173) (lf 100059853537296) (lf 6980075580) (lf 6509830173)) (node (lf 12470512453668770955282) (lf 109958679560238) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440393833) (lf 105013292728328) (lf 66528440393833) (lf 66528440393833)) (node (lf 3228009) (lf 118753631895640) (lf 3228009) (lf 3228009)))) (node (node (node (lf 15944059559941) (lf 1116999920173121560) (lf 134148204068872) (lf 15944059559941)) (node (lf 33539064422427) (lf 981868287690702872) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626072694811) (lf 1135024762163740724) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056383) (lf 1004410478975811604) (lf 2056383) (lf 2056383))) (node (node (lf 85772108734610) (lf 878304194132918326) (lf 972858890620960788) (lf 85772108734610)) (node (lf 8486466157489772093634) (lf 112160655392796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852630117) (lf 13691125824) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 134148203995178) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521685) (lf 837753097467133968) (lf 1098986069003108408) (lf 51129505521685)) (node (lf 1695823) (lf 9150566931048665137180) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 136353133035632) (lf 7852679251) (lf 7852679251)) (node (lf 3490127) (lf 1098986074036666436) (lf 3490127) (lf 3490127))) (node (node (lf 10847144907794593103878) (lf 927851479636181008) (lf 107759388131396) (lf 10847144907794593103878)) (node (lf 16443449493) (lf 981902372551442478) (lf 16443449493) (lf 16443449493)) (node (lf 140754200477940) (lf 122608834625544) (lf 140754200477940) (lf 140754200477940)) (node (lf 3178869) (lf 134155384815708) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 3758440456) (lf 1597579)) (node (lf 102266796662930) (lf 981902372551442448) (lf 118754235875416) (lf 102266796662930)) (node (lf 9076798002144061472918) (lf 100063074762804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 122605478772748) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143082815497) (lf 107214597963822) (lf 6979813388) (lf 18143082815497)) (node (lf 68723839311901) (lf 963853888912883736) (lf 68723839311901) (lf 68723839311901)) (node (lf 1567320846489067548) (lf 900819988549009462) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3162371) (lf 12818137126) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 136352529055808) (lf 7248248870) (lf 13745439023113)) (node (lf 48933166948361) (lf 819740898383806492) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 927853686846767176) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522863) (lf 107758515421240) (lf 3522863) (lf 3522863))) (node (node (lf 778273) (lf 1008892084880637968) (lf 134148203970616) (lf 778273)) (node (lf 62127843434569) (lf 112162400288814) (lf 62127843434569) (lf 62127843434569)) (node (lf 112434676557187077582389300) (lf 9298140915524447191126) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3277145) (lf 122609103241290) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764917767) (lf 109964249595920) (lf 108856349261832) (lf 4764917767)) (node (lf 11363716799950966136882) (lf 702645109048705048) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12691900407449987383320) (lf 123151745286196) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 114852675792889672658288700) (lf 122608700391436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570256915) (lf 136347495456814) (lf 81367887298580) (lf 5570256915)) (node (lf 680003) (lf 1008918476918358040) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 963872580610555962) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 122610042732582) (lf 3326217) (lf 3326217))) (node (node (lf 972865490711134356) (lf 117661435977814) (lf 882803388063383602) (lf 972865490711134356)) (node (lf 118761216090308) (lf 1008892084880932892) (lf 118761216090308) (lf 118761216090308)) (node (lf 68727060930661) (lf 9298122893429356281928) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 134155384815672) (lf 3440961) (lf 3440961))) (node (node (lf 1564827) (lf 100059182432272) (lf 972891874627551292) (lf 1564827)) (node (lf 114912791199944) (lf 113254932676654) (lf 114912791199944) (lf 114912791199944)) (node (lf 7986798647) (lf 1135043453861691504) (lf 7986798647) (lf 7986798647)) (node (lf 3473761) (lf 972892974609006674) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138699) (lf 107212584779800) (lf 945864778902454280) (lf 1138699)) (node (lf 31339772813337) (lf 981868287690653720) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711884953) (lf 13691125812) (lf 16711884953) (lf 16711884953)) (node (lf 974959) (lf 14966161420) (lf 974959) (lf 974959))) (node (node (lf 29139004497941) (lf 117660831105076) (lf 936830091722719252) (lf 29139004497941)) (node (lf 56630687948871) (lf 9150566928849641881624) (lf 56630687948871) (lf 56630687948871)) (node (lf 942115) (lf 9298276008120105762874) (lf 942115) (lf 942115)) (node (lf 3277077) (lf 114355585286186) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 123158389456992) (lf 111055640952888) (lf 10537361547)) (node (lf 8634058124478226456770) (lf 1117004868243882012) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 981902380201885782) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342663) (lf 1004413780731969604) (lf 3342663) (lf 3342663))) (node (node (lf 4362346513) (lf 1116992771199516688) (lf 7453376426261984362564) (lf 4362346513)) (node (lf 16309248211) (lf 117661435084846) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077785) (lf 14965587976) (lf 66528306077785) (lf 66528306077785)) (node (lf 3195245) (lf 118754504278079) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1206980094170578948) (lf 107212853116956) (lf 972858889278226444) (lf 1206980094170578948)) (node (lf 67623924883483) (lf 1134990677303001112) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357895706) (lf 1135026961187029044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 1004413777510744084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 1098959680724369428) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 1008892084880785436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 981897974504865856) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 882810542271004722) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569877) (lf 927825091356721168) (lf 945866977925742648) (lf 51131384569877)) (node (lf 100949364644900102929465358) (lf 1116978477548830748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332403) (lf 8265105228598277226574) (lf 8255332403) (lf 8255332403)) (node (lf 3244369) (lf 945864779774967878) (lf 3244369) (lf 3244369))) (node (node (lf 10994736874783047434250) (lf 109958679560208) (lf 936857581124190278) (lf 10994736874783047434250)) (node (lf 134154915823764) (lf 1135024762163740718) (lf 134154915823764) (lf 134154915823764)) (node (lf 140754200461528) (lf 122609640030216) (lf 140754200461528) (lf 140754200461528)) (node (lf 3252619) (lf 134153237332072) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 81365202731016) (lf 90117)) (node (lf 11142328850567594819598) (lf 119860458373136) (lf 1098987168515031110) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 123152819290158) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 12818645000) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 112160655302684) (lf 1098976173398310924) (lf 5301739535)) (node (lf 1126004372998078618) (lf 8043600154838469885976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 999919527894007962) (lf 138546787516468) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658067521) (lf 972882532805312532) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838921751) (lf 963877535123947578) (lf 4026990630) (lf 5838921751)) (node (lf 40136939708425) (lf 837755296490618908) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1117010363385823296) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 972882534818578482) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663780156267462668) (lf 1116976278524854288) (lf 114356189265976) (lf 85837127663780156267462668)) (node (lf 114912858267791) (lf 4295393326) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 981897975981359182) (lf 16443662515) (lf 16443662515)) (node (lf 3227987) (lf 108858631249990) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 107756703383560) (lf 4630585349)) (node (lf 33538930286643) (lf 1117012562409111568) (lf 134148204068956) (lf 33538930286643)) (node (lf 53332287348761) (lf 112162668757044) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732084845) (lf 14965620748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035389081661512728588) (lf 109955995164718) (lf 114356189265932) (lf 10035389081661512728588)) (node (lf 516143) (lf 1134990677303099416) (lf 516143) (lf 516143)) (node (lf 778319) (lf 1008918478931623990) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 14965735462) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 927851487487967304) (lf 118753161838634) (lf 48929945329673)) (node (lf 57730333745161) (lf 7379535384781250838556) (lf 57730333745161) (lf 57730333745161)) (node (lf 8255283307) (lf 1117004871196672072) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 118753161895992) (lf 3424567) (lf 3424567))) (node (node (lf 516119) (lf 102258474074128) (lf 972885277557686332) (lf 516119)) (node (lf 62128917192777) (lf 900822184887795758) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114419) (lf 1135024762163953750) (lf 16712114419) (lf 16712114419)) (node (lf 3490139) (lf 1098989367538212938) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13745036271623) (lf 136352529055760) (lf 6174507016) (lf 13745036271623)) (node (lf 65424767508519) (lf 8264843990133075312664) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 927851479636181044) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754468946164) (lf 118753161895948) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12013707411) (lf 4295393315) (lf 81367887446036) (lf 12013707411)) (node (lf 1613893) (lf 8043708241229526974488) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 900822187572265018) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 134153237332006) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1135020364117164067) (lf 7674728338052042227762) (lf 1269787)) (node (lf 12175328513094792527882) (lf 7600959364060951412764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1008916275210747976) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 122610042732604) (lf 3178821) (lf 3178821))) (node (node (lf 1564815) (lf 113254932578320) (lf 972892974139195452) (lf 1564815)) (node (lf 63228026216531) (lf 136347495432238) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 122609640030271) (lf 16712130743) (lf 16712130743)) (node (lf 3195235) (lf 122609640210514) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2885902347) (lf 927848735823216664) (lf 111057654333448) (lf 2885902347)) (node (lf 35737953542169) (lf 819738698689445912) (lf 35737953542169) (lf 35737953542169)) (node (lf 9150593986187843141784) (lf 1008919572671742004) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2105591) (lf 122605478920212) (lf 2105591) (lf 2105591))) (node (node (lf 10182836931263069331474) (lf 13087146036) (lf 81371108704276) (lf 10182836931263069331474)) (node (lf 98531217821735768159698950) (lf 1116976278525575192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 109958679560256) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 122610042732586) (lf 3473689) (lf 3473689))) (node (node (lf 12550627467) (lf 138551552344176) (lf 6979813432) (lf 12550627467)) (node (lf 114912724082885) (lf 927827292662120476) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161132323242088) (lf 1008926176989413466) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260747) (lf 1004421477313478724) (lf 3260747) (lf 3260747))) (node (node (lf 15100813465) (lf 13690732560) (lf 7748569367438147846212) (lf 15100813465)) (node (lf 16443449555) (lf 138552156323886) (lf 16443449555) (lf 16443449555)) (node (lf 113643749955258445950943288) (lf 12818251784) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3285391) (lf 1098997064119607384) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 6174113800) (lf 155659)) (node (lf 32439150206995) (lf 138552156323856) (lf 972891875969794128) (lf 32439150206995)) (node (lf 103367511432038939215151126) (lf 138546787516462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 7248535560) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723143) (lf 981891931620196380) (lf 6174474252) (lf 5301723143)) (node (lf 35738222026781) (lf 9297978751853001097240) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 112162400370742) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969249) (lf 122605479362580) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429659287) (lf 109955995140131) (lf 107756703416358) (lf 14429659287)) (node (lf 57730333745223) (lf 927827290380206108) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642343) (lf 1135026961187029056) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 122607492726834) (lf 3309867) (lf 3309867))) (node (node (lf 87971467575444) (lf 837755296490422288) (lf 1098993765584617528) (lf 87971467575444)) (node (lf 8781650092566125297862) (lf 117653515960366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 9150593980134220103758) (lf 2007157) (lf 2007157)) (node (lf 3424599) (lf 1098987168514957382) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 136352529055779) (lf 115454224302088) (lf 1105927)) (node (lf 64325524299827) (lf 1135030259721961488) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769417) (lf 1116994970222805044) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926889492573) (lf 12818251788) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1543675923) (lf 117660831105070) (lf 118754235842572) (lf 1543675923)) (node (lf 96718788228421268288241696) (lf 8265042148516679974936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 8265123229802647207990) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 107764957872166) (lf 3326211) (lf 3326211))) (node (node (lf 84628054144109948558278664) (lf 109958679560227) (lf 6979813418) (lf 84628054144109948558278664)) (node (lf 119311039013063) (lf 837755300114546716) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960491) (lf 8265069196502723313736) (lf 7449960491) (lf 7449960491)) (node (lf 3391803) (lf 6376095800) (lf 3391803) (lf 3391803))) (node (node (lf 1319067) (lf 113254932529168) (lf 1098986069003108412) (lf 1319067)) (node (lf 12396716473473078771784) (lf 981886979388424238) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023543) (lf 9298167939321234718810) (lf 2023543) (lf 2023543)) (node (lf 3277149) (lf 1004421478118785104) (lf 3277149) (lf 3277149)))) (node (node (node (lf 40133315338245) (lf 878287699444989976) (lf 891820483057057800) (lf 40133315338245)) (node (lf 93696104730989123407855638) (lf 83566373748760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441666201) (lf 109958679560244) (lf 119311441666201) (lf 119311441666201)) (node (lf 1056891) (lf 6376095756) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 109955995164724) (lf 81370034929684) (lf 14161240211)) (node (lf 11953940559313576148996) (lf 9298086838244058185752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876645) (lf 1135019268766662714) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 12818284586) (lf 3457297) (lf 3457297))) (node (node (lf 3959644179) (lf 1117010368419266646) (lf 9002956961756329164850) (lf 3959644179)) (node (lf 129206509478091) (lf 9150485866255372320796) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 1135017065582559304) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 12818645052) (lf 3293509) (lf 3293509))) (node (node (lf 2214830105) (lf 7516618768) (lf 118754235842620) (lf 2214830105)) (node (lf 12470512453668972421186) (lf 963880277192015918) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 12817891336) (lf 16577781943) (lf 16577781943)) (node (lf 3342691) (lf 1099000918718709842) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13624369291) (lf 107212585173016) (lf 115455700910088) (lf 13624369291)) (node (lf 11511308765289750364184) (lf 112160387006488) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 67626206978123) (lf 1008923970718318644) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056439) (lf 122605479100436) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 138546787024931) (lf 936830092528189460) (lf 10268876947)) (node (lf 127008023060679) (lf 837755296490569756) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 117661435084864) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 14966128682) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 83565970915344) (lf 936856480001851448) (lf 15944730714125)) (node (lf 13960323274) (lf 9298122869240100470812) (lf 13960323274) (lf 13960323274)) (node (lf 13577380161132188991568) (lf 123158993436768) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3408207) (lf 122608700686404) (lf 3408207) (lf 3408207))) (node (node (lf 417827) (lf 136347495432208) (lf 9002947964452679057476) (lf 417827)) (node (lf 16443400341) (lf 113257214492718) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955257345633878072) (lf 107758515421192) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3482023) (lf 7248535644) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 81370034634760) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 113257214492688) (lf 114356457898064) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 900819985864507444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 134155384815624) (lf 16980598971) (lf 16980598971))) (node (node (lf 113259295359110) (lf 1116999920441557020) (lf 114354578489356) (lf 113259295359110)) (node (lf 68723570860061) (lf 900803493190172696) (lf 68723570860061) (lf 68723570860061)) (node (lf 1567320846489067610) (lf 1116992771199598646) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17249050849) (lf 122605479493652) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429642887) (lf 13691805760) (lf 118753161871398) (lf 14429642887)) (node (lf 57729796874309) (lf 85769423585308) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227529) (lf 136347495825472) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440943) (lf 12818284600) (lf 3440943) (lf 3440943))) (node (node (lf 270363) (lf 927827290380009488) (lf 1098997064119550008) (lf 270363)) (node (lf 8781650092016033906830) (lf 136347495333934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 8265123247394833252438) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178841) (lf 972888576092618815) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617368583) (lf 107212852920336) (lf 7248216072) (lf 2617368583)) (node (lf 64325255864341) (lf 702645107840745496) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449987498056) (lf 113254932676660) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68726792364093) (lf 14965768204) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422740499) (lf 7516569635) (lf 7248510988) (lf 3422740499)) (node (lf 565315) (lf 927853683625541656) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537184) (lf 9298276005921082507318) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227913) (lf 122609103093798) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107194376) (lf 1135017065582231587) (lf 97863514652722) (lf 84628054252200188107194376)) (node (lf 114362699792580) (lf 112160655540252) (lf 114362699792580) (lf 114362699792580)) (node (lf 16846250187) (lf 8265105225299742343240) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 12818677816) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 7516569616) (lf 972888576092618812) (lf 1826977)) (node (lf 123709085573321) (lf 1135009369000722478) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 1117015860944175200) (lf 8121147447) (lf 8121147447)) (node (lf 3375457) (lf 114356457824336) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143286557491204) (lf 878304192119652376) (lf 1098986069003108360) (lf 9740205143286557491204)) (node (lf 1107989974220161174) (lf 112160386957336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272217) (lf 117661435084852) (lf 15101272217) (lf 15101272217)) (node (lf 1007735) (lf 14966128652) (lf 1007735) (lf 1007735))) (node (node (lf 29138736029715) (lf 113254932578339) (lf 882786895388966932) (lf 29138736029715)) (node (lf 1630279) (lf 9150548914451132366872) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 963872582355566650) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 122608834625578) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 1117012562409111587) (lf 1098976173398786098) (lf 6107389979)) (node (lf 129207314800843) (lf 981896879422521372) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1008919579919646798) (lf 16040943823) (lf 16040943823)) (node (lf 3227975) (lf 134155384815676) (lf 3227975) (lf 3227975))) (node (node (lf 2214797329) (lf 900819985864507408) (lf 134148203970620) (lf 2214797329)) (node (lf 14698602707) (lf 1117002666804314158) (lf 14698602707) (lf 14698602707)) (node (lf 66528440295513) (lf 81370235961352) (lf 66528440295513) (lf 66528440295513)) (node (lf 3260777) (lf 122610042765400) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9887580933094851559428) (lf 1135014318682636312) (lf 81367618715660) (lf 9887580933094851559428)) (node (lf 67624059232299) (lf 1008889885857579032) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626072629275) (lf 1008926169741606964) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023663) (lf 891794096455729172) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 107214598045750) (lf 81370840530964) (lf 1237015)) (node (lf 7896134315035445444742) (lf 927827290380156956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 136353133035584) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 134155384815658) (lf 3359007) (lf 3359007))) (node (node (lf 51129505521677) (lf 83567178874896) (lf 972886377069330488) (lf 51129505521677)) (node (lf 44535523139655) (lf 1008892085954936860) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 138552156323952) (lf 7852679219) (lf 7852679219)) (node (lf 3539279) (lf 1098986069003329604) (lf 3539279) (lf 3539279))) (node (node (lf 10847144912192639614982) (lf 963880277192015888) (lf 1098986069003403332) (lf 10847144912192639614982)) (node (lf 16443285653) (lf 1008923970718318638) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284696) (lf 122609103093768) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3195253) (lf 12818677864) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 4026875912) (lf 1597587)) (node (lf 133053390700723) (lf 1008923970718318608) (lf 1098997064119582808) (lf 133053390700723)) (node (lf 9076798001593970114710) (lf 1116992771199516724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 12818104332) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 107214866432046) (lf 936856480001851404) (lf 44531361882121)) (node (lf 68723570810909) (lf 981868287690801176) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 9150485880549023481910) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 14965620774) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 138546787123235) (lf 134148203708454) (lf 48929945346069)) (node (lf 57729259970569) (lf 7379517370382741323804) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 963882483865796680) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162419) (lf 122608700391480) (lf 3162419) (lf 3162419))) (node (node (lf 221207) (lf 85769423388688) (lf 134148204068920) (lf 221207)) (node (lf 44535523123217) (lf 1008906378532012078) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936103172250681396) (lf 1008923971792142422) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3293529) (lf 111057654505546) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4765048839) (lf 117660831105040) (lf 111055640952840) (lf 4765048839)) (node (lf 11363716799950966136852) (lf 7379400274593406222360) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 15101272279) (lf 7516717108) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672121417788) (lf 108858027065356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 136352529055790) (lf 81370034782228) (lf 5570453523)) (node (lf 1614019) (lf 112160387498008) (lf 1614019) (lf 1614019)) (node (lf 123709622460577) (lf 1008908577555349562) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 14966030374) (lf 3178765) (lf 3178765))) (node (node (lf 972865490711134356) (lf 119860459233370) (lf 972875381952970802) (lf 972865490711134356)) (node (lf 1663051) (lf 85769423683612) (lf 1663051) (lf 1663051)) (node (lf 1639371844329750628) (lf 8265123239698251857992) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3473729) (lf 107764957872188) (lf 3473729) (lf 3473729))) (node (node (lf 1826971) (lf 102258474123280) (lf 114355383959612) (lf 1826971)) (node (lf 123159329751244) (lf 117653516058670) (lf 123159329751244) (lf 123159329751244)) (node (lf 7986667575) (lf 122605479125012) (lf 7986667575) (lf 7986667575)) (node (lf 3490145) (lf 1004421478253002834) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1812045835) (lf 900827138058944536) (lf 972886377069330440) (lf 1812045835)) (node (lf 66524279136309) (lf 1008889885857529880) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930377) (lf 136353133035572) (lf 136904298930377) (lf 136904298930377)) (node (lf 974943) (lf 134153237331980) (lf 974943) (lf 974943))) (node (node (lf 29138736029701) (lf 119859854393396) (lf 945837291111677972) (lf 29138736029701)) (node (lf 98531217821735768226848834) (lf 9298140881439586730008) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 112163608395840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 115461539381290) (lf 3293461) (lf 3293461))) (node (node (lf 12550643867) (lf 1117015865977405536) (lf 114354578489400) (lf 12550643867)) (node (lf 8043708269824413548682) (lf 1135019266753396764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946257) (lf 1008923977966157910) (lf 62129856946257) (lf 62129856946257)) (node (lf 3375433) (lf 936856481008582724) (lf 3375433) (lf 3375433))) (node (node (lf 6509830161) (lf 102258876825616) (lf 7674737355146901635140) (lf 6509830161)) (node (lf 14698569875) (lf 119860458373166) (lf 14698569875) (lf 14698569875)) (node (lf 66528306077753) (lf 12818137096) (lf 66528306077753) (lf 66528306077753)) (node (lf 3244397) (lf 118760074477656) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1206980094371930116) (lf 878301993364799516) (lf 1098959680723648524) (lf 1206980094371930116)) (node (lf 94905178124558541550665754) (lf 819738699360550936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 123152819290164) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 936830092729516052) (lf 2105473) (lf 2105473))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 3758440486) (lf 5838675991)) (node (lf 1646665) (lf 85769423536156) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1008919572671742016) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 1004410480989077554) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569869) (lf 963853888912556048) (lf 972888576092618808) (lf 51131384569869)) (node (lf 100949364644900102929432590) (lf 1134992876326748188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 963883577471844430) (lf 7718199347) (lf 7718199347)) (node (lf 3260753) (lf 972886377539240006) (lf 3260753) (lf 3260753))) (node (node (lf 10994736881380117200906) (lf 1117002666804314128) (lf 945864780378947654) (lf 10994736881380117200906)) (node (lf 1098997070428668052) (lf 1008926169741606958) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056315) (lf 118753631862792) (lf 2056315) (lf 2056315)) (node (lf 3375481) (lf 134148204068959) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 3758194696) (lf 155653)) (node (lf 1466419) (lf 123158993305616) (lf 972888577166475338) (lf 1466419)) (node (lf 65426915254355) (lf 1117015860944044078) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255332443) (lf 6980100104) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154239499) (lf 112160655564828) (lf 4026990604) (lf 3154239499)) (node (lf 137451705688218) (lf 8264961083723387158552) (lf 137451705688218) (lf 137451705688218)) (node (lf 1126021967331868826) (lf 1135043453861691444) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034801) (lf 972858889748545556) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268893331) (lf 1008913531397734458) (lf 114354578456614) (lf 10268893331)) (node (lf 48933703852103) (lf 85766202359836) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 1135024762163740736) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1004421476105519154) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736230924) (lf 1134990677302771728) (lf 114356457701432) (lf 85837127663781805736230924)) (node (lf 131405532717255) (lf 109955995041838) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 9150566958536455831630) (lf 16577880243) (lf 16577880243)) (node (lf 3277139) (lf 122608834904134) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 108856349229064) (lf 1409392645)) (node (lf 31339638579221) (lf 1135026961187029008) (lf 134148204101736) (lf 31339638579221)) (node (lf 66526426882121) (lf 963872580610506804) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727732084829) (lf 105015306240012) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10035389081661512728584) (lf 109964249595950) (lf 114356457701388) (lf 10035389081661512728584)) (node (lf 1564859) (lf 918844285347495960) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 1117004869988712502) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 4228349990) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846101) (lf 963880284506996808) (lf 6174474282) (lf 48932092846101)) (node (lf 99135754527527676485877768) (lf 918836589034422300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742795) (lf 1135019269706186824) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 118760074313784) (lf 3506487) (lf 3506487))) (node (node (lf 778263) (lf 4295344144) (lf 107758314094652) (lf 778263)) (node (lf 53331750363153) (lf 112162668757038) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 9298276023513268551766) (lf 16980549875) (lf 16980549875)) (node (lf 3539291) (lf 1099000918181838922) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40133315338247) (lf 138551552344080) (lf 6979813384) (lf 40133315338247)) (node (lf 65424767508503) (lf 702645112269930520) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930391) (lf 963880277192015924) (lf 136904298930391) (lf 136904298930391)) (node (lf 17181942010) (lf 118760074313740) (lf 17181942010) (lf 17181942010))) (node (node (lf 14161191059) (lf 4496818228) (lf 882786895388934164) (lf 14161191059)) (node (lf 1459221259681833026) (lf 8265069170114444247064) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1153045214564843680) (lf 9298059835337991585850) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326221) (lf 134155384815654) (lf 3326221) (lf 3326221))) (node (node (lf 1946378259) (lf 981902379597906006) (lf 9002893911361545863218) (lf 1946378259)) (node (lf 12175328519691862294538) (lf 8043681221830785957916) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211051) (lf 9150593976835685220424) (lf 7584211051) (lf 7584211051)) (node (lf 3195205) (lf 6376095804) (lf 3195205) (lf 3195205))) (node (node (lf 1826959) (lf 117653515960336) (lf 115454895603772) (lf 1826959)) (node (lf 50033618214931) (lf 138546787123246) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 122610042732607) (lf 16577880279) (lf 16577880279)) (node (lf 3228003) (lf 115455969452114) (lf 3228003) (lf 3228003)))) (node (node (node (lf 5033385995) (lf 963877532842246168) (lf 972891874627551240) (lf 5033385995)) (node (lf 66524816023605) (lf 837753097467363352) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 113257214492724) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 122605478952980) (lf 2105583) (lf 2105583))) (node (node (lf 10182836929063844724740) (lf 136347495333923) (lf 1098959680723976212) (lf 10182836929063844724740)) (node (lf 118211393167559) (lf 1134990677303492632) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 1117002666804314176) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 6376095786) (lf 3490073) (lf 3490073))) (node (node (lf 14698111115) (lf 1135043453861691459) (lf 7248248888) (lf 14698111115)) (node (lf 114362968260804) (lf 8043744272225569259548) (lf 114362968260804) (lf 114362968260804)) (node (lf 13577312605488510992464) (lf 119860458553434) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3293515) (lf 107758515617860) (lf 3293515) (lf 3293515))) (node (node (lf 123156108116120) (lf 117653516058640) (lf 7969930296323065118788) (lf 123156108116120)) (node (lf 14564352149) (lf 963883575726948398) (lf 14564352149) (lf 14564352149)) (node (lf 113643749955258445950812216) (lf 14965735432) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3375473) (lf 1099000919121363032) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 81367618715656) (lf 286739)) (node (lf 63225878454323) (lf 963883575726948368) (lf 9002983999846767853648) (lf 63225878454323)) (node (lf 103367511432038939215052822) (lf 1135043453861691438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 14966161416) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 1008913529384468508) (lf 6979780620) (lf 5301985295)) (node (lf 68723839311931) (lf 837753097870065688) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 927841584031465526) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969217) (lf 81370840555540) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 109955995164736) (lf 108856349261862) (lf 12282159251)) (node (lf 48933166964745) (lf 963856087936040988) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243913) (lf 123152819290176) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326251) (lf 122607492759602) (lf 3326251) (lf 3326251))) (node (node (lf 10738704538) (lf 85766202163216) (lf 118753430536248) (lf 10738704538)) (node (lf 8191291231262545068174) (lf 119852807651374) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867123) (lf 9298167932724164952142) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473751) (lf 1004417079669555274) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1543577607) (lf 83565232717840) (lf 118753161838600) (lf 1543577607)) (node (lf 64324987412501) (lf 136347495825424) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287234073) (lf 1135009369000722484) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329366109) (lf 6375800844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1812111379) (lf 123151745138723) (lf 118754504278028) (lf 1812111379)) (node (lf 11806492703664705601568) (lf 900803495874592792) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843297) (lf 1008906379606097974) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 107758515421222) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210772) (lf 109958679560259) (lf 936856480001851434) (lf 84628054252200188107210772)) (node (lf 119311039013061) (lf 9150422815860589019164) (lf 119311039013061) (lf 119311039013061)) (node (lf 8255266891) (lf 927851481917931592) (lf 8255266891) (lf 8255266891)) (node (lf 3440955) (lf 14966030392) (lf 3440955) (lf 3440955))) (node (node (lf 1319063) (lf 117653515911184) (lf 972886377069330492) (lf 1319063)) (node (lf 12396644407632502259728) (lf 1008908577555300398) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147507) (lf 1117012562409291866) (lf 8121147507) (lf 8121147507)) (node (lf 3293533) (lf 114355585384528) (lf 3293533) (lf 3293533)))) (node (node (node (lf 40133852274697) (lf 107212584632344) (lf 936856480001851400) (lf 40133852274697)) (node (lf 93696104730989123407757334) (lf 837753097467314200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043033) (lf 1117002666804314164) (lf 136903762043033) (lf 136903762043033)) (node (lf 1056887) (lf 14966030348) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 109964249595956) (lf 81370840236052) (lf 14161436819)) (node (lf 1459221259480481796) (lf 8043744270026546003992) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 942181) (lf 7896134307331279798330) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 107764957872170) (lf 3490065) (lf 3490065))) (node (node (lf 6107127827) (lf 1135024766928781398) (lf 9002983983354093436978) (lf 6107127827)) (node (lf 113813212455051) (lf 9298059818845317169180) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960527) (lf 9298276015816687157320) (lf 7449960527) (lf 7449960527)) (node (lf 3342661) (lf 14966128700) (lf 3342661) (lf 3342661))) (node (node (lf 2214830097) (lf 136347495333904) (lf 118754504278076) (lf 2214830097)) (node (lf 12470404365078690807826) (lf 981894675969933358) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 6375440392) (lf 16577650871) (lf 16577650871)) (node (lf 3178857) (lf 118753430536255) (lf 3178857) (lf 3178857)))) (node (node (node (lf 111061010333835) (lf 1116976278524944408) (lf 118754235842568) (lf 111061010333835)) (node (lf 1531963) (lf 927825091356950552) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 117655261069364) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056431) (lf 882810540257738772) (lf 2056431) (lf 2056431))) (node (node (lf 10537312403) (lf 138546787147828) (lf 936830093333495828) (lf 10537312403)) (node (lf 118210990497927) (lf 85766202310684) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 119860458373184) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 12818677802) (lf 3391773) (lf 3391773))) (node (node (lf 51129237069845) (lf 83566373568528) (lf 972885277557686328) (lf 51129237069845)) (node (lf 13758972100) (lf 8265123215508996046876) (lf 13758972100) (lf 13758972100)) (node (lf 1990771) (lf 1117015866581385312) (lf 1990771) (lf 1990771)) (node (lf 3440975) (lf 107759388057668) (lf 3440975) (lf 3440975))) (node (node (lf 30239724199943) (lf 138546787123216) (lf 972885278631592004) (lf 30239724199943)) (node (lf 16443449541) (lf 1117005965339246638) (lf 16443449541) (lf 16443449541)) (node (lf 141303956283609) (lf 122608700391432) (lf 141303956283609) (lf 141303956283609)) (node (lf 3506545) (lf 14966161500) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1098959680723648520) (lf 1597575)) (node (lf 102816619585683) (lf 1117005965339246608) (lf 1098992666073170000) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 112162400288820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315739) (lf 105013292728332) (lf 16846315739) (lf 16846315739))) (node (node (lf 9346855575561) (lf 1135014318951071772) (lf 118753161871372) (lf 9346855575561)) (node (lf 35738221977629) (lf 112160387104792) (lf 35738221977629) (lf 35738221977629)) (node (lf 1567305453124927516) (lf 1135007169977516086) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 17249018081) (lf 1098959680724262932) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 136347495432227) (lf 6174507046) (lf 14429905047)) (node (lf 44535120437257) (lf 1116978477548339228) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 138546787516480) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 14965768248) (lf 3457327) (lf 3457327))) (node (node (lf 270359) (lf 963856087935844368) (lf 6980075576) (lf 270359)) (node (lf 1712209) (lf 138546787024942) (lf 1712209) (lf 1712209)) (node (lf 66528306044981) (lf 981902374027870294) (lf 66528306044981) (lf 66528306044981)) (node (lf 3211609) (lf 1004421477716131914) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764852231) (lf 13086654480) (lf 134148203675656) (lf 4764852231)) (node (lf 64325524299797) (lf 702645108243398680) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691792317210438467608) (lf 117653516058676) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672658419804) (lf 107764957872140) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570224147) (lf 7516741678) (lf 134148203970572) (lf 5570224147)) (node (lf 581699) (lf 963882480644571160) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 900822184887844922) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260681) (lf 122609505796134) (lf 3260681) (lf 3260681))) (node (node (lf 119307280507029) (lf 1135017065582231619) (lf 97863783088178) (lf 119307280507029)) (node (lf 118760746303684) (lf 963856087936139292) (lf 118760746303684) (lf 118760746303684)) (node (lf 137454927306954) (lf 963880278936961096) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375425) (lf 14966161464) (lf 3375425) (lf 3375425))) (node (node (lf 1269911) (lf 136347495284752) (lf 111057654333500) (lf 1269911)) (node (lf 123709085556937) (lf 109955995140142) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986896983) (lf 1135030259722092640) (lf 7986896983) (lf 7986896983)) (node (lf 3408225) (lf 122609506025552) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205143287027277830) (lf 83567178965016) (lf 909835981346619400) (lf 9740205143287027277830)) (node (lf 135252682399894) (lf 927825091356901400) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885001) (lf 119860458373172) (lf 16711885001) (lf 16711885001)) (node (lf 1007727) (lf 12818677772) (lf 1007727) (lf 1007727))) (node (node (lf 29139004465171) (lf 113254932701236) (lf 891794094777925652) (lf 29139004465171)) (node (lf 47834058006599) (lf 9298122867041077215256) (lf 47834058006599) (lf 47834058006599)) (node (lf 876579) (lf 9298140900131284402234) (lf 876579) (lf 876579)) (node (lf 3195157) (lf 111057050353706) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957988797898440714) (lf 1117012567442522202) (lf 107756703416376) (lf 85232590957988797898440714)) (node (lf 120410416439435) (lf 1008918477186793500) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 113263388786766) (lf 16040911055) (lf 16040911055)) (node (lf 3260743) (lf 891820484734795844) (lf 3260743) (lf 3260743))) (node (node (lf 4362346521) (lf 1008906378532012048) (lf 7248609340) (lf 4362346521)) (node (lf 16309215443) (lf 1135017065582231598) (lf 16309215443) (lf 16309215443)) (node (lf 66528440295481) (lf 122605478772744) (lf 66528440295481) (lf 66528440295481)) (node (lf 3309929) (lf 118754235899992) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1206973497100812292) (lf 85765396914204) (lf 81367887151116) (lf 1206973497100812292)) (node (lf 32439015923739) (lf 83570400329752) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 119854284357684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023647) (lf 1004411578487455764) (lf 2023647) (lf 2023647))) (node (node (lf 1677910035) (lf 900827140072210486) (lf 1098959680724238356) (lf 1677910035)) (node (lf 8486430125394151096454) (lf 963856087935991836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 138552156323904) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 122607492333618) (lf 3408159) (lf 3408159))) (node (node (lf 33537050976269) (lf 900803493189845008) (lf 108858631045176) (lf 33537050976269)) (node (lf 61028197556295) (lf 9150593952646429409308) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 1135043459230433400) (lf 7986896947) (lf 7986896947)) (node (lf 3178833) (lf 1099000917779185732) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952352403462) (lf 981894675969933328) (lf 1098986069003436100) (lf 88859811120685952352403462)) (node (lf 134154915823812) (lf 117655261069358) (lf 134154915823812) (lf 134154915823812)) (node (lf 136905708437720) (lf 115461539381256) (lf 136905708437720) (lf 136905708437720)) (node (lf 3277173) (lf 7248609375) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 106662426919046) (lf 3408255) (lf 97860293378056) (lf 106662426919046)) (node (lf 133053122240658) (lf 1117010363385823248) (lf 118754504409176) (lf 133053122240658)) (node (lf 1777753) (lf 1135007169977434164) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 14965587980) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035172900632860393480) (lf 4295344163) (lf 945870276460675084) (lf 10035172900632860393480)) (node (lf 532543) (lf 1008889885857677336) (lf 532543) (lf 532543)) (node (lf 794719) (lf 9298059833138968330294) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 105015306240038) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301641) (lf 138546787147840) (lf 936856480001851430) (lf 31337759301641)) (node (lf 57730333810761) (lf 918834390011133980) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196226605860044872) (lf 981896882375311432) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375413) (lf 122609103093816) (lf 3375413) (lf 3375413))) (node (node (lf 221199) (lf 1116978477548142608) (lf 134148204101688) (lf 221199)) (node (lf 62128917192783) (lf 100063074762798) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724918087124272316468) (lf 9150593984532266614870) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3359067) (lf 122609103339594) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 119859854393360) (lf 114354578489352) (lf 13355835527)) (node (lf 1499191) (lf 918820096091324440) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 136347495432244) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 111057050353676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82814444134824463330082835) (lf 138546786975779) (lf 81367618895892) (lf 82814444134824463330082835)) (node (lf 1630403) (lf 1117004867975446552) (lf 1630403) (lf 1630403)) (node (lf 141302345375905) (lf 102262098100282) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195149) (lf 14966128678) (lf 3195149) (lf 3195149))) (node (node (lf 118757524684948) (lf 963883583041880142) (lf 97862709379122) (lf 118757524684948)) (node (lf 58829979639883) (lf 1116978477548437532) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868458) (lf 981894677446475848) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506497) (lf 107758515421244) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 4295393296) (lf 114356189265980) (lf 1237135)) (node (lf 123159329751240) (lf 119852807749678) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130803) (lf 14965792806) (lf 16712130803) (lf 16712130803)) (node (lf 3514795) (lf 115455097012306) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885787659) (lf 112160386867224) (lf 108857825738760) (lf 2885787659)) (node (lf 35737953558553) (lf 83570400280600) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622395033) (lf 138552156323892) (lf 123709622395033) (lf 123709622395033)) (node (lf 909407) (lf 134148203995148) (lf 909407) (lf 909407))) (node (node (lf 29139004465157) (lf 123151745187875) (lf 972858889278554132) (lf 29139004465157)) (node (lf 98530627489893313900199942) (lf 1008889886931681304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 963880277192015936) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 122609640030250) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 1135030264486920288) (lf 115454224334904) (lf 14698127515)) (node (lf 8634004080183119200394) (lf 7896134290838605381660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913489) (lf 117661435297878) (lf 62129856913489) (lf 62129856913489)) (node (lf 3162443) (lf 945863686705791044) (lf 3162443) (lf 3162443))) (node (node (lf 6510092321) (lf 963872580610506768) (lf 7969885260326791331908) (lf 6510092321)) (node (lf 133605361377491) (lf 123158993305646) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 14965620744) (lf 66528305946681) (lf 66528305946681)) (node (lf 3260781) (lf 118754504335448) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1140973579) (lf 85766202220572) (lf 4026843148) (lf 1140973579)) (node (lf 94905178124558541550600218) (lf 7379517368183718068248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 1117015860944044084) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067577) (lf 1004417076045676564) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691175955) (lf 107214598438966) (lf 97860293378086) (lf 3691175955)) (node (lf 44535120453701) (lf 1116978477548290076) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1117005965339246656) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1004413779524010034) (lf 3162407) (lf 3162407))) (node (node (lf 85835946946058649289785356) (lf 981868287690473488) (lf 1098989367538040888) (lf 85835946946058649289785356)) (node (lf 100949364644899552838074382) (lf 9298275991627431346204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 9150548944137946316878) (lf 16577896691) (lf 16577896691)) (node (lf 3342673) (lf 1004421477447696454) (lf 3342673) (lf 3342673))) (node (node (lf 25841409253391) (lf 1135017065582231568) (lf 972886378143219782) (lf 25841409253391)) (node (lf 134154513055892) (lf 119854284357678) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615731) (lf 122610042732552) (lf 8389615731) (lf 8389615731)) (node (lf 3424633) (lf 134155384815720) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 4026630152) (lf 90119)) (node (lf 32439284441139) (lf 13691125776) (lf 945870277937086544) (lf 32439284441139)) (node (lf 103367511432038939215151174) (lf 1135030259721961518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255332411) (lf 14966128648) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301723147) (lf 963877533110681628) (lf 114354578456588) (lf 5301723147)) (node (lf 1126004372998078618) (lf 819738702581776408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021967331803290) (lf 837769590544482358) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658034785) (lf 1004421474092253204) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268893319) (lf 1116999922454822970) (lf 118753161838630) (lf 10268893319)) (node (lf 57729796874311) (lf 900805692213329948) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1008926169741606976) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 122607492628530) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575444) (lf 85764994203664) (lf 1098992666072973368) (lf 87971467575444)) (node (lf 113813078204559) (lf 13690634286) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 9298140911126400680014) (lf 16846315699) (lf 16846315699)) (node (lf 3359063) (lf 108858899685446) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 107212584542232) (lf 111055640920072) (lf 4630618117)) (node (lf 64325255864371) (lf 123152819290128) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106505241) (lf 1008908577555300404) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727732019293) (lf 97862910623756) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10035389081661512712200) (lf 13690585123) (lf 1098992666072973324) (lf 10035389081661512712200)) (node (lf 1564855) (lf 7896107267041817853976) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 8265069186607118663734) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 12818284582) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846089) (lf 981894683016511560) (lf 134148203675690) (lf 48932092846089)) (node (lf 114912455614661) (lf 7600896313666168111132) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 7896134315027861192776) (lf 7315742763) (lf 7315742763)) (node (lf 3178809) (lf 118753631862840) (lf 3178809) (lf 3178809))) (node (node (lf 778255) (lf 109955994992656) (lf 107759119401020) (lf 778255)) (node (lf 62127843385361) (lf 927843783054671918) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980582645) (lf 1008926170815397978) (lf 16980582645) (lf 16980582645)) (node (lf 3178845) (lf 945870277333106768) (lf 3178845) (lf 3178845)))) (node (node (node (lf 40133852209159) (lf 702645107102547992) (lf 7248248840) (lf 40133852209159)) (node (lf 30239992635415) (lf 9150287705672744402968) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509721) (lf 981894675969933364) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980590836) (lf 118753631862796) (lf 16980590836) (lf 16980590836))) (node (node (lf 12013723795) (lf 13086752820) (lf 891794094777892884) (lf 12013723795)) (node (lf 1459205866317692932) (lf 927825093638864920) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9445746397715736690848) (lf 1008918479200059450) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375377) (lf 12818251818) (lf 3375377) (lf 3375377))) (node (node (lf 3959660571) (lf 1008923977362178134) (lf 9002920932959310135346) (lf 3959660571)) (node (lf 99740291233317385788735498) (lf 8265042150715703230492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 9298167929425630068808) (lf 7584211047) (lf 7584211047)) (node (lf 3227973) (lf 14966030396) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627507527822) (lf 119852807651344) (lf 115455700910140) (lf 8191210140627507527822)) (node (lf 63227757748243) (lf 112163608395822) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 14966128703) (lf 16577880247) (lf 16577880247)) (node (lf 3260771) (lf 122609640243282) (lf 3260771) (lf 3260771)))) (node (node (node (lf 5033517067) (lf 981891931351760920) (lf 114356189265928) (lf 5033517067)) (node (lf 66524279119897) (lf 83567179104280) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 1117005965339246644) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 1004400583371014164) (lf 2105567) (lf 2105567))) (node (node (lf 10182836931262867980292) (lf 136347495456820) (lf 7674728321559367811092) (lf 10182836931262867980292)) (node (lf 127007486189767) (lf 9298275989428408090648) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990851) (lf 1135017065582231616) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 14966030378) (lf 3522841) (lf 3522841))) (node (node (lf 14698373275) (lf 1135043458626453624) (lf 134148203708472) (lf 14698373275)) (node (lf 114362968260804) (lf 8265105201110486532124) (lf 114362968260804) (lf 114362968260804)) (node (lf 13577380161132323242064) (lf 1117012568046501978) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342667) (lf 122608700588100) (lf 3342667) (lf 3342667))) (node (node (lf 319523) (lf 123151745286160) (lf 936856481612562500) (lf 319523)) (node (lf 16443400389) (lf 981897974504865838) (lf 16443400389) (lf 16443400389)) (node (lf 113643491687329514818043960) (lf 12818284552) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 3441009) (lf 6980100188) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 81367887151112) (lf 77978150488493595035746308)) (node (lf 63225878437907) (lf 981897974504865808) (lf 114356457799760) (lf 63225878437907)) (node (lf 119311441748167) (lf 837769590141796404) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 134153237331976) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 1116978477548199964) (lf 134148203675660) (lf 13892706443)) (node (lf 33539064504349) (lf 9150422813661565763608) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 1008906378532094006) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 122605479460884) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 13690732579) (lf 114354578489382) (lf 14429642899)) (node (lf 57729259986953) (lf 981870486713958428) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 1117015860944044096) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359023) (lf 1098976173398679602) (lf 3359023) (lf 3359023))) (node (node (lf 10537353364) (lf 900805692213133328) (lf 118754235842616) (lf 10537353364)) (node (lf 8781650092566125297806) (lf 123151745187886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159669) (lf 1117005965339525198) (lf 66528306159669) (lf 66528306159669)) (node (lf 3490135) (lf 945866978798223434) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617319431) (lf 83567380201488) (lf 6174474248) (lf 2617319431)) (node (lf 33538930286613) (lf 138546787516432) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769369) (lf 109955995140148) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 14965735436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 123151745310766) (lf 1098997064119549964) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 9150485864056349065240) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 53332555800657) (lf 9150593966940080570422) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178761) (lf 122608700391462) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252196339615170568) (lf 109964249923656) (lf 97860561862706) (lf 84628054252196339615170568)) (node (lf 972891882211819716) (lf 9297996768450533867548) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8255266859) (lf 9298086864632337252424) (lf 8255266859) (lf 8255266859)) (node (lf 3506491) (lf 6980100152) (lf 3506491) (lf 3506491))) (node (node (lf 1319055) (lf 119852807602192) (lf 108857825738812) (lf 1319055)) (node (lf 114912858317001) (lf 102262098051118) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 1135026961187209306) (lf 8121147495) (lf 8121147495)) (node (lf 3342685) (lf 122609505894480) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9739988966106397196292) (lf 107212584681496) (lf 972885277557686280) (lf 9739988966106397196292)) (node (lf 104465887019158) (lf 83567179055128) (lf 104465887019158) (lf 104465887019158)) (node (lf 15101272265) (lf 1135017065582231604) (lf 15101272265) (lf 15101272265)) (node (lf 1056879) (lf 12818645004) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 13690634275) (lf 81371108671508) (lf 1220629)) (node (lf 13758963909) (lf 8265105198911463276568) (lf 13758963909) (lf 13758963909)) (node (lf 876647) (lf 8265069188806141919290) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 107758515421226) (lf 3522833) (lf 3522833))) (node (node (lf 3959644171) (lf 1008926176385433690) (lf 1098976173398655026) (lf 3959644171)) (node (lf 129207314784459) (lf 927853683893977116) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449927727) (lf 963883583645859918) (lf 7449927727) (lf 7449927727)) (node (lf 3162439) (lf 12818677820) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 138546787024912) (lf 1098997064119550012) (lf 4362346525)) (node (lf 12470512451469747699730) (lf 1008916274136809518) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 14965374984) (lf 2039929) (lf 2039929)) (node (lf 3211625) (lf 118760074346584) (lf 3211625) (lf 3211625)))) (node (node (node (lf 15944059559947) (lf 1116976278525206552) (lf 6980075528) (lf 15944059559947)) (node (lf 33539064487979) (lf 963853888912785432) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072694859) (lf 1117010363385823284) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056415) (lf 882786897200971796) (lf 2056415) (lf 2056415))) (node (node (lf 10537345173) (lf 138551552344116) (lf 972858889547218964) (lf 10537345173)) (node (lf 127008023109831) (lf 900805692213280796) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 123158993305664) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 14966161450) (lf 3490077) (lf 3490077))) (node (node (lf 51129237069837) (lf 819738698689216528) (lf 107759119401016) (lf 51129237069837)) (node (lf 13960323268) (lf 981870488190664732) (lf 13960323268) (lf 13960323268)) (node (lf 8255348851) (lf 1135030265090900064) (lf 8255348851) (lf 8255348851)) (node (lf 3457359) (lf 122608700719172) (lf 3457359) (lf 3457359))) (node (node (lf 56628540203047) (lf 112163608395792) (lf 107759119597636) (lf 56628540203047)) (node (lf 14564237461) (lf 1135020364117164078) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410315284696) (lf 108858027065352) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3539313) (lf 134148203995228) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 4026843144) (lf 1204363)) (node (lf 133602945163411) (lf 1135020364117164048) (lf 1098992666073202768) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 1008906378532012084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315707) (lf 81370235961356) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361898509) (lf 13086654510) (lf 6174507020) (lf 44531361898509)) (node (lf 68723839311925) (lf 927825091357048856) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861148) (lf 8265042165009354391606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304157634784) (lf 1099000914557960212) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1253401) (lf 136347495456832) (lf 6979813414) (lf 1253401)) (node (lf 57730333745221) (lf 1134992876326256668) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1135043453861691456) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 107764957872184) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 981870486713761808) (lf 7248511032) (lf 270351)) (node (lf 53331750412361) (lf 100059853537326) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936103172250681444) (lf 9150566962934502342742) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3227993) (lf 111057050501194) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2617434119) (lf 107214597963792) (lf 107756703416328) (lf 2617434119)) (node (lf 11363464596172608782356) (lf 6715317487938654404632) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12691900403601495359512) (lf 119852807749684) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672658419772) (lf 107758515421196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3422773267) (lf 136347495284771) (lf 134148204068876) (lf 3422773267)) (node (lf 614467) (lf 981896879154085912) (lf 614467) (lf 614467)) (node (lf 106390194929471083827036192) (lf 112162668806202) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293449) (lf 122609640030246) (lf 3293449) (lf 3293449))) (node (node (lf 87971199107220) (lf 1135017070347386952) (lf 1098976173398360114) (lf 87971199107220)) (node (lf 118761216090310) (lf 981870486714056732) (lf 118761216090310) (lf 118761216090310)) (node (lf 68727060930667) (lf 9150548940839411433544) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 134148203995192) (lf 3408193) (lf 3408193))) (node (node (lf 1269903) (lf 138546786975760) (lf 945870276460675132) (lf 1269903)) (node (lf 1008921229322191048) (lf 13690732590) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986896951) (lf 9298276029010826690656) (lf 7986896951) (lf 7986896951)) (node (lf 3440993) (lf 1098992666073096272) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205143287027277828) (lf 83567380529176) (lf 936857579513495560) (lf 9740205143287027277828)) (node (lf 35737953558581) (lf 963853888912736280) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564270233) (lf 123158993305652) (lf 14564270233) (lf 14564270233)) (node (lf 1007711) (lf 7248535564) (lf 1007711) (lf 1007711))) (node (node (lf 15944596496389) (lf 113262784528436) (lf 909808493555843092) (lf 15944596496389)) (node (lf 56630687899719) (lf 8265123213309972791320) (lf 56630687899719) (lf 56630687899719)) (node (lf 942147) (lf 9298167921729048674362) (lf 942147) (lf 942147)) (node (lf 3227925) (lf 122609103093802) (lf 3227925) (lf 3227925))) (node (node (lf 10537361555) (lf 1135026965952036954) (lf 108856349261880) (lf 10537361555)) (node (lf 129207314768011) (lf 112160655933468) (lf 129207314768011) (lf 129207314768011)) (node (lf 131407344877774) (lf 1117005970976735310) (lf 131407344877774) (lf 131407344877774)) (node (lf 3293511) (lf 1004411581708681284) (lf 3293511) (lf 3293511))) (node (node (lf 6509830169) (lf 100063074762768) (lf 134148204068924) (lf 6509830169)) (node (lf 14430134419) (lf 113263388508206) (lf 14430134419) (lf 14430134419)) (node (lf 70926621122665) (lf 12818104328) (lf 70926621122665) (lf 70926621122665)) (node (lf 3178861) (lf 122610042863704) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1206980094371930122) (lf 85766403686428) (lf 936830091722391564) (lf 1206980094371930122)) (node (lf 67623924949035) (lf 1116976278525083672) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 1117012562409111604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 909808494965243924) (lf 2023615) (lf 2023615))) (node (node (lf 1677910023) (lf 963877534855512118) (lf 1098959680724336660) (lf 1677910023)) (node (lf 8486466154191170060422) (lf 981870486713909276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 963883575726948416) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 122607492366386) (lf 3440927) (lf 3440927))) (node (node (lf 51129237020685) (lf 112160386777104) (lf 1098987168514752568) (lf 51129237020685)) (node (lf 43435743043599) (lf 9298167905236374257692) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332435) (lf 8043744299713359953998) (lf 8255332435) (lf 8255332435)) (node (lf 3211601) (lf 1004413780866187334) (lf 3211601) (lf 3211601))) (node (node (lf 58827831894059) (lf 1008916274136809488) (lf 909835983359918150) (lf 58827831894059)) (node (lf 118761350267028) (lf 1117010363385823278) (lf 118761350267028) (lf 118761350267028)) (node (lf 140754200477912) (lf 115455096930312) (lf 140754200477912) (lf 140754200477912)) (node (lf 3309941) (lf 14966161512) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 1098976173398310920) (lf 872488965)) (node (lf 133053390676114) (lf 1135024762163740688) (lf 1098997064119681112) (lf 133053390676114)) (node (lf 53332287348809) (lf 102258876825652) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298289549712696230074) (lf 12818137100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907356971112272592904) (lf 4496818222) (lf 972891874627551244) (lf 82209907356971112272592904)) (node (lf 516155) (lf 83570400428056) (lf 516155) (lf 516155)) (node (lf 778331) (lf 963882482657837110) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 122607492284454) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 112163608395811) (lf 1098976173398310954) (lf 48929945346057)) (node (lf 48933703852041) (lf 9297978754052024352796) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196226605860028488) (lf 1008918480139583560) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424565) (lf 122609505796152) (lf 3424565) (lf 3424565))) (node (node (lf 778267) (lf 1134992876326060048) (lf 891820483057057852) (lf 778267)) (node (lf 53331750412305) (lf 1116992771199516718) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798452) (lf 9298167937122211463254) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3391835) (lf 111057922941002) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 123158389325840) (lf 115454224334856) (lf 13355901063)) (node (lf 31339772796967) (lf 7895909108658213191704) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 138546787123252) (lf 16711885015) (lf 16711885015)) (node (lf 140754468946164) (lf 114355585286156) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10134659219) (lf 107214597963828) (lf 1098959680723828756) (lf 10134659219)) (node (lf 1663171) (lf 1135019266484961304) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 1116994970222854202) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244301) (lf 12818677798) (lf 3244301) (lf 3244301))) (node (node (lf 118757994471574) (lf 1008919579315667022) (lf 97863783120946) (lf 118757994471574)) (node (lf 12175328519692063694914) (lf 1134992876326354972) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 9150566955237920948296) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522881) (lf 114355585286204) (lf 3522881) (lf 3522881))) (node (node (lf 1564823) (lf 109955995041808) (lf 114356457701436) (lf 1564823)) (node (lf 123159329734856) (lf 123151745286190) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712130791) (lf 122608700391487) (lf 16712130791) (lf 16712130791)) (node (lf 3539297) (lf 122609640112210) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033271307) (lf 112160387129368) (lf 108858631045128) (lf 5033271307)) (node (lf 66524816023607) (lf 1116976278525034520) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930329) (lf 963883575726948404) (lf 136904298930329) (lf 136904298930329)) (node (lf 115457138689183988937637950) (lf 105013292875796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83417800140907063963435012) (lf 123151745310772) (lf 81370034962452) (lf 83417800140907063963435012)) (node (lf 98531217785703672605851654) (lf 9150593950447406153752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 981894675969933376) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 118753161895978) (lf 3375385) (lf 3375385))) (node (node (lf 12550627475) (lf 136347495825475) (lf 118753161871416) (lf 12550627475)) (node (lf 8634058123378647646346) (lf 8043708243428550230044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 1117010369023246422) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195211) (lf 1004418178778546244) (lf 3195211) (lf 3195211))) (node (node (lf 10805813401) (lf 1135009369000722448) (lf 891820485338775620) (lf 10805813401)) (node (lf 8929206034056095482002) (lf 13691125806) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 105015306240008) (lf 66527500640313) (lf 66527500640313)) (node (lf 3309933) (lf 122610042896472) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1140973575) (lf 85766403784732) (lf 114354578309132) (lf 1140973575)) (node (lf 104466155454618) (lf 918834389742698520) (lf 104466155454618) (lf 104466155454618)) (node (lf 138003407790235) (lf 1135030259721961524) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067569) (lf 945837291984273428) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838659603) (lf 1116999922186387510) (lf 97860561813542) (lf 5838659603)) (node (lf 48933166964805) (lf 1134992876326207516) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 981902372551442496) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1004417078058942514) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280084) (lf 1008889885857349648) (lf 945870276460675128) (lf 85837127663781805736280084)) (node (lf 114912858300615) (lf 100059182432302) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 9298122896727891165262) (lf 16846332147) (lf 16846332147)) (node (lf 3162451) (lf 108858027245638) (lf 3162451) (lf 3162451))) (node (node (lf 11142328850567594852390) (lf 113263388508176) (lf 9002983994349209714758) (lf 11142328850567594852390)) (node (lf 134154915709076) (lf 1117012562409111598) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389615723) (lf 6376095752) (lf 8389615723) (lf 8389615723)) (node (lf 3449251) (lf 134148204101727) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p35938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128c1be437b89460dea1a0c2b706810d1615b8344867f0adc19f43d185720f42259c49d096512c624e84b0a61707749855303854a4c0a29ec4a70a794bd625292f4a5a712a496952eb854a4baa962c1db25894a76347929ca59b14c496652b9857e4ae2960c589258149ce1599272a63f078494c529b853e4a6a949c2b525254a8e25392a2872712ac1c942d185760b42240c4a709010d8615f836086b70afc1ad4359857e0d621c6c4ab07190e2e255838a872312ac1c84251854e094212ac2a704a90a06152828084ff0a9413f43df85820f7a17bc2bd05ed106e254841a883312a420c44178952105a127c2a7049d094e153825285f30af417c42f5857a0bd2178c2bd05e10bce15e82f286bb0afc1ae44138952104a20ac4a9082912262538488890b129c2424483894e120a243c4a7090d0d7e15f835e8983129426044bf894a12fa262c4a509894c1e2259306a4db12a49365275854e49d298ec12d26371edc370c7ff0dc11bd637a81a8a6331c2416553178e4a1e3e3de878e8e471ffc391531582b6061a989c59d05961d2c3fb53118db61fda987c1e308ba04fa165c2b305954c3615385c30212094a985c49d0d1e12ca261c44f09854c260b19230a60f042c97c530583a21efc0bf86f18e821bc285dc1dd21754c0e3098280896f127425b5301854e042412750138f6e1ff63ff87fca0174c04801d00b02f205ec801500ba02605d48055301a01e401c0bb9042a5ff198c97ec66b0c7d4bee159802901ca1c2416552f9895217241758418a177127434784b3253e0ab2840d0bb210205d488a4283854a0a0a97bc1ab036a04da97ac45d03c6130a979c52700ba136c0fc87cb0e1b1ccc38652f18366070409b52efa5da077c0da818a842307ac10852ed83be04da975c61305054ba627e80310a36014c973c7d50d6f1ec435b45758102080a280c5010aea092426d81f30d5a1f2a142c2a505094b96152861305094b8e0ad818ca5c319f42c98638a3fb13bc28d4437880610da8f6c1e900ba07ea8eed1fd23da0c3c8ee51fd86360c0c8fe52df886234ca96ec4290846109c6a24c1b863613bc1654a639512298c96d8c1104d2306a96dc25d04c230f2531ca8914ee298c12f8a66a5b319ac33085f6a5af35946b9848b1ad54b5633f8638a5a7042c20b4287854a15fc2c18286a5a3009c16652cf835606d409c52cd83d2019c0fd42cd89e60b3234dc4f30a4e0acc0f4805d004e1a6a3a5c7b10e954b2e0d581b5027d1b6e3d886da8e1f0acc0bb9273252a1c263a686dd8e661b7230fc4dd09be187a365c3a903b61a2c24e854b0546020413687b30f72206c3f586f30e1e206436587e92592080c05180a50ace15a427f802f00ba007c29384eb03f61c2c38487b10ff21a9c3e28701001e136c0f980fd0b6e06a432f81430bf60a12964c54b0546020410052c78d060aaa962c49d0d160ea425a42c9856613cc164528f80ba4a3a945c4f125154b0e15e84ab09520be238dc8070e3505060a091e909ea485a0a0c4f109e647aa09ec13d035a0502960c0cd07bd092e150824aa57f1ac43a252bd8046007c84d529d853a4a7295dc0230591085e00e810d042e094a95cc15d02b20d6a95bc3a9073a27fa95ac7352567206c38752b18f6a4abe40786eca55b042c09f52ab8d1612742a4837b255315a492fd25f0ed11836307860d09d14a9e3088644a54b052423c52a38c2a0f6424252a1893a077494e84b5253f1cf43ddc7bd0f754a760ee82aea537182c0a9827aa533129426152978b4e190a0c8c589019a08720c7c18f03560642943c4db250e14fa94ac22d015e039a949c50300760b82358c8090d6117e63a182ca8beb17e433185f4a5231e1c40d86dea51f007c04d8074a51b1d3c3a142c585660b12945c62f0a7d4a2626d92878fae201c3e052858c5a167a941c5250a754a0615982cca4ff149c29d527da4961f5a93dc2c924f314fc93bc7470fb71fe43ed47078c5e167a352c6a50fea167a34dc1fb0e0e1a6c3a182cca4eb173408a82528ebb1d744038742a4e713d401482cca4e3161c30e821ea4df02c4073526d8b9a045420b526b83a206a425986f310361eca934c2b90ae202c41e846d98fc61b62933c0fb0b62499609892598bd2150637287bd100514f63088484898f129426344cb8a82132c29e47058a4a14fa060c0c1017e071a37ec51b0c93496437e46478c8e1984324438f89560e3a356c6ad0e09498e38187578f621d5a930c65f0ad2206492fc81b0fc94976403875c8e9f1a6c3a7525b8e9e496640387cca4af201c38352558c5a14fa3afc7510ebd1e163528784a4a713f416f47cf8a361a7e34f87ce8ea31a7c3a852518ec21fe43c1524f8a7e49363ae88070fad1d9633f85688dff202437f46a98d521d92925c8070df9492637e88070e4d491e3fc8708a48b13fc28d52438f7249063f586caa47f043c089801c821b0444086801c820b041c082801ca47b020405242ad853a0ab2544ca89247a099c12d8a7aa47b2a24649825915412a26132825704c62a2291dc0c32473160c10e5237835a06d40c65235957a35b42118d5e86bf05640ae835ea46706bc0db818ca0b70c0418d831720b548c63348661050948be334866102b60a0a916cd1f075227ba915c26304ca21c2914c6670cc2059c24242c785660b1a913c1dd0555) (ReplayFast.packedGroup 6 0x2394962934d0d964f729f5c5c50cf14fa62a883788c2f185c14185858b0a19e29f3c55104014f9639e87bb096d4f8e35486f2a7c3009c03c53df8c360a1299bc68d26e207844e69337055a4b8c9eec28d18554f6e0ef813ea57748dc20e92bb091606ac0ef8c7714ee108c63783d3090a19ac20b52bb89164aec0c644c38d26130a9bac29926e94dc69b88c5a8a9f0a4c2a753d98102028a9b8d37116294f5e24893d58d0212d29b8c9cd26e230f464081cd0d1a4cdc9ac828b053230ac64293d38c264f3e3498644a6e3273463e8c3d11ce23946409399190a4dc414593cf18554e6614c9398a7a31234322861118ed4f3e5c986cb258a123463b816725c94dc64e68c8118fa1a3c0e6939326b2123439e8c770f761dc49b884b6a79b051c9e5c60304f94f26156863b278f1fd439b53c5859e0ce29e1c7710f8d4f063e293bf8f161032956c44725594ef60ec8c3ca777013405253b980f2146c34f86bca66f1cec3f4873d0ee21b3499b53b781de04f29dac611276705749b253b183ba4d3299dd33b0acd4dc64e68c8126e2313416783af18ce1524041837906760db29b8c41d18fa10b49b8841f14ee19ac63783d325a54ebe0ed804d085a4eb625b931b02614e3e34f87d8a66f4e3c99b53ab86760de29d4c61126dd4e9e37086c8a74b490c25b53a383c64a629d0c2ab273f4ce4098539d821a09529cdc08d06f54dc663e82fb083e4dc41de5399839e12449c953978c3a12229cac2d50b7316ec081840c8a9f180c0a3829f09221a040e8849d0f661ed439492af0fea09f413d817f030218ec31c922700ba149c2b980af0a761f5c92b871b0df207e410885b90a9e1f0a9c9c3a926994e460848252a69315249a4538f876a0ec46268c670a924e36041837b061e15a29c5c08127130ab49aa80a2a70f152c9ad9385a67a159a9c1c6e102591bd695786f48de31bc440b5381859e0fd29bfc2cf06d11fe619d83490ff231da9bec1af037a04e29bdc10904a94de61a48482a6474c8c25a537781f604c29bac68305594dce0f084c4a6e331bc1a4936f87a612029b6c54906f14dae0a4848f26d3180423c5367889e13029b2c349090d4d8e0ef80ef03114d861a4935f82ce1874243464f889e12fa2b5c2e5072219cc20c45658ad6193c2b2535d83a212d29adc1cf26b31a341565357859e0dba9aac6cd0e794d4e34782aca6a31a6436980e4a69f1eec38b534d8d1e0ab49a5d29f09694d260418378a68f4904052534587da0dba9a1c7e90ad14d063088486a67f152416a837aa67b1cfc3f7533ba66612da99cc6e50e790c9616a8324a66f0e54052808318ce0ec462d5335896a4cce3dd87eca6634a5c052532f8ed21b1a996c1e308a64a62995d2970ad14ca63c28748a64f180423b5325837a04fa991c63b25e71fd43da52e9a58a4b6e92180a4a58f1d2c379470d8e1a1bda95dc15d18ed4aae35587b2a54b1a9c37952a183521f1a94bc6cf0fdd4a563f184daa50b0b9420c47f98c021fe293dc083014949ae08a85cd24da0f5412980cd043d499e3409255892212ca929c7310f7d48f60668589043d489e31c84f10c751b2e15286ca8bf313d42fc4c1b83d24bca10bc2a7042d209624e926a90470acc93d450183ce1402410c30f25d1207e2149266903b13c4942481b89e2495240cc29d2541203e1ce92aa89871294261480d8046306a2bac2a30ae9202612c92da900f0a7496342cd85660b323ffc2b325751c3e014870e8ff3127c95247eb856a494a3dec02925291ec63489296855f0a741574201854608020fdc1e903f507e60f481f8868f0adc1a347a383b248f225ac49d09690b6e15a82da85c30ad4170424d854209320f9c1e703e507c60f381f083eb079c0fa42038546080a1a1c2b7068507fe15181fe842707ac1094741853a489a155c29d05550aa614e82a8879f0ae41e742dd856a0b7216fc2b505bd0b8e15a82e287970ae41e543cd85720f3223cc49f08f10de6251837888eb127c23a46e98e821ba239fc7410e7d1cc63a087308e331d0438c46e78e821b9a367c7410d9d06a63de81a88ddf1ef437747718f7a1dc2399c7bd0f451b363de86cc8dcb1ef4372400f8e66003a362c7330d891ae639986b88d4f1ec435347ad8f621eb23cdc7b10f351b0e3d886c28fd31fac3f4476f8fd61dba38ac7eb0e291c7e3ff871e8f171ffc3c540bd901e02f23fac80f10191e7e407879e8e57203c39547c390361f0a355c81b0d551e7640d879c8f0f206c3c3476990361da2394c81b0e511c8640d87208fc71f8c3fa47ab8fc61eaa3ccc7e30f3105563fc81548f531fe43d447798ff21de23b0c7f90ec11afe3fc86be8f2b20243ca477790121dda37cc8070df11a6640386988eff201c3bf465f9042197a3e5c8250cbd1f2640e865e8f8f208c32f47c5903e197a3e1c8190cbd136e3e384da8f831f1426d46fb8f86136a37cc7c109b51bde3e584da8de71f2426d41a98df206a2374c6fb03511b4637b81a88d571bcc0d441558dd2055205ec6d10179003e355800e8d4f1a9c00746a38d46003a350c6a1001d1a7634e800e8d331a6400746ed83a2127425a87b5101e1bb40a3817f101a180c31c87b310361ca4116827aa6430dfc1b7427b853e09ea13ec29f04f911de24f8476880f1284203440b8942102a204c4a108111036250840c86fb)) (q (ReplayFast.packedGroup 6 0xc3c27e94c780620b82a62c30109fa47f2a61c74b250153062bd80bb079d52fe538848b14f152f66098a6904ba30ba98bd317081952ee921947ca973152c2b35477885251daa5bc297100d52d614f86030f8552cea598c2f051a3082a59c291052e32d2a58c28d020616ec10382570496201c3908734a95f1a349c4c1d9271152b639f87ca93ef52b4a578d2b074227daa57c3a9073a27c2a56c9f91a5a0e7c6a154aba9560e941cb8a0ca957286c1cd8d788b0b161c2c254a983c6042ca53d299294b198c20c54a38b6210942f054a18a960e9c2b4549f835e0e3aa4ec1b50911526e04693e8a83b122c300868103a24f5c14d941ca857076c041942b096d526618b91fca92f00bc0118053257e0b1aa4ac2cf08ae0ce2a49c5b101f61a1c0eb812d0dbe1b843c387b7081a12dc1698395066552460b3861d090917ce34885a70be5523e34a85f2a7df075c02683a527dd523634a931ea6ab4d54157548b887e4d92a44c147290f180c13d54858d02122c25a54838d2a4a62a40c68f28f948a60ed839f245151fe16783fca8fb076c1d284b6a8f716ec081824ca8f312440c0547781f616c4205472d8e461cb231ed2f30c79369621784231b4951d61f1841a96c70e8c1cb8b62a8e70e745a4546984c203e496fc5b304994b7696e8adf1556109456752dda5ba4b7c6ce5465a8ca51a2a38c42d0856291a83cc17902f641e2a32c42d28c951be08a841aa8db122c524546b83ae04c2a34d4671a6e10bc55354678842108c55754658856107c56954638b621792a30c42f2469517e1e98412a8bb03e407d8c9ea75b1a1c0eb842f2759516e2478344a8b3075414b868304c60aaa99bc2a502b6071a94dc15b0509363e026933688f31804347815308f21e943ce873f0e62202c3a0929b044e18e20abc1570039285650a8db3145a0e7c6c74a15942a0ea41d08d8a942b28a41ce8a14a82b040ca0a545787523512a2ac27d28a20ab2a29c27d28a31cac39b49cd939a0b2a9a9c1dd26a5513ea278a08a5d7056c975544f9ada0ea46b8544d84ae2762a25c1e125c551260ec92c90d1a4acc39a82aea88f0d241b25445810607341cf93d72887490c0515441820616ec0d48725049550fe075801ca87b1e141e8543b83b6127405286c724821aac3dc811b096d50e61e98416a557127421180fb255612daa16d42d02c20862a1bc02f03e550d60268130a85b0644a16821aa86703640e5817ea863180431d53ffa7fe05faa17cd6d09222d62a16c587090950ae1bc94298ede1ee29b3c3b526cd055e0ab80ed0311509e103929aa84b081c13d542381860862a10c1150831507e0858418a83b4bcc31c53238d024c8a1a8c35128370f4c3358484a8330b0415f8482a82f06d49b154158b76092a1a8c3d30906105c1a8923ea8270d440b28486a823041409f540f802603c2a06c34928094efe9df876ca70703ec9c1876ca8171ba43b954098dde05faa03d32f014950163308665090e500e0db838ea8031bc40c053ff8dde1cba9fec02f09fe4a92376c4910dd94fee0859284a7f30a7c39486ab04f603cc1028252a7ef06dc24353f58d3e1bea9f1c37b06f213f49f18344a73f1b6c385536587a649b295dc14b04f53206362874c98fb07ec01786a70e1531363b086a0939b146c3fcc69f0e89183e64089cd0ff2183c1ca83a9074e31f46268c8583c24d9a63bd39f055d185e152861698cf1b8462dc739055d1fe63fc89cd1902183c1ca83a9074e31f4626864f8d26193a58ac61126c91fe66428c5b139a320430783a118ce0e9c6268b15072a1fe42478c77187b0d249bf47f98c1e0e846338b15187a073c9ba873d0e660e543fc836aa36f042409d4c2b87e6191a5c9c15d031923a634984c491cb0fac2424409884603ec25b84090f161eda307cb930c1e239462d88e7831e191c1f9836e91cb32146408c3d139a07645c992bb18fa316c0f086830c1e23a447388e5031e063497184c1028605740ab8159185631dc1468603055a424c39a87370e761ca43fa87e9253609f49fa83ef07ca017400e86370ace46848db802b09ea15cc2a28547004e02ec95252bba5762e4a9e8c2ad03024d36377873ca453020c0514b9398b64fdc6428b1519022e4c307934518fa48a461e53458d2612fc9a28646a45327340e6860f11ce23949a6828b18561b2c962848d27a205e40bd864718ee48a41f59076a69b183c849934d02ee191c1b783f321b14fde61e8b1519021a0c14c860f2126316c8dd817721b24fd49c38b92a7eb46ec316836f07e647029eec69326e54f2e3c387b3096d4dc60a39370a77b055c0ac801ca6e30a4c9e5533781f204c2307cc5b139a4ef43078c8094ef4e9c052460f94ee0ec49b8860f190a4cdc61e460f83c206340ac815d0d26191c322860f06c24f729f8c15b25c94fbe25b931b02654f760c78c6f87e60db253bd3dd18fa32044e69371172630f4642868b03b605a40c792370c8e4fbc25b841d27e2077c53b842318de0fac20b93f38cc619ac32253f1883a48cc91b88e9031a04fc0ab815914ee00742168423008231341768c6ea7df152c3d987b9256649043f492c927b21e8c2b3856900ba149c00f84eb00f214fc9f6c6c50fc14f7663e93712577320434589cd03b6239c4728b93187a4f7495d84b70f7e1b2c39f8c2b051a4d4a9eec1db11ce) (ReplayFast.packedGroup 6 0x56147e186c11f3a3fdc2928fe92b37547472955998a4a119c19f5585ab0a07040d983e907c204e2acbcc571612123462a5595ab0a07040d983ed07e604e236bc09b06e6283a360ceeb0dae3f0c3608e8f07d20fac7b58fe91ffa13d4729802725021d1c3ed951f1fed3d3627183de8d83394c0128eeb00ba12a425382bf0dae3f0c9608f0b015e3fa40bb80790d821b6407046d79ca6561436b8e8f1fee3fa4a36866f094a06ec25380ef1e9a0a14319817b19aa2c5c1448b3eab27030cac8c583043d1b5e7fb80250162033c1e0958f2b22564c7b583ed01c21b5c3d48ffd0cde199c0d981bb09563fa40c4863f0c5a12645ad836328fe2d8c7d85593804a02c415c870925a156460679585038206cc09c558f82ee3fa2ac6c4a9094e0f0c2b98fc325823c2a045c3191c0d021e043808b0d31562e33384a50cea3f5c2f794deab13122c54d5587a78e18daac2cfe928da12942538adb036606ec0c655838952129cab355818952129c25582f105e613740088360a8db19bc33386449e634c442cf4adba8da3cc456b849115b53cc6246848f15c12dae25284a9094e3cc45b58acd159e3fa42458ad52b06169cac08ad2ab0719bc3338642ab0329bc1328a98a957129425583baa7cf02349f34b6b838206cc5b5813b08ae52aaabdc4a9094e35642458d60a957129425594ab077a3ec25b5cfe9038206cc077958116d655ec7fe83f1027d55ee33786670b1618fa5b5d57b0952129c5b5558181de3fa43378667094a12a42538d9316ce123c6cf958107e218faac0c1c1036604faabfc1d12afb4ccc25a4b6b9b3212345b5557b8952129c245849116c91c2638480e0aaf31e543a254ab894a12ac25494ab13e634cc1cf8d26aaef02c42b892a4aaeb1afc35955738d1a15240ec83a12ae31ab4157556f8d160ea49629333a66615a2724c6bf0d411d9e34682a88d5b4d0c39d451583ba1a3c300848b052e52dc287d3c70c7100ae0e084a5095206cc0158425085610c409f8ace80570bec25484a709563f5c6fe850f0a2a0c3c7be82f305e23ae401580110026137426f81e706c20f7c7ca8fbb056e3f4c7ef8e4908ce149400f805f068a1d9c35486ad001e1bccaa080b1017615c411e8e871e0a48ec7f2556d818a0f7aab5c42918d555a606180f0aacf0b0496055658d264c7aab1c5b101f61a2413482af0e721b843c587fd02625586206830f0bd1557e30e816705094f263418601279155762bc8603042551ce80985e496c72d8ca398b42a8db2904a368a42aab71fe428c54d5862e13bca8754d3a9aa534aaacc03b03e1555e26983d0aaab1b643605553a9b20f2a944d2892a9155462ec8432aa9f1844240554d80be01d2aa5c5252a93158429d55478c5a124aaa2c05f0685550e27e830f00620b7a1a1c52506851c1e11a870702ea1fdc36d926eaa8313fca1b553f89fa0c3c28d553d8642158428c553b8dfe1a72a9cc5cd28dd0d76008835ca49f017c292924f068554de0b1827eaa6b10c45ba5533855654c6a7185e4aa5f4dd43558734a7a3073c9e8552d817615ec1e8552b8246014aa71c73f1009335666a8cd7091a2cbaa61c7e30fb949ce34485e5100a1cfc1574edb8d120aba019c1e700c200cc0074ecd88ce0f42765c6d90e924a0272ac6ad0e9938d634c86d29c2b530c70a4e1ba4e638563ef853e83df54a472d95272a52395415382a5043608647158e150ada02a471a8e1b0ce219a432081ef1d9a3b6ca718eca83df08cc29381ef0c5e38c20f7c18703ce0a9c5ca8c3f183a23b40f7825f0df21fc42cc54e380520a9411a862f0e0e30b461f87f70516538aa92c1212a4954a615282a71d7d549e15282a72845549618d92fa9c6b549427a8e34aa4b0a941538ebf1cb549ce3a592728e0f15c4383552386361ffaa90c5db0b3954563ed9514aa3f149c40d551d80be119c1a2551b82ee533aa8cc30f29e1544e27e85612a25545e3ed8ea6aa2b0d1403c848f0e093a9e38285251d4d544e1838518aa2301449738518aa1f177c28d550d87c617daa85c05f0685542627e8518aa0f13ac27e83070ac214649c7853a8ebf1d7c1a155058e161b0ca67550384de3b32a80c05d1d9953fe01182cb257e0142a7ec7570de553ee3a182ca8d4b1a943aa54f980461d343a286b90d3e014c13091fca9ef0c6c8fe54f581f6518ca79c541025953c60188052a9df138c2d454ed804e0b2c64094cea9d700c40908052a9d3017403a53f5a7ea146aa73c5270df15396a6f8d5b28c22ad2a71c6db01cd538655e94dda9ba3292a6fc401246a10842148ab8a9bb09741308cf2a9b710bc6c954d98f0a1d52a6bc4231b515356214842f1435534e50e8983084628a2a68c4a3011a06a2a2dc7510d394d364b7825f12e53b0e3a787ea9d4f017ca2d80789d434d340bf4e9d824e014a74cc4fd05b5397e02f80789c370a941538221819a16241104dd781ca4c442ce4187830e375c00f8e1a830f3a6472f8ea71d3a06fc15281b10372375c09b8ea10242299c532828b030e28d274ec2a5054e08d41148ec31d3a3afe2c1821a9d570a2c6164e999d7e0a9c15294231d3a3aac74c8ec30ce20a943348ea70c8208ac317826f1859533e02e80789d573afc1f98eab059a1d0c92b8e1b1d4e0a9c15294231d3a3a64a66c26f2997149c8f64b03960a2c0c1468b16a993))) (q (q (ReplayFast.packedGroup 6 0x39ae01a8f671ca6250c276851a9ca70c6c7004e07806a3fc427686670cea0fa41f78fbf0bde3f4c2ec8e0706463802703c943056e12942538dc71d7638040f3802f0a361f343ea86990d6e0f14a6b80529b8f12a469b8b6b859e357a4f8c01f1c01250e27f8eba8d831b047458e7912863a4a4c9c4672a59250e02f803509d614944a18e8107ce39c401392810e861d343a3925d0d8a54524a1c5252a3a49743eb803509d61c143d0c6331cd51b0601a83f307d60fc43d086c10a4e250cac9826d23da1a6c3858f5f1eb23d9c354951c9287149c275805d03d20fac1f9899313e23d6477e80272502250c3a649f193e23d7c233951d0ec61e14a968efa93e3009c94087430e9a1d1c92e86c52a2d264e7b38f070d3609bc7a3494387d63e4415c80bb001e3acc0178df28f4b030c10f47a19da23b5c77384ef004e4a043a1874d0e8e497436287db1d4e3bba368c5cf23f91b061b68667094a12a433a84a71f423fb47ef8fc708ce35646b184210bee359a045c17b00f100d64a186d11ed6394c159803525a23fda01ac0351fd23a3c3a686c50f4a3baa01ac7a10da23dac7298027006a1b041f583f11f863fa47eb808b058e1d0c3a687490efe1b143d58079092a002c21183cc92871e843688f6b1ca6009c01a86c1022e05a44a18e8f07d60fc40788fc31fae030c0458f0b058e4ca4a964943ab1e394a444c74d0d8a01e23d0cfe91ca63bac02e87a10da23dac01382c70e9a1b147fb84f30a4e01e424788228f4b394c3688f6b004e546a3d0c6d11ed6394c013803501163f5c1f88fe91d1e05dc7758ff70e63533c64082cc8da300d436083ed07e63f5c74781231c0d0b5eaba8050842700ec28182de83fb15c4798926e808f10bc6be4035806a3dac0238f9d03fa011c7ce80351ed61b0408b8667094a12a433a8fd70bde084c1b18b6a8427381c72986c1022e12942548fb10136534a0fece071fd2394c25281b3037612ac1f78e8f031205dc0fe8fb10136264c4cc8991072e0b3c4c741fd895212ac1b1832d169e2d44ac08b4105aa3e12023ce531c0e007c01a8f6b1ffa1b040d981bb094e0adc02f81fd1fd2084c19683e107de3f0c74781890ae2119c058817711122d141e880470f0a1a8a109c6c11fae49e409184671d1e0fa47e141fd83fa381c72980351ed63ec404d83731f0a0b5c7f4846704263f0a16bc4a5094e49e45108329072e27d2109c6c107d23a3c09183e11fad07f67038e53006a3dac36084a50952129c25581fd1f62026c5078a0d1422108c7eb83e11f86119c7f441fd83fa3e1401a8f6b1ffa19bc33384a9094e12ac19382f305e2004c26f83df1fee3fa431f8fc30c5a119c6c341fd806a3dac0fe8213006a3dac15b8e5305763ff433786670952129c2558ff71fd218fc27885252a8a18b46bf8d870d52250c697958d05ae1bca1dbc4a509560eda109c0351ed61b0408b84a909560b3c196958b1a9d07f67038e5309563ec404d830913e20b3c4ff41f58d421d84aa24035806a009c72940b5819e0ff201ac213006a033c1e082c307f9018680985e8806b3ff4109857109ea4a043a487e3006a1e842cf40358f4a3ff4109857107821b4427a92810e921eac3a1877f24960b0c15986c11b8e19bc33384a50952126c13385931fd211a477580b50932072c1fa841d0e6207a407d85b1078a04b436f87870d56103403080350d3102d62e786c1022e1294254842f1fae118ca4986c1085e1a1c0eb8dc709360f3c00480b5025a1b7c37286ab100617a42d785b31d7a07f40fa4b6bab1651846ad47a59ffa084c2b884f525021d243f185970f431e847f442138da23ff427a92810e921f8c3a1871b0e9a1b046e384a90936129c7e182c125823c2c2b980331d1e0f947eb8fe90426165c3d0c62d1fed084e7fe86c10cde199c25284a9085210bc10985930e6318fc6cf4213894a12a463540338ae61b7427a82b3045a1ef4057859f0b3a072c0a4955d042608442478477052603e43d087a50e461cc4374946900664f32368cffd09ea4a043a487e30e9a1b743a1871b05661b046e384a9094e2dac7e182c125823c2c0f585731fd249e41f28e8f045a1ef4057859d039605b410880870922167a043c4a50952126c25384ab1b2636040819477010e1e2c36852798d82199c25284a90cea129c7eb85ef24f2535c6cb5279894a12a4253842929b52dae7f486c11ffa13d494087490fc60f042b887430efe0f2c1e880b116d63fda91dc5cf08c52dae27a82c3022e19bc33384a50952129c316863f1b56167c2cb83f50846099c2e7949308c51b063608f9d1fee14945b58f6b1fd249e47e184672b2a48ec7fe857107a2002c00283450eba0b3291dd2791f863fa43608f9d08ce2dac7b58ff72b2a54b4785943d1d1e561491d55958a4a1e0c3c287610e920d1400182ccab0b070433a8254a87b2dac7b58fe924f23f0c3608f9d1fee149401482cd0e864974acd52799fd23fdc5b58f6b0952129c16092c11e1649e47478029015e0b343a686dd01c205dc72952799fd23fdc5b58f6b09e61b047ce852507d60f947fe8fd70c5a022c93c82c496d756547fe95851f8615c43608f9d16d60fbcace8fe91d1e1d8c23380b128792daeac28fc32b2a3ff47fb86c11f3a2dac3378667094a19d42538fd70bde3fa431f84670c5a36c42108daaab3b) (ReplayFast.packedGroup 6 0x177c79680350bbe3b2401a85df0a4e00aa444c52703d213ac15982cb0e861d1c37c87db0a1614ea015c03509d63c6c78a802b004e18cc411475d89d63dd47798027062e149c41186331ea50d9e33a83f30cce0fbc2f780350cde07040dd867506ce0a14314c25528450d9e0e084a5036619d4255825306ce04fc50a8a631e3e0d8c1dd45d7803e2082295c0351d2614ac27784ed13e23dba295c03500723a4c4a98fc71dde175c44484a7095614ac1ac85210eba3dbc01394fb03d218a23aec4a709560d6c008835909ba4b0c7c4866f0cce129425483f307de18fc7f68fdf080655ec6ad452b8a56007c706452b806a00e474985d70a560b2c7b785d706c63ed425284ab0eb914ae74985d70e8a1a7c29588890a363cd42ed89f187e64002295c7450d3e3a4c2eb88890a3627c4295900093e30fc47ef85df1e6914ae3a2869f0e86254c7e382b91dde07a42eb88891b92126c2b886f90a5614bc28d85190d0a174432f836f0fd20e542b349538bae22241f483e51ede0fac7ef84ef004e0b2c80087450bb21f3a444c4ff1d811d7616789f68d83005c07846298572495c37c91ed0af615c41368f0d2b2640022ebc2fb2b023e2418583011fbe0fbc7b7452d8a4e495c37c94cb0af615c41368efb2b263dd2294cdaf091a36d226ac7f9059511ae4449280880f13fc01781f0867b0c6ca7c42d783ba1a3c157929f261505ce64082ca80eb0c6c6ea4039806a06cc0dd849b0d8201d47458e791b76062474b82b700be13b416b8e71004e4a043a1874d0e8a492c92e86b90d8a1a7c1ff841d0dae00e41a284d50a5214b47318dd5005e0c6c0b9869923fa014c0f980fd0ba2176c2eb8ebd025900e636b84ed004e4a043a487e30e861d3c15b8dbb0952126c253846708d63a0416092c11cce07ac2b986290ba2175c37c8529067a1f1c3c7875d080e102c180803905bd1d7625284a9095635e42468b5c8daf13fc73146298ae6165c3168e9285af3a5c01a8667094a19d416b8e870bde176423486250b3a0b3c5ac848d1ad918961918dd48b3b2d2c2468d4488d3129425484a71b52365c6b3841f059e34fa16bc4ed07c23a04233857105ae0cb42ce8e7509fa11a22cec4a909560bc427b8469801a149474942d7894e39f416b8dd50642167216bce7d094e12ac1948e750dae375203ac6c113e201d416b862907de0fa401a86670cea17bc31283e9094a12a43ae846712a611a416792351ada03bc2468b5892a70c8c6fc475d894a12a42538da91ace365c167841f08d1189624d84a71b8a3f947dd846712a618942928fde8c531b0403a803507de0d9a2cec09b13e90d9e7758ea71fc90b5e01a8fa50b3a0b5c2ec83668b3b199c33a83ef0bdd0b5e01a82d706cf0fbc7ca42d787d23e4420e82d706ce11a41918df288d3129425484a71a7e351469b9467091a03bc5a5436789520c9c7bb840316d50b5e7ca84a51f1a0c742578d45059e35b203ac9f10d8200d42ce83e50c520acc277802705ae01d47c88fa50ae24a043a183670df207a476b436789fe3aca03ac03509de0acc1f2849b00be11a46e18fcb06ce0c6c40680750e861d343a2924b24ba1b1434f834502e63adc27f802f2a8207c4a4b851b0a3216cc2a580f90bae11b2234c0272a3a1d74940436787ca37e216bc59d07ca0b5c7c885251f8d01d601384ef25021d34362807485af134c26789f10d8216743148027006a13bc24d92810e861d3c3bf8ddd1b823e946f9831b08d254b41e583d10016002405c836705ae3aca03ac09500e91826a05837882e7009c0b9809900e50b5e18d87432496009caa081f105ae53e4046944086cf129c2558d512a860d9c69444698636370401384ef25021d1434f87432496133c24d860908d23acc017954103e2525c28d94ff0a3216cc2a580f90bae025404c92a086cf3ddc19583669d7b1b9c3e54ddd8d8214946ee90009c0f0e7c04181db274a02926eec6c113e21674314803508ce14c42538e071bba0c6c1b68d1c9c0f1b044f8859d0c52009c01a84ef25021d1434f84cf05f6146c29280350bb63cd2314c0351eb23dd431485db1e35003623382b72a3a1d8c35487850de600341e84dbf89fe3aba16bc17301320b5c03946299eea0f947af8035083a36fa312c4670ae213b415b951d0ec61aa43f187850de6165c1e583d109f213ec27e86250c5203fc9e04dbf80be13b42338571056e36fc24d8ebd07960f4400680ff1c0e54743b186a90fc61bcc2cb84f909f613f4312862927813af63c18761068a381e2928f6e8b3b1b04703859d1eb111b6236846b2541167601a805f056e37b400f8eaf1ec60c8c7ba85d909da12a425381e709fe00bc28d87cd0fa6492c34c87e32a820fd416092c11d1e3bec2b682090b39381e36089f1006a3af47038eeb8bb617647944e07804e13bc94087450d3e39ac7034ebd806a3af427f8ec49d7b00d47f2802709de4a043a2869f1c0e3a9e2ef8f389cd713bc26884ff1d8a009c94087490fc6165c3168ec09c0f009c27782b30952129c7038fa525021d0c92e8e6b07ea0b049608f1103d61be429290009d1f12a4253956c9cd712a425384d30ada5474ab68fca9c0f009c27792810e921f8c1fa84ef0952129c06283df0ada165c31894991e8527c63608f9900be00d47f889f11c0e3d9c27692810e8a1a7c73585db1e59)) (q (ReplayFast.packedGroup 6 0x3a7c05780cf094a06cc0dd8e1d031205dc5a3842301c105c6043841d05a605c419a43cf805214aa0b8cebb079e3acc043830b083a199c33a82cf0da20fa41f98eb70bde05c42018dc68da3376420e8087038212a40d984a7007204e409186d107ce3adc201846715991b4620e8667094a12a433a85ef02e248d21e7ce1d00223aec74d808706160f3c75784ef00520b2c3a68e1d0d8a546a1e7c0cf1d7610740e084a5036606ec70e818902ee0f3c75a83631bb204e40918a3c879f12bc1678b5482e33b142ec8eb882db0084a754087810e13ac76040879bb214ac04381211d45021e04381711d720f8475b82bb02da3b143ae8dd90a5600842c48eb11d760ca43d095810da63acc3bf8ecc82e3021c0b68ec50a56376406781c10cce129425481b30cea107419181230bb204e42f78aaf0dae2b4a0b6cdd90a56021c1f68eb90246008475d87a10daa1a7c6ec83230c4a146c2ef8ea2810f376429580211d5e0acc406874d0dba05b475b808707c63ae475d81230f41021e75782b31bb220343a487e30e9a1d0c18d852b0042021c75d416d9d5e0acc6ec880d0e8618940b68e9f03d615ec37c8521078212ac2548eb10e8a1a7c3a686c50dba1dfc38d852b0b12008406784a5094e0fdc75d841d0da21e844c98117024204647598463079e0d8419580d900b2387475a809b00e505b675782b31bb220343a2869f02da160c368946d0b5105b61e080b50a55021e76286dd0e363abc1598589019e36f4254849b094e0ff416083c125821d7474f81eb045a00ce3de931325f6167c108816d02e200cc24880868f43162407081791d511b466ec831b0c4a1b421e7c57b04220f3ca3d85bb262d162605880af0f423adc2c48e9e8f4312a425380a901620f7c75b475d8952129c2b885730eb9189631284ff0f423a7c29582291d511e8627e84ff09ee3a8c3d08ec50b06070433a8eb104aa4b0c009821c8f431894119852a8eb31ac436a46258a5613fc75186251d72177c33a86670bee070425481b3094e033c092813b10e21d6405880af0ebb3adc9608e9e8eb307040d98625019e04ec27f8eb91d46049433a86670bee177c2528adf09522b4c20f8aaf09924bec6df86d7859e537a312c4ff1d461b5cac18dd90c4a008475b80b10eb9189631284ff1d46199c33a8ec50be2176c30746d789fe13f4751862b0dae1d64758475d824213fc26484d12a4a03946df86db07da1fdca908ec48eb313fc26484f7095212ac1788e9f1bb20bec19480af02424bec6df462b819e14aa314d24b0d5d18961f880388b3b1ae43ac45978b2e55ac5394597884210bc537452d83d213aca73452b8cde199c32280110a56393472c86331c6514ae01c80110cde070425281b3037619d42538e4d050a388c0c68e3319aa09bc3148e288a53098c234c12d06cf4ce415540758a522dea01cce190023004401c8e871cca14ac01a8e8b0a4e1b5c27583671d2e0fb4738802700ea1e8441143678a4e07a44fa862d1ce20f8474082b9142900e6008852b006a19bc33384a5036606ec33a841d00723a5c2f785d91d16062431f862d07fe11a46ba8625059e167201cc0110a5600e473280350dae13ac19d8e8b06ce3a041f38e71004e01d444484f886cf14ac0088e8b036606ec0c4841d007200d425283c107ee18941b38e7d0ac212bc6b582cf1a850d9e25284a9094e0d8c16883271cea100c6ac8d5b091a2d42008c52b002200e2015c7f923f900461b3803509d600ac0088ee71da20acc2968ee307ca3b7496887490e8a1f8c34f85970ae207e22cbc035190247f4a6282fb2b023b4a296ced1004e13ac27c84ff1d3507e63168596802300ac1b3803509d607a469b801109ae13442b68e8f13e207e43158f631ebe14b43e6851b05f60c2cac08f568c5715b474784d109d6009c27c8fbb0af63c14ac9826d0d3513e618b84d5293107e67f2875d1fe1004669b802b06ce00d4275866f0cce19d4008863f0bde07e45b58e6b128507e629381e909d636fc7b38f750c5a259494340118a4e07a427580111d1e07e47af8dbf0f9e0ae429695810f9a0bec28d41f98a4e0174275849b004e359c27c84fb09fe250c75c83170596208c34d87430e9a18ac313829f24ae1b143e581f929d21c642ba40118a4e07a427584a70956137c271858106c2004496187cf1ace13fc27e8eb09acf13ac5b547cf9ebe36fc7b18f5705721bec18587ce9a6f0d9c01a83e513e234dc1f88f749a6f00d41b383e513e232042758b6b0ada0fc47e5857b0d363c4413687a4990300d427f83f11d892dae159852703d22daa4f8c52703d213ac4f882b313ea250c7df857116d74b1c96849f18a4e07a42758f5f1b7e2dac7b3402b86ce00d4275802b07ca0fc44f88ed11ebe36fc7b38f7503d2149c5b5c2b90c5a28562b8928693e30cec5b589f11de6176c76449f1804e285444489f096d70bec180831b2b0237c2444c52700ba009c27584a50936129c255882311120b2c31586270b5a1d0c3a6874724ae1b143ed94cb03f2533ca7495490a760a7c2478491010215646c093c327d127c67f88e5313e1285601383e513ea3efc7298571111100ae01a802b0bb23b8c7b18fd313eb0acca8f927725a100ae01a802b1dc63d8c7f2802713e20bec18095811ef927c629385cf09d6208c444862112a715b42d4402b806a) (q (ReplayFast.packedGroup 6 0x52431c86f102fd4dd607d8f90a69b0ceca4d52d18ffa1fd49684edd84d23b72968c59325a14aae16a85bb25554d2e07d812a9c93392403c533fa9e6179298ec687096d4c5e00b8013012518f634385930c794c4e081840a8c7b124470e829b0c794c1698284b4a5a318dc32985e4a587036409652c19de63fda956c1ab09094aae9df837a9e6b3cd46a184311b654a469488130a513124414c8ecca4f30ed425f527788863772937c0f91bb14966358869ca4771a3c9a58740a46b16c420651f98d1612da126c723049947760d0837a9ea747747a951db885a10bc67250718b6609842f4436783aa036414a8367025d41b6319862f2331418631187c2a0b70f4c2315057852a3b322a0c1310a821792829c11504a9413e22285f6a003272c1cd8c649ffb10b4a3e4ff78a0655627f4c1ad08313f5e0e78299100d3f2e3cf8736826710c4099418581b204a20c1c183032606120cac43b263d04ce2f588030dca04be0998195025d3f1e0cd817e8ddb1a043764fc39b662b8c2118da09f6b2a9466d82691a453ec62f884629f4b274412d89bc9f431a247c849d993b24d341308267137127664ec860f04b2260a7ceca9f04ce344a7c8c1d527413e2634380609f0b4afc02b4f778b6649646c7464989fe101c32485189eeb07547b7c2ab1ed7538c2f44f578b2651cc25b4f53a0da416c8274f43a0c241c4180905280cb164c33e80830946074c2f288030ff61b943b881a9296a1f0c096813106f202b4032860101b2036c021815582aa1a8279ac42d085e3522796c1d7085e16cc07c86871e593cc61e983f49e5b12dc3db822d8dc21c8c3fe8dd9025a08b42f24f1f8cfa164c2f24f118b6603e49504f0d8d0e075c21784b69e1714b43e64efd8d6e1c2a757c0d91d5d3bce381875725253b2621493768eb70774764432585aa0c9420687870eb53b760ea8edc9ddf07740304eeba63a12da771c2d50819181630283449dbb10bc7644ed781860872769c0c101e13b36985929f0e813b2634793e50e8101ee2288455077901862158061096d01de2d985e8800701ec00180769d8b4afc3ff4ec1a02612da75ec7fd0fcd3ae6064821c9d6f556c1654eb58ff617922fcc2b30bf12a9e1d38aa689f313bc27c4eb389de5492758c45129053abe21494f488f30a5c23c4ea983ae4aaa10bc4e7042d208e27988229d4f13b4a9041f989e207e25b5c4f316d53a8e275953c9d3f1094ab1470789e21c1a74dc4eb2a913a5e21693ee9d270e7ca154e8f83a251e26c7c1d31b1d3a2e34693869d0307649c54e7d874a4eba376c2910dd936f61d28dbc9a6f074469b488983b6222236bc4210dad39e627f94d49ceb009c9404e7189d6544a735c4f30e09399e275954a9ccb0a8ca684e6383b24f6272cc399267d394e0ed93928223044412a4d678b9a359a719c447295138a614994889c47073c9ba4b9383c22e4a70ec1d127ad38660f192ac9c1b0acc96847418d1e1d024f8c3b113e137e6228948c9be713bca914ddd8b9a50826ecc5b30495375625a942906f5284e1e98dc893ef284c4fb4dc982ba12126e3c1e10981371601f82f2944f06d40d681889427284c513839b074e3622513ca1314220e645134a13874a0e8c1cb8a129b8700f40e34dc19b8228141cd8d529b830e941cb89fe9b7f36fc1d283a3140d36fe50283a71ad536f61d48d2086fb02342a8837c85fb370417e8dbf061e36f217ecdc105fa413418390509b83370c6df8dc11b79370e17e904a9b8336fc19091da9b7b36f48f34dbf862a0c6c18191f89b7b0c8418491de85fb0bf4833830120ad0bf618982fd20bd36ee2c2821e9b5f07540964d67a8de04541f184189a6f1234259486590ca13a266ac1cf03b207544b447bd88421ef2640c7a90f052d8e144828b16212b4e144828b16192a9e2a480830e7a1cec36687710fd24e340524a158aa613a24f8c349281a259626281ab035e121c4a1c66d071d222604083a928864b1240cc68f1031203604183a10a920dea3fcc5492add1f3e0e8817e8f7b1a1ca3147a18f7e1cfc94e475d8ae6084236bc68703ae4f2ca3b46d582461b461678a3a8b13122c55f45218952129c1dbc58107bd05c62c185a880671e1c3fd401180223aec04380331d5e0c041e784ef05961d343628e1d02ee05c20f5c4672aae54720b8d4cf1d3500ce0198eb702e23ae431283ed1d8a3aec276857103d60cb470e83b706c63acc7608525001907ae0198eb702e23ae41f68ec50ae213b475d80cf010e0ad431281b30376129c2558eb5060e07ac7598e9b1c3a06240f481770b120d6429092891d81162625284ab059e2d8c5a34373969e0b3c5a141eb894e12ac1b984671a5251fc6a8403382e23ae401983e11d5d00ce36882fb02e23ae404382b509de0f3c16587490fc61d3436e87430e3612a425382c125823a7c0f583c10b1236f424d83e31d763b14116857300651b460b88eb9010e0f8475784ef079e0c041f08eaf0952129c16092c11d3e162425283e31d8a08b42b992fb2626045c91d4171810e070433384a5095206cc33a841d061605c43688eaf0022033c6ec813902462aac553840328ce3adc1f385ee8023004470e46d18a563aec1e78087061613bc16587430e9e189436882e100623762368c3cf010e0c2c27782cb0e9a1b740b884a9094e100c75b82c12582) (ReplayFast.packedGroup 6 0x56be0e995aea7ff17149ff553d8d0a54f2937c26124dd47de2e291f6a73715449cd45eb8b8a17aa829c5cd20a511b624f846c8c13128c3044351a8320d42b05c3af187957ceaf991f8ac13350c69e848d16914c6e0eb931aac0f0b946ee5605836a1212249c4932c071ea43a355ff839e155a99ed33d2bd557a654a842319d55776af48d0ea66b1a2c99a85668aaf57fcaf543818a0a0e042ab5513aa2e544a99ed33d2bb95806aff9358a4070c6c18192029d3f075474f55ffa67a579a952c03b254957f63f1859f8ae2167aabec68b2af957ee8b590290636460aafcd5f9208a40dc189903cabf357e4190831b234157e68d3831523793e163ff80231f0957de2b88598abeb13c492755f38d164cca356c68d0d5a4d6a99fc261267d57c60ea82692bd557be8fc85172665246628b856891e723cc48c55ed829212343e755eb8d1a0abaaf4cd0108522a72ab6c25f04d229fa479d56d04d223caaf3c68d0acd4cee345933aabcb10bc2188ce0abc70774af0c68f096e4a7c9a955df8fd2158aaeec68d0ac5576e09190c2abb31a342b195d7a67a4d62aeacb47085e28eaae9c5170ac5574615e82bb0669573e15e82bb0661033606683faa6e318040a4848f08ed494e70e925326e133661448cd89233246443855b3ab662f2a75cc2851d720a02a98d53128813d5e3438f569d831a1c2108ec10f7957360da81bd00da0412ae5cdd9033609ea9b1c15d26c557261488cb6ab8f164cae39458a5e74bcc97055c7a9c6179aae2d4e31e3d570e2188d8e825f10c409755c193da0a6c4de47c9840e1f243958e2880cb099c21485b101f60192adfc03b03e504be026812e997b0a5c65e52558cfa10bc92a4325809a0e9c28b85b101f60c92234c42908d156d6ada898d0526276a7e3c267085e3f1aadec1ad253156ee21e9284967f0a3c1488b3e93170a54144898aab730a5c1488cbeaad71a24ab555b7810602045f446f185361bc2a37d46f19e956d61468299131556ce2c9867d03b20994a5b95b1a9c6518a09dc447027556be0ea81cb131956b68c185d9230d56ae8c09209a41a176c90455a9987e096c64a4b3789162cdaad3cbc517060a445d055a583ba12da65ec29119794fee22593faa1d343a454955a1ab42568ead189eb04ce25caad1c26304ca260aad0c60f137a09a44b6544d84ca097c5bf4b9f84ae2e7a7d2d44d1f4a27aaa26d44d04ca097c4dc544da89a183a311c7c30c4617827f4cfe9098d3dbe2d9825f1edd567e1d48cf0ab3b1a046ea4eef8d123bbaacdd59b052e0a644c4559b933e0a544e755958d121a144f453c18ce64f0450a558f88462fdaac6c42f08522fcaa69c11729a5562e06283f4ab0b48f4ac983f6a1d3099c6175065a0ca43a48c0556d91e6097c428556b8cfa344248cc91904ba23fa862c3012189558e1478cbeaac30a3c65a555d840e328aaadc689055555662468ceca85f50bc6ba4fc3851a2c8a568cfc32ab22b4456e5559885e10a46cd4ad188422b42aabc0d91631552e9259540aa932cac61d8cbd051e2ceaa9ec6870d123432a92c48d1a113dbe3448f6e9eeb1a247ba552399c635241348aacaa4307740e881d71471546e6278c490916311aa8bd517062e0c8c81b5517a34e0c6482255158536345aa89d1cb23460c6c82050e9824243a27cecf9d1875519628282f0a5bb08a489b522b94720a6c5514d0b967e123468548c7a8ca4b7210bc111042d216642c922b0c1e09a44274859918e24641338858965f0a2414a8297165d11a607d8468a9f709a41328a68a9e703c41fe54eba9e653aca7d8421124953cea79895aa9f710aca754c9b84ca326aa7cc6890d1a3522a7ac42b08422f2aa79c94b083e24c2a75c947084a24a2a73cc8305322c4aa6fc4f329fd536e14a829716f92cb614a82891659535e574829917292cae5958b13051630a2595c29505122caa900c295052e2bfa8eec295052e2dea837c51720de480418191ee881b16c416a91dd0819535610394149b4353546d0841f1a91535621584211a6953462159386a9530b0415d83f4a9330fd406280f0a437176c90d4f9184d23e42a49c14903511bc6300848f02921bc2a44c48b18a92096246814910491e3e3c7873ca8f3113c93c5473a9e617a2a37c48f19d908b607c85b3045923ce42c826111e5519ea718740a8c31dc439e4397872e0b5425b9429273551060e78295055550f60ed839f096d415e1329056a857137c27185569f2303ec2d8843103aa1a2414c88071f221ce43c587fd2ac11bc60bf86f125c14cfe07c85b3267d5086131860e9f8f1a0406c84911f8d502e13494590b2654c29ffc3d5082d4e1e33e9386a7df06d429e538783a24e1a9f4c4451bb94f661e09476a7af0b9420953cd87b20d2424053cb81b24cfa9c3c29b270d3f1e0e584b30f6e1ed437092af1f8e04b29c3c4910b264e1c25953c39c520a4c0a393fea7830b948fb4a158aaa28529dfc3d508764e922f5c4410bd511ce2398378a6374c6c09553af84c611a60ea846880ef145c03b446981b20a5423453a5882e104c08982f4a7430b0415e8412a7271994339864d88aa17da03bc25f00ed17ae1ea92d28bcf17ac32685e6a3ef10f41ea8412a0ab41548fb831b23b14e360e8898ca717042c2209438a70f1edc3da87fd0fea179432992e0a557040c95553778c02))))) (q (q (q (ReplayFast.packedGroup 6 0x13450646158c2a18642744f6b9ed610ec7b59689083a0eb424f849d2d1e358c220843f07a60ff455c8d6d019e51cc1338c56ad1f0eb4b4783e11f815a3e1d6968f1fcd3dae24e84a12d2e5a246ad4d9d883a0eb4567c45708aa2b3c6ce84a1093a340432d81990ca23daab4bc3ad2d125a4e20e865b033219442508ceb08a2114c6af8f6b15695a2625184a1093a5a5c1a496a51af25a242288d7cad130eb47f3969706921284b5284a3093a35e467b841d2d265a242298fc115820f841348f69062a1deab52d697075a3f9c1d683d32d263f02b4bd26508765542a39c65b0332069432894729ed709a47b55693875a5a3e0008c811fe95a3627a8e74aaa3127c24e9265087a3caa3f8c7f11b4d499624f84a11b2a128424f968b074e2862795cda71a761fc61d38a208ef7196c0cc81a50ca249923bcc673070a106a3bbc3151c090eb61d6877900021ddc1f783e11d123ef42b883cb0efe1fc4b4b8f2a8eef1ddc2b08001094612743bd83212d191dee000877719025a4c1d6477980021ddc3bc8f650ef61f4e1908dea8ef70004b478776875b1ddc2b083ad063a00042ec84ed2aa21e643e9851e875b391c6fd80010eee0eb43bd96718f56551c7e8477989da0c4c3bc4777800259c42768f6d06261dda1d6c4a3093a0eb2b38d6a50002127c24e8fdd1cae3fac1f783e11d223f140bb967107950eb619083acad4b0c7400095510f261e5c3bf87a907963f1472b96a3893e12747f583e9092a05dc74856a181220072b4fc4a3094212746be8d792d3b1a5425f569b9d321df4aa84f0f9e1e0f2ab42c3d31aa10eb604d83aca6530ca416847779cae009c99484ed2d0a1ddc16243478946127c0338531068d5a66251849f094212746c982e51b015a5e1198ea6ad2b1a4c25f5669867e59a4aa3569387c237dab48c49f093a1252aa8c4a1093a5542b47c4a3093a1584b46c3ab0ef61eacaa347798ef25a323bbc3950e861d143a787771d325a347e28f871fba103cb45968706ca0d24b44568d894612742b083aa8bf33a643a785f8ad17127c250849d1a62113c6c956898946128424e8d27089e35e2b43c4a1093a346c2278d5aad0b128424e85d9058a55e421956798946127cb3c532985964ca41e547798ef20b121e5c571093e12841e54c81893e12842b8954719020f2aaa3c49f093a551ab41c49f094215c4166932907955a063c283ccacfb026cb305677894212740918435079a3c3e3bf87929d2b53641e64001800238423bec7990ea900067fd8f371e1e3a5409096772cfa1df435c80010136397219fc4a3093e149419f567f824610d2b3ed67709461274b3e4e998946128474c567d875615847ff567b8f3210d2b3cc05f068159de70883211ff559d692883ccace705dc1e6967199021252b37c17709290f3624f84a101620f32b36c3412cd349743d34f0f9ffe59b47875667835a1052787d6691ee60fa47879491093e3594b348f7307d23c3ca4882cf1c22127cb338d3c9e1f59a47b983e91f923974787966f2cce3842b37c4a3093a0eb404d8e109e1f1dd43bf8f0eacdb15847fd566b80620b72787c49f09420f341e5952d015215b410f8f0eacd33974708802709461274b33809b075a1ddc3a282c91ffd599e18a831f1ee60fbc7f15665a4ae018c0fd814b0d31598e2ef83230a3d0d162928344acc3007c028433d89fe00bc3a1833d249650da97ac69525e9597e34584b4a70b02349c2523b83ba48eab2ec2a70b8619e27bbc4311eed527ea4f84c0acb7078c26056598cca0e42b2bc5c908311de63bc8746acab15fc2be8678ab63076434495b1055d4f3630a93ccabdb287c14689dc9e530a64af64f259e523c940e356538e721cf43c587bb246a50f4a84925b0fd5594628b89190862593e32c85e88b7b16fc2de84e8a52f0e9c34687a3252e5282b26c2af03421ce43709434ac97152c2ba564998ce04b2b23c5490742159ab1ec1d92c7959162d884290bd1590e2e0843f0bdd59062e0963f85ca4a140de8390ac7b4d5405242098412092a91ac0fb085248d2a1ac1d328694ce699c95eaac6b1a2cb1a563b86aa0e4ab1cc6910c7d178634283a92c6a1edc3dc87fd0fd21784b1bc6590ad158d60ed83a9096d58ce134929c80af132c9f6800280ab170420c400180ae000402a436784c60d9ab18c69508b60ecc25f546585e25194b17c5070cf1586ea59961aac5b15242a58bc8881b1094206562b88ba0ed426056298d2a117c94c5001a002589c4df83991385589e1d383a1188540068008c4aac4b0764b0043b787fe0edc1fb562383c2114c077961eac43152c48c561fa59e0622b0ec1d905593af628b854b1d7a528ab0dcce705123312b0cc1d90d1a2a9c15649198d0a24629c2c55129364e14101440d8a921a1428b85690fce1fb43c5840cac2f4d540515615821204da206c7710819584e28b85e8a95f0e84a574ebd9d7a15a27b5cf6b055d143e14b86830a1e5162af7c53306b151562d385f0a7cb169c323472b8d0a0e8caf747118d12077494e842b27c9064e346854b032608040cb819d28a9064e38892b30e561cd413e819326b158469f3949b270b1dc438b4011802200d2074c1e308be1a5426340e38d1a4e14154400581d20014071557f8d1655fab07c68b0d023452b06cda71b6a123c5b94707804a1c1aab5c6872ad5) (ReplayFast.packedGroup 6 0x194424d865b070a0d544a7955086ab16942d185eb06aa31cc6d58da915ae10743bc4a1b893e12742aa81c3143200042c5865b0332069432883951ace32ac50d85a30b0247dc2f58c731b524e5c69d8ad704b610741f683090a81286e2aa8a190386127c24e8389129e00041ca8a15072206f46b1834b09d21724a3a96568713155424e849f0386253c50c8001072a0e2482d838b0b0228523bcd40b1a0d0e2624e81c30aaa127c50c82e51e55070e50c839503860f4c50d41c3943215541a48779036e0e24a0d81c28ef30d4c50c8001072a0f643bc857f14391de624d800114321de41ca83d906a6287615f84e88ef3160424281b503721de4b2a4a198aaa1274250849f1b2600041ca8a190692286c1f38364943315544f9c4a1093a356a4f2c61509d20d4c2434555872a12fc21d8395098a078c25f841d0002162c32d849f0332069432884a10aaa286467f8acd2d16114402689e51b2d15561ca84c503c606ac25f841d0002162c32d8199034a194425089f10aaa5a1c6758ab5009a11446af89e584d215022aac41d0002162c32d8199034a194425089e512f6113c22883e313e6287429e949104d257b42aa5405893e128467f82691599500e0d286510942314c67593af15694e9624f84a116ca27c45a84f758afe16046e447d382ce1874141477b902e1cfc1564309862a0c247aa47778ef61ddc7b4447b855e538c2f141c3838606f424d83950cf211ec172969688f7106c23d838a8ef70c4c3e9457d84c215022aac54106423dd21ecc55505de0e421ead2512cf10d56b2a85810afa06fc20b4001872a1dec1aa84bf00020d541ea877b075b0e5433194092871067e33286632c7d00061aa83d509461284000819f0d2a35f44f88d5e833f0e543bd84bf06a900061ca877b06aa0eb4000865d0946067c0cc865109420f6467b96952cb6371c6bf8ac116ba09a46bd8299141a0aac1d3873d1a4e353caec86ef059e18b40bf8965819e0ffa1ecc3d906aa0f543bd84a1072a27c4a5484bf098250140d581af06a64a8c1c88a011aba13a41d382e71a350f661aa877b072a199425f435586aa0f643bd83f486ab0f644b2877b072a0cc416093a512ca0f541ca835487b34e944b283d5072a0aeca01968906ab0ba41ed83d9003a28541aa808f071d5a2615d83db07b22854567839106aa5a82a01c3950ef64e944b283d505760cdc17482e70c2a286c242835509114e964b283d50ef6128c250849d1af224fc9d283d306ae0bac30a8480a74b128c24e893f094235e44b283d50ef60f4c1ab82ed05d61854242806b0913058400e435787a647dca2f84150cd617240da923f09d20d5c24443dd8c2a0f74a4e84e8860b4e94182831f1bdd4e967bd83091bf50f761ee93a492cb12742518965280634aa9d2c5c5274952761a7848092cb0f54a4e83d30942127469984a1093a2592a4ec3d509421274a4e96890692356a188c3111ec20c546fd4311863e0c446f55689872a286c1ea4943836a06f44a18488a93b0f543bd8395272e5a24339866d070a527420b5689872a5a241ea81bd071e0d24b4bc49d2d1f36fc68f5689872a1dec9cb82ef057a0f5420b866b0b8a4a141c7835309d14a160db838709110f563bd84a3093e128424e839507aa4a146c98d81272e5a64795555189d20d2c6b15397882a104c0de867307213dde1308f76a50b1dec24f84a1272e4a146cb86952aa14a16250849f272e0e543bd8cff07aa0eb46ac965b07ea0fe456682cf019e4a146984d598942127c6ac5551872a12fa9cbc3950ef60f549cb9473882e50260d684c0a72f1dec1ca9396a50b09a4218947287ab1dec24f84a1072a4a14a0483d52d2a36621eac395250a128424f940919fe0f541d680010cba06646ca8c8516ca0a64aa8862d2bb155461d68fe6a8130f541ca877b250a554417284a3093e5024b4a8d86a813128c1ea839500020eb43bd92852aa20b9424f84c103c62b0c6428b5f19f219740cf819905323544a3c82cf0d2a0ffc6c28d83019e09a4aad95d90e7a18b4a0455518946127caa884c726ce198c3328419037a0e446a85551835a10649cbc663097d4dbe251849f094206b40d792f91aee0b9c2aa839087ab4a143bd8395272e4dbc25f84c10cc619940d683d528071dec1d68fd5063e38121eac2c10946127c2508d311a520f5420c838f05de49929fbcd1d14060e9c6b253978ef60e540d784c0a6df127c9b78d1d093e0e9c501536f893e3592942c49f093a3cac24e849f094636042508d9305821dec1ca969927820e440de8d632cae4a1433985c5071649961a584e8a0b70e2c1c686731ed706f420d4d9d836e1222567c38b071a19b49fb4a1b8902120c33694028fe3059c9cb477b8ef63dac25184a1093a1fc46ce8a1b1af24ea46c64a1b8ef610741d684a1093a416c5678a1aa0b7110421f83951ed61dec21e8d9d20b649941c781b7090549966ce877b20b63dac33684809b3b1decaa847f18ef6127c24e8d9d087a499469d849d093e1fc2932c77b1b3a0004251849d24ca10fc6c5859318c549961ca8f6b1b3a49941c7838b036e103c24152659ed63674336936e9b3b128424e877b1b3a286e250849d0ef634cc4b2ca1b074e366a3bdc451089e10ec9328f6b072a1deca0289648ef710ec20e83ad094612846938d7d19ee114c56082690ef6)) (q (ReplayFast.packedGroup 6 0x30c2509c3990a924aaa400c4f309de13d491247bd8b86094a0f8d53b03e108861108ef9030e3c5c11f82a5054e1ef479d8223181d08861108f168f7b540c79d4221830e0a94153822103de54a4a938f5d2a023dc473682b9016200941198de903ce00bc09093508f1300940ba80788ef313fc28c477783aa07644bf471d885e1cf43dd94810e721ff43c586e104d207741ec8687246a03ecb2287bd28d613b401896528b03149c29f421189fe08fc28d87cd24961c6c0f980090421003e2958035001e3fb47a38ee71c9a05d429380251d3615f69f694ce801f3ebc0078f670afa1604700457d9c023ebc0078f67006a13bc295802905961d0c2be82b30e3a3b9c726869d83d2017434c400f806a003c700457baaaa039209cc1e72549003ea558e4d0a5600942be8fed09d618941b18f990a4a017c15b84a9094e12ac38e81391f02021c19381e705e20bcc34e800f09be004c37f86f707be55047df823d0af608747834139a956393429580251fda04e47e983ed07c23fc47df87071e8d04e6315852b09d6070425284a90366107409181391042173c16788c68e3b00bc75d465b880653222c0c31b006915f605880af1e0e560c7df45638d060994403873925a21cda244c57107a108e612d82070c06164c244871d0471122639087292b9511ee31b86550ac50f66b1a929f2bd50c462e08412860b1e7c3c441c38b4613a2000c311060a070c00084a3094210ec22783ed0eee349a188c30500020e5418883d907bb13040d583e707b90c4618883d98946070c24f8395060a33e4000858b0cae0664328965b1b8e12fc5618b5f0d2a1a4c6c28d8308f6361a188c395060a371c18881c3094612842be84c1091206b40f183d916ba4be45a143d987a60e541829695038600042c586570946066432884a119ee35fc56082992d3e09a41ec8d7a8afb0e5418280010afa15fc2c092ad098115f61ca84a10946070c1828489058213040d5861509d20f4c243834f1a9d122626081ab07bb121433084be86130f4cb029438860b070c251849f093a360449f84a11af20c1418482eb0c2a0bb41e9848502cb05942444309893a128c0e18d2b0eee12740e184a31a5624fc2508d79093e360400083ed1b820f4c1ee83510b9206d4a1c4305894612740e187791a560c1424e81c3094612846bc8441083a12740e184a30ef234ac2508d790002162c32d8199034a194456288011b160fb46b383090afa329a400c49d0386128c250843f1af11de624e81c3094624fc2508d79093e36041ab84a1093a128c21e8d788bdb0e5419843ad8216077c09c4389ac0612521c2c61d14250d56a00863883870e240e183ad072a067c1c2849d2d1e0e540e1940d06a915565b983a713310eb61aa81c3072a5034250849d070a356a1c4c35503860e54a068001038617b41c283550cc2196c0cc81a50ca2128424e8d5b083a162c2208a1307110e161c2835513e2070c34a84a108765a4cb438d5f0a2e35721c2c35513e2070c34984a1070a0eb46ae8ceb1ac200042c586570332194425083952cb6371c55a8b5108f709a414c83d988f6561caad43ad870a0d544f881c30d2a12846af438586aa0eb40e143558386198c000849f072a0e141aa83d9100228642aa8778943320041ca965b2809200621d845328091de63bc819f155209a466f43d9893a127c0e1838506aa20042508d930cc600041ec8ad725a60fac09e43d9893a127c1ec4801893a127c1c283550942364c2208ad707b309a468343558386127c250849d072a0d546c983d91a7610f40cf43d986aa0e1424f849d07b2341c23d8da687b30e141ec88010fd20d5432e849f0ca21274ae98da687b300042c5865b0ca2179418e85e286ab0e1432e849f033212841ec8cff1b2a11ec1aa8d310a2e4cf21aac44f07b2128424f894503860d5433283951ab24d9c9b79265293d1556188843b07ce51ca1ecc43b07b111ee000858b0cb60664328856108f50f661ca81c30cc64e841aa866507b2070c24f8395033e4fda1ecd49f09820d2c0d783d909d10e160e183950aaa28641c24555838615543328001093e12741ca8da90bda59047954a198aaa127c34a8d090ef2508456c4779888e596a1c2c1c3070a155624f84a1093a364c34a8d96870b0e140e186650002127c24e83951b5217b4b208d3b1e5e0c7479343858386127c1ca86951b5a10ec0cf8d3f074e288a1aac1c30002162c2c1838506aa1a543498555083a10ec331865b093e066432884a11b3233fc6cb8a192a66128424f8cff143650122aac1c306aa1a541c283950aaa596c3bc4a1b84be4e446544a19893e128414c828d16ca48bc66847798942127c5668779072a4f146ac47798942127c6ca8d971a6210c428b8fd48aab070c1aa80010b02198c1ca947286ab0e14000858109ce070c3328663093e128424e83951b2615541aa8417037a0e3c1a6923e86ab12741c2849f072a070c3318665000216042508d9306aa0b941f6849f093a1ddc69d4555893a0e1424f8d62870b00042c081c30cca19841ca8385069212146e481ab036a12841ca85550982107421d845328062d422aac4a1093a356c00085a30b16196c0cc81a50ca212742f593ff083a0e265aa8ab918ae35b413393ca870b0e2c942838e86ab3dac1c841c38002286450d82ef0712155424e849f0386) (q (ReplayFast.packedGroup 6 0x1ccc20287c28dd7143c20e8e6d2ba253aa2f6c887127e107427382bb058212b421086eb29d6224c1fa83f7019e183c2d4929112aa4fdc0a482bb057a244c34785ed1f7d1bae443841f127e107437595d111011bae37593ff12260a5448088ee8dd71bac16082bb083a0fd42c583f7019e240c24681490f9e4abc3da890112c64b144224903891a07443409376920310747f046eb920254043754901883a52a2375c5a7110e107c287841d05760b041fb89010dd61244a9d490185760afc1b6893a8dd7033c2c582bf05821fc4a0c84812b26050c2fd930d0f9e1bac3778729102a18e44778909284a2402443c93f0a1e107415d82bf0582221c1fa83f70b16033c46c8e6d128e074495585a7129a1244340829b26ee25143f889032b264f0c986820711ed4aae49f88870a1e39b44a381d10582107415d83f711b2033c1fa84e7129616a4a758687252225140a4848d25564fdc98252ab872a573a736c2c1083a0aec1fa84e703c658a473685a8927f24fc28744118a92104249fc41d05760b0407783f68a1f1074287893f128e4aacab2948d25a14aae20e92aa927f107449f92aaa8eb0e2c431493f883a24fcaa8956525a124fe20e8df910d2109cae889288a1f107415d82bd058212b41fa858b2aaa554c2878423127e4aac2d38fd310e6213ca3a848b0d02244c0ee8297292620543dd85ed0969143e16082bb083a0fd42c584e709ca1384432842f12964aac2d38fd3129a23644a2848b0a1d555627384e509c2107c2168864aaa72494211885aaaa321a4214895a927f10842118870927b24fc49e88629a0f0a64683553baba224daa99c2a31161549e4a787f11209541e3468568aa0b152c45855038aa22132a80c68f1225143e28789129d433a84b0e54af8e7a388aa55ce651175527e0e7814902fd524e30086830c7151d64338423129d143e27384e509c221944a2894d0c02143aa39c2a3112d515615e82c124c95146a288e28a8a722fca9c88d8a88737e4470541b8b860942a06d25d0e8639d2a04d5fd0fb9501e0ad827ea8031aec92e951c9d57500444b4b2f9d562cbaa02c4e71bf216a2a01d271090150060408834a7ff0a6448953f7852a244a9e8c2bb057a3d4cae893d0a7d71a549d153d1919a0aec15e82bf125e244c41c88a50d1a02049f591912112463c8b6917b22e64f442929507003e58f29f5c26304ae099442d88f51b4e24c29e8c2bf232245ec8af8525052e208a9e5c54b11753b167628052a757569448953978a0656fa97ed2fd0be14e464809539129920ce248848b10654dbe040935183b6028a202c40508ed4c660ed94430969255e0ed83a9266925061ca8e9c9117222c4ab889492270aec15f836d122524f6217842312824c6449e46f581f20a8437a9432a67b219c3f88852a6670af416080f901f64c8e47d9539128d4c7641c82bb057a0ef417e483390663f4c41e5319887e4932968c4e705760b042d483f492af255c4ae52ab80360aec160922ea54b19842404957891a255a948c2bf0582553a942c5492675153e70e86ed0a9d222e445848f0922253a445c88d0916222a932c10b082949362e093a0a45f03c41fb472b88561caa912c10b089610528fbc1e32c5141ae2e0844527413fc6349932c9fdb119c8354fe18b4e52a27edc0cf2c913f4e0ae94189d570a644fa4b2f93ea2cbc7554fcf874a3f1e21582650eb5058e0b1806c9f7f074424693049f5f11049694f99892207449914f818d2251527b8c36305a13dae14d8fc69e77170c2f94a87950e3cec12e825918753d9e33986650bed3d761d486ec9e8f198c20b4f4195460a445464f3b94ea095c54f4cc185363302543cc19150e098c64842f98a0e170417c4f2f8b82105a795ccef084233aa75bc4ef09fe3ada563c39f158d3c5e21480fb252248d2783c10b0b82113420b4f038106107c72c94292c693be60e8848d09693b9e3ce819d08ed3b860e196429d77076c98e4e9d88a6596a108c573044e084274dd319000900ae18d802b1be53a0ea8294ca8c37186c141472d8522081ca13872d282939b634992989c9b13fca874e45805e3a72700c03105721d3c34c83c7299137a6aa994c89baf59ec3aa4dc18b3a53c26d6c46102790de604181cf053a128caf595730e7a524c1bc4dab83c6042409f4da78b864dea1bcc73b0fd21cf43b886cd0d1a0764b238549010613ac1bc80a30a4a01bc29f924d068936662d884252c25365e145935a985b09742ab4b21828e0a4c0c046439e82190c581c6710cd21912321c6431d060a940d881b91f9e062c0bc89f596062cbc59f8b208c870a9415394231e0627d47f0822b0ce219a47e786430c6230b41378ee093eb27d41f982208117017c04549f59fb627d47f08d972a523c0a6cbce451dc23d0434dc26f0d3527d67708e4513ea3f3a6cac73d0ee20e842a4808327560daa6c3c207225d359e25493ea88230e84b0041978ae202c46eb416182c20f6c24140a788220be2050c0a1032e029a69fc6850e721cec3fe87e92c6e17a231ac2a101f21ba22c8c5910a7218d2683c6830292123c9e84cff810652ba668c083280e2032654c28b26b6051ca294239852208e2633c5c30bed2b3621684b69553152c511c68b2c6a0ea4999486190c2007250eca1d28422af250ec26504d229aa50dc1d518cd286654a8c8b04b2) (ReplayFast.packedGroup 6 0x13b435287ea816b03ec05a80150b6201849488405003651cc078887911b6072c15584b311c21a1c755882489671004030801b05760b0494883b707fa113c2c588cd112e12c447142ab80c210141ca82ab11c25a54259844f0b16244c42c8835119a1a240268540816b0054030884f10b202d41ca93dd11c20aae41a83a911c502d607d8061080a02d44709565089e2334155943510690aae46686e30dca1fa440188e30d0a594205ac0fb080a0aec160868703ae3b04775858b0169005603082ab002a21a442c85ed0a86244a2f6c86b075220c22a1c1dd1d820c962c5864680330fc40c740158a860aac20080610036005400c9565089e0c9443045438556006c15d82c101e2212c1fe858b0a850c9642d929105760af419285ed05f9150e2d885428bdb0ec44314543880a216448986892a610aae07d82670b621014489868903aa0aac62d82670dc21ff409682350bc90aae0ea868904ce101415d82c1055614a439c80cf0ffa25442f244b380360aec16093dd29e512c63428ebc80c312c4477896700c221cc13386eb09ce16a420282bb0582244c34481d51fb60ff2030c4b112ce23bc202891327a20994344893d129a16c420282bb057a114c22b895d126e0774259875b1d82018414a8235112a03bc86290c689670e8c4b144b1880a4f4425985ed096224f422984570a861c343a0893111561bb44aa848b12260a5c85d4741880a4f4422b893d0b6224943e787fb0f7e1cfc489829704ca1d023e7c3a510751c3625985ed096224f420293d108a6115c2a1870d0f9e200c3dd87fb106658d41d2892e90671014419930b12251fee340840527551c3625985ed096224f420293d108a6115c2a18931115622043dc87e9248220ac3fd8681093a0ac4421890303b61c344b046ed857e0b043f88fd3120e1bb4449470da5660a8c2a592c9294252e43e194b50146532c29385130a1a17f438648ab874a210a440c681080a22023fdc4b30bda12c449e840527a2114c22b85430d021ecc3fd87cf12622206a3e88428f9f10143e7486791ea145c47e4543854610144ad8947127619f425088ff0a861fec3e7c8c11e3d150e15f82c10f8652d43009526896317b415184b3080a4f4427384e509c2216445588711fda19f478f87fb096221a421d886509421f3c3e194b5110112c62028fed1e3e200c3dd87fb0cfa0a8c15e82bf093a4e1c4258fd310ce180424587c30962150c2a8839528e922ae4898ecd0966216427385a9080a0a5ca2c87390dc222c445588929163516439c87fd0d0610142c9946311613b3627385a920b9220630088808bdb17b445d48ab9fa641644aa895b09163b322f6c8ab096617b448948b1852e19f420282bb057a0afc160940b03aa16ac1fe80cf0a5203cc20d836d127117b633e8405109a502c2d885b30bd922ae259840527a224f422990551176244c2c9867d080a0a5c45588b128ce518a82ac8bb1183099448944b389ce16a43079055112e24f446c84a1080a4f4422988e1118241bc33e9473249a21e424881d123f612ca926c2bb058203bc1fe51fb8f661f0c2a588e2a0ab213c82a891291830afc16086030c0223043f888daa0df0af416085b10b66514a82ac60f04d2415447087a120dd415630782690cfa10149e884e70b52113c21d88cd11b2415437288031b32238a82ac40505760b04a5483fd0876033c82a88d8a0df1014985848b2512236c7e98878a0bb006c15d82c102d253ca82cc40505760b04a5483fd0876033c4a5905581f636ba7f6c4e709ca138415e82c10b6216cc432953910a13f860ed92da9cdb152c39549518b160ff21cbc551072d2516202893f88ae4f4249ec44128a924ee15e82c10b6216cc99149039086020445d409f8d8e027a452c4a1093e251241ec2a311490c9615d82bd0582240c48482d5064a20f449e804d108224ec421493d85760af4160887110d624ee28b906f08ce47ea41ec2bd058241742339058864b101441e895110ce0c944aa490989ce139415d84e1057a0b04432894b107625244a2804d0a2e3fb4837490389ce139427082bf12020b54432894b10762524026851720c5240615d82bd057e415247fd50512b1222e1348fd6910f02044584881857e0b0499e4845835648c23e7c54b10d51f260a693268e4b23d402688368dd70af416080fb01f24e422f6c2bd05822264a9c88aa8a1f4f44202c01b05760b0420e840528aa0fdc078841d080a4934968841d080a515492682bd058254e4273801b043a4bac531850f083a0af41608405082a06b49d086632532515433982bf037a0e4c49e866b090203cc2d5924d2a7217b443888ff12aa183c48381d702a6081c12594ab0e4917b6287841d057a0b042028415035a4e84331929928aa19cc15f81bd072624f4251866b090203cc2d59539085e1a1c4288867109e214c150860b040e376439195030f89143e20e82bd0582101420a81ad2742198c94c866b0a1e19144ae450f85820aec20e8405249a0fd427386210b51101620e850f0bda1bac9f589590bda107428786eb27d624044ae88e12a6624fc44688870942139c00d82bf0582541433f84050fe21204482821f0bf64c3447d85bb0f9110162f6841d0a1e1bac9f5890112ba19fca82893f111a238414d82c105760fd42c59533110e1284445894f0292180496a88151016)))) (q (q (ReplayFast.packedGroup 6 0x47ad487980023eb2439c0011db121c60008e3e90d700047d9486980023e9a433c0011f6d21961508f1090c707449824861891e4dda116c25b045911a61348468842f171c10b4397883e0e5a26fc4df277d216e1348fa088f3122c23c485983964952429c289167d21461338f2c909f4acc2ba484d8d264a9a425d353256a080a421c48f286509f6144884283ef09ec0fb827c9087095c6c3484180023cfa280c43b098107de0fb8500907f169c2fa42778d161524995922884930b3c1b6424784ee091c12492a0907b0764202483b810658f2197c2d3059e0cba41cc49127610b060ec868d058120de28b86ac906b1a340ec8aa71c4520ce0ec95ea9063114425f441183b21042415c28d2c3920a61d28710904f0e541b54825891e524a3fdc6892c791e1e0f0818885ab0b543b4878706f6196477146ed8dda52023f8c1dd073a1f3e2a484048067591401992348f43351c5a3848f1a751c26014870905951dbe14b8b5a8e83124440c41398a0604e2390c02310451bae1498c3e8a1f424c8dd817721b1139e0e881cf039a279a259c3d31e0d1016346957085fb0bf481b830f234d0bf6181830120890b0655395ea85770134b1e415183aa4ce46d7401b89ea0b2a00ac01505820aea00ac40527a2054400d801508a21154494883903b60f6448942c1880a4f4400a8451080a4f4400a82c109661164434933312520e5400d8405107e221c02681d314ee50d2160c3950dd6244a15ec30f22d1054617e82bd0582006c20288fd1082363c37087b702a22564a40891285fb244c15e850f002a21ac420845f12b20e9437542bd89ce24ba15dc2bb057a0bf2375c01b080a1a9634786ea85832104352886b057a0b04a9c894901f6244c00d8405057605444ac868f1cfa24bc19983950dd50afe812830120610ac6181831b22e9006e20293d1002a116439082bb057a0bf43908741080a4f4400a837108a2244c00d883103b221ac426854b072a1a344138721002a173c20282b105760af415f88692bc25694554933b0f72143428986cb2482214c3d18e63051a00ac187924f23b11d0617d82bb057a0afc17e872586da0ee2390c01b09ce216c352c01508b2143a273c015080a139a00dc015080a006c273c45527a112ce22a801482a310149e884510029006e00a84b302a2139c00d821f283512ce4898151096609744788725106e23d444c86a50e421e8c1d388fc8e43075400a84050d8e49043dc948111f641ac47b84a101f61aac0a9814711f23f4c43d4151922609741318151117d1bb692187a282a3244c13188350e421bb4489826302a11c2e34a845b0bed054644b87a1002a0b0415f87f1057a54e445288d901f61d0446d85c3080a1f3c0a4814d02a221e438593e70e2e1eec3b7470b84da005420293f10e161ee43b7d43d28851c2e2a88829080a0ac4920876f0ff62384749839f259a1e8c385804300921a9a3fdc015280a523c22d88cd1cb2238a3e7c2c1057e1fc446d81d5053a005420286ab0f6650f447092e511de1c346fc88788e8306d42ff47218dda244c13182c1057e1fc415e9539114a075414e889711b2235c07d87a10e82050c0db86ab071a1ecc36387208e8300543a081bd0bfd1e8634688e28e4310141ca87208e830af415f83930cda0a12390d5a50f46238402683b311991c3614e81492a5d1bb648982631d551a9644c8081106d17fe2e182548bdb008c76245e58bfe17f437d45418a2e2aa2270c28b055911ce92c805287fb1a1428b8f76816b0754af5407784be4a72030d25b2a7d0056489801500c2256c4218405117601dcb1a896080ef0054421806112b601dc05a882b05621b2c4b0406180c201dc9e980b480ef005403b88711086074c03088bb07fa256c352844f12c224c49ac83a7009a1cf436687a287fb005442183fd075225821fec077080a21643ad40b5802a241c144860e80ef244c00a8843080a01847f8895b128a24c4455868f2b4a1ee43f4924103ba24f44a5862112c24f2c78195e70ad2240c28980a50146493c1878900802b101403b893f00ee24f427080b5002a24943e789130e22099446c4077857a0b042a0953909c202d40309291057e17b403b905b0d0e127415d82bd13ee0ff498e82fd0f66076c42d892f124e20f447a89230ed203e42d9854901061aac23987c280ef01dc48943fd880a3c3475d883080ef0e542f682bd05821504a9c84e1016a23cc15e82c12a721a1c20282bb2b4a1edc3fe85e50b160ff406786ed10a221ac03b885a8ddb077415e82c12a721a1c2028eeb01e603e420d88f510ce16ac77745e5880a17942f385b310cd1bae3d095a48dc7075c77545ed8a8210f42874541802a17b449c44e5873a4a12270c4e509c200540308ff109ce1a4c2a088650d4a113c49289490a2e01847f886a5089e1a4c2a0892525220afc41d8909009a418a352cff100360aec1609565245d150615e82c10876599c94c40b5802a01844a3893d10d20af4160953911f6098407c9291129e101441f81d3016a1b7cae18929087a4f4205ac83f110e127ca9987210d5615046ec8153040a4bac48240158bda018400a80b505f63fc415d82bd077e0bf22f6c2bb057e0db205ac2bb057e02d41b68920816b251400ac015016a213a2a1c6871a6d15064469533107e052444386aa89670a7c151889a8557) (ReplayFast.packedGroup 6 0x129425486750bee231c6fe43cf879e138c31582c30cce129425486750a4217c41ff92f108c5148633a81c104aa14ac01a84ef25021d3436e82c3010e14840b481790e123bdc05780e5044a3792384c62b0952129cab383f70cea070412a84a50376129c2c1821b25ca05c422c8ada8a43038405480af0162148491c8f0089c700d427792810e8a1a7c1618625038219d417d862b0a56004412a84e30e1239e428d85cf0e5a115c5208a891d352906295808702ee373a396c3f72b063c12384c0871bc9138e295803509de02bc97d822504523c520b6c0351bca384c6f085db0421021e29586670cea033c52084e3010e2a0ca8685f0810f033c52084e32b0600d409682fb059e021c78d8ef509de02bc38481771c5d021e09682cf05f6033c52084e32b06008401a80870d6a1ae436c874d0e5a02bc11280e4810f0084029816d010d2a0e0678a4109c6560c0d981c1026e008401a81c5094a12a40dd8463118e3c1479280af044a039475986db1ec61fdc1f38fe50ae63a9a271c1b3038204dc0968667094a12a433a8a151e42138c7af82cf07da17dc4638fba948306cc0e080cf026e12940dd8675094e0f0450a8a4108ce2a0c56c8acd1f02062456d4ad9802204b417d82cf15b2525c78d4ad9802200bc01082fb00a61abc0f380b105721a6409682cf09c63b4402e8e38959b06cc0e08137006a04b425284a908c6560446383f71efa0d8c1878fdf1f5615845564a83825a199c25284a90cea3c742718f59059e0fb42fb88c7167d290633a81c104aa06cc0678137094a06ec2538a8303122b6c52085a702ee2b64538825b1c5d28560968667094a12a433a85f107f251fc23141eba4ba1dfc0f5495192a212442458b0e8807100c24494d92981267e12c8c8e8b1307140e081b3037616224cbcf4d06c11d6619180530eb20382244c4032525002e1a2800b0911259e21584211a71256e4cf899709162662337c66f0cce19140b8495592b62d324a5c4ef00524a02396cde11be63bea305c6dd0fc116267928dfd02423a1a271c03500220cf619e8df2893700b4239435b83aa252a1acc1dd084216c447c412da8da0d6425281b30376129c25589672af6062c06780ef0b12108c0eb80fb06b604b437087b725ae4adc8fc435b894e0d644b381b30376062c077858912aa098c5664359894a06cc0dd8359198e0d6c0c68a1486b706ec9724359894a2814136849b094a315c2538d630956354c0e086751ad60eec1d08fa908ce3e341ac835b09c6005c10f8d371dfd126e2528cef094a560c6cc8cc718ae12a46ad829d1ad20a243968d6d0b621a2424d87350551126e25284a71ac6182c2558d5309361f0c2a48d6a8e5b560c6b484a51b32331c62b866f0e5a1ec46b7472d894a129c6b181530956354c2548d5b0e5a328c9868ab901f60754a2c873d1cca2f726ccc66f03760a0a6b4c1c1094a19d41298ca304ae315a69bc2532ab931ceaac8b3298b728746798a9504ce30c259fcf9508ce3eea043c02f010d2b36676848b19e929de07d86e28b13162455b4a15894a129c4f2c9671ade358c2478b5492cf259c5ad848b16a5259e24684911ad1255625284a712aa31724b1c0cf07f1027e0e9809e92c3099cae3495d8d0239f24adcfc3166125662dd9312808f011c56484211581011e21180468a6314c4a00808a8123023c04888e080c30184a644197846604840cb45c58b8a043c20a4955a912315a4a8cb11091e31ca49cc73b0fd219fc2a583a9273252e449c8568929f0ec4418494d8d76533a4a5c0fb0a51210e0a48842929310a49ba49478d1615a24a2c081120524162478904927f0734378493d83b60204345849d0a961dcc3b487190d9e1ecc3f292c9040602940519635297215a4017801f0a4e13ac191853f0fae1f7c92b924b0d6e1b0ca65954100a6533c0a3863492770f4c20a49398a72152c0ed80810d161274151873d0e6a1eec36692b32c6a12d405280a32592080c313801f0646017427f87c30ba64ee249bc3b506d524c621485b104ce3c7a28fc0f901f6147a497c3b51b2924a601f8dc2924f07849b349258d164d72491c67f0b26099431b93c70ecd20f6132883c92431efc39f96329227024400e490984be556a483c3d327de50e2482c149264e3f2c7eb49038752076c97445c5882637742e2821c85bf53f416f409f810603ec02682d5013d240621d9299035a50e247fc0a5014600c400f805f00a655d403c48fd83a6013499889188a3f3bcc9cb451d8a3e132428e48fb804254aa282c5052c5d23e613295c5296d005600a8ee0838700540e148f7802a279230ac0150c290d5e00a835682cb00540b248f5802a4ef22dec0150b7923ce00a939c91e30054ae648ef802a4f02471c0151429238600a943e82af00540ab48db802a5042306c0150c19043600a810c820b005408248d9802a48fa00ec015003913a600a84e891af078cb1548cd8a2e528a460c291284d165e2cb860e917f18b426548bb8ae222c6a8f94c303f122ae01382c6875b10f41d6482b8d0620aa412c299104922962a595069137075c56648998d0a366231fc6110c7d0f660ee83d8841303f4104489788925902234c68908d1137e2e284de90631a5441848958d1e5692053c507014d224e22e8daa8eef07743bb488d8d1e583a443c3271ee122060008e7a90f7)) (q (ReplayFast.packedGroup 6 0x354c1d08d6a996b0a6465a4f5991c60e427a6cb57169e0e745aa49498d12252279fc5cb11e53ce64bb8a0908522802796c683107501d62568074881713ac2054a77884629da4a4c2691291027e1cd809e84ef0e7413b4f2b835e4c92386c1cf0e1930b60ea8c2c9e4b0e9cb1046678876199a008c025002124f61d4893c919b1a14466440d87321032398c0270e6119d60e892668aa7186433a43538aa60d4a750c3a12691029e01f80a69c03073475046f583961bd21bcc3a106f107c60f381f08e1b127c38644d989b23802616c54b18593c860f496648a53075429445918d0a164278fc1df2c3d3c762b98c1a9e37557cab34ef39e5633ca376c3a50dd938e612c8ef29adb072c71c4b7796ee35b414b829916213c5667a849116653c4608682529e0b545459e4e139c26337c598941d19cd35b661c829b16712dde5bb8d11052a31fa557c263155d326e6b6825719353c06132825b1915267e4cf8a859e0229cc12b8a849e0309741318c1694fb52f412b826314f93bfe06481c69df733cc2c98cf496c755349f6928296532ca45b18c39051e32ea5b1cb63052a309a594cb3916c62ca277bc67d0b26178a680ca9d084e340277ac4271ab5321e1478c869983558c30746eb8dd6307a429c85319813bce64a8291190d236646c84169ddf0a2c6624ea7a3b63a9c5494ed3960e30bc14c8c4e9acf359c20f842d1569359e7698aa4886f359c21b4eeb83aa158e14b85629dc719b43224c7781f631da770d04123960c848dc496fa06e455409090d28f431e844b78b4d091a35021ebc1b500da04320afc28502be12a4140410f821e0f5a189d5fb06260c8418a916e8627408c1899030832f00840cb4ed9859e5392769c4231a353b46018802f221904e615a81389d9b347c6928b410922347c9d88cda9d7b010447a4eb3952a33cc91a8cea9d572a74af28d0e92435384490956d1529248649094dc9d4f10ac5504e9b88a604f229ac34b0a690f5e1eb841487f70b3c1fd4e8794b656346024e7b8d0a17a25b7cb3d160a096c58c407580ea12442458b6e9c7f19ac71f4e65a2d6176c8f54b3789222cda71fc5350b9538e606c86f09c5f0d341c74e1399ce30bc2c98ce49bfb42ac2ed90ae9be30b3c1994ded801e0bda6f2c123206517160c885c4933f30e44cf8a9c9a0b34146884d679ace17242744ad995b2343a6f0c5b304b63d5a6ecc9bd12da09744dc4d059546108c68246298c52014a6e7cce1009a2a726e1c1d712e501862ed80609b7711542fa4d9da112176484649219242098464542f58a0a0bd22e5c5cb0b8e13a2043d4d3010d05960b284869b334c6c44d41bb837633826b6cc8904b6339269bcd3719bb049c66e4ca39ada328c8eb85dd2395328e2ed85df239d0bf617e8ca3233d35b68b391630bb2457a108c5db09da08426b4c2310c1d34de80781252081337609090dc998f4084aed915e994746c418d9038932749444c94c8f805e13fca884355829218041aa4b3f87da2c3e1f3841495b3096c6474acd84be183a541c16509092906036801c942b18cc31892168efb1df421945338f3210ca254c4a9043911fe23f83618a660d8245fc6330995136e278862d281222fa005c4f10a4a0adc23385710f82136c3b08785001515ee012857b2a990ede1db842b084a31aa4b7c49109162d12494c15f0039248612e826919491cb61d188948e1f10b4384c3a50d4919e64908f0c86a70d4c30c8d9d072519d61e9949c8cdf0f4ca484667a8720d7e33192988277078c085813a836f06dc95c835f0aa60e42315c39d12fd1896276924487bf11941ef4185839e098c0c24617838e23d42c245898b8211242fb400f801e24a2282c00f0a0916160078ed28a57003c6dd4521801e5952271c00f28c912ae007965c8953003c2c244a7801e4cda252c00f0c2d030600780c0886f003c33c41c7801e071a008c0ad02d6039a007c011001d102e2b0927e880713bc16543c3878616d420543cf885e340a1dbcc49084231120e2c5030df107060a48fbe837733742118a9283171674244416d861a100a096c30b0805021e4bf897b0842260a01cc96f04ae25ca01ac4890efa10da008c62b010e00e409681250b1206ec0438117094a19d4333818b0be212a423182fb142a560c01c812d024200d4277816d002106ee0438117031628541f08039025a04846f6418b810e04b40c58261002208fc12c81c507da19d40e08255006a00e409084a9095637b46f0894b0b0608743a2860f00261a7c22a94c505e637c20d9cc371872122c61f418b8cea070412a812d0072021c0d981bb03160edc1319556876f06cc0dd81c5031619d40e08255010e045c25284a9094e0edc23185a712a230721dbc1c50cea070412a8087025a045c22a8a62838b04b401c8087024a1622096c0390cce12a433a84a7025a07142fb83ff076e02a427141c5879e00e41f18f21016200d40968f1b12961d1434f81c509c700d40968f1b12961d3436e80291e2a05e407382290cde3bd21e7c039025a3c6c0438117142a3ce4ac18ef50e1e38ba0e2c5cf025a3c6c01a862529ee3792096c087022e04b433384a5095219d41678521010e045c0e281c10cce129425481b3037619d42fb88c71e49021e043812d0382199c25284a9036619d41e7862b1bda04dc16784e30a430fb47d844e38cce) (q (ReplayFast.packedGroup 6 0x46bc8e8812d22293a1e743860ea5df16f432652ed8d2a51e295acb35051e32e2916c2151849482695a9208813f109c04f46558b92195276cc4ad24590afe34a82be88ff01ac23f41f78ca607da123c29f048d188e33e862285bf0ad416f4d99885a36621aac48f06a923f61d388fc92470a5c4914357887a0d5a717ced9118d36c61d792551c5d2dc66d88b7516fa122c5b8525585d249527e9d521096d3d7e975817b02f241ca47ac8f5031905660ac8db781da00726d8cdb7092212346d8421b843a3f4c10d450f8a1e3d7a975d0c322c205dc8424ed781863b5c2c38218a023049409390108193087410d80c925c94ba62ed8624a5b710749655291a522183a968cc5d18620a346114fbb8cc63eea966c1db1379166e988859aa56f56acad692b58bba177c90a52ab83b64e32732ce6523cd4a9e33195bca32b46648c685d923294a46886826914953a1e582826914692b6e61d826914e9031e06382188cab0bac209431d863a3b821c6cadb0c1d038e32a80e287170e2c1c686651d0d425e84b809b20853eb67d68cf0a50b51bc599431d863a0c7c822415982b201b2933d59f13c5494662b842118a5478692891e11895326e64d8ed2a4c7244c91fc8e3071d24161e08904984b4c2400e450fa47e143a569cc2515a630d292fc327065a377292dc69526e549663078c53085229aa92ac91307212da65228b6916763a7c5bc5251a4a2272c1d28c7aa4a30e9c1d189c8a49b0a9410c4e2f803a244c71744c7835e131a91cc3b51b8d3a1e0d784c481273a1c049923914bd024e743958d2b1d01069199237008100f601e8092a48b1084636523f82f205ec83b5063ab160ffa082c105003936de8318db6a47310842178a56a45f0ed419c4f41984230bc1458b069c27384c6174eef86720e0c19a4cb583c248cc91b84a71f6d25564aa8eef196a09b414989549e0b338c6a5829916913416169880c95b7536c7824a9195b620624facf4105120a5c548485385220a2468246eb8dd627d459788528dd72cbc37589f49d9b36fc766462b8c562b141d08adc8f8f152c3e3522daad61a043458db89227023c489522998622ccc1478cb696470a245914dbf9b7e48b469052179e3648f2901d54b0e8547ee33285088c8708843218319062e380a8f0c9bf07523122520c2e907060dfc52042b985660ae48f145878b0e4a6a858c1752161476e69f80b4a3b327f46a583a11a5d1e3e3c792349ddf3bbc6734cd7a3b232ee65d82970512335a8cbc663232d29965328a79051a299a8eccc271871467e0ae8482a32f19ac3398436a2eb498c9cb4fbb8cd619cc33b84369d9b3eec766516f81de4bb28b4c60f14da09a4619510d97062f0c1338a4ea1df0a34af150e981de4bba7a1cf432406478418791f29d8b13ac011802f1d89431ead48d169a8b35141328ce0a16f17742ef90b6a18b0fc432350c18d1e0702827cad90c1e30e412f8c16995f00a4011900e95b32b6412b8265195d041608280408b97172c9bd4c9b96ee0e948464c139936304a812ccf31e0230c2609c60f1826097c61744a5894a40921aec0c30a550afe2e0904e832f176c2768196807300e46ec42bd85e20bcc26e835c85630af415882be9d7b07647b74c89a46e06349198ebc950b578c5424a7da97a29f45498259191142a602681db25b6226a836d06d233a18c48cb4aaf9bce383c3178e0887af0f5ca7d8aaf0c1d4236acd95c113193b4e2828ed287af43a467242bda2de0af481141bd837a0f5a837d06f15bf423456f8a9ca11b099c1318d0e845708ac11a90c0a0df183c61c826914e52b7e1328ade83fb08d40fe506b839a25fa831c48f1b513406570842b15cd06ee0dd8d01085a107c54c4ad595aa2b842108ae6a0bb2acc9cd8a52a0b733cc677842f1529169682d918f205a0c6c8b644e98b4a13a282dd05b22de0c8c811505b862e0c6481841fd8c5e07f282cd0290246432217cc3b305f1415655d897707422aca825c32320950bb617680409b8b414c1788dc50a0e0952128c251014e093a812d3df09d13fb62e582508a671d242ec85328b4336dc2148d9e8b371684266859a9fcb0ebc44b4fdfac8e497c4064d9d9b3a423a510c48f14413f6e2a5933a9fa703241424ef5818e087a755d49103221f4a753cea71d55359e77a8d669f8757ac157953d1b653efeae48cf4984f309c1468c7e99970a2414b8cca8a0b1414673829b16613bd617d8ef49f77349466d82991681141614b829516990bde28282f699bf339c670848b19bd32ee65d82911a213edea59961b189d3eceadb963c9f630e8441d4fad93c60e846744449889237723b7cd571a9e10a4559461f8c3e30c4584829918b9187e30f8cf505362cca30fc2950edd141630f85049f572a642108aa09f530b9c1a584e8958f18ac1d48ac69dff18542424e3f8ce638fa063c0c71dfd319e34a8c668be319dc33485f09f4f27244b6842313893e8663d8a75084631b27bed35f2479355655d8d5d085235c2503d5af1ef91486a158520940b281495b8a07073e35527cac0d915c93e3613494209f032f642118bdc9acf359c68f40cd81860332315c9810c5625e27bec0d910c13dde4bb8abb07522ae27b8cc5913820ea462b4f63835e0e4a7afd1bb214205d48754f5ba15205d487740578c6605ec02b4ef59ace3bd455c4a05940a) (ReplayFast.packedGroup 6 0x18343224519804614627e1c5c920bd240621d8900811f023cb1d4d0b9a16370e2568dc2940f074483546d783ba4aaa13ac29b140d091e13a82468cdb4a747e1415f854a057a204cccb25a10e4e8ba8212838f05749da93b3069227c46a5866b0cc219b4338919f02c2350c8a9868107820f4c48989f91a6a0e4c0ed82d3038e077c2048aac838f34d41e081c7282e2ab40c486d707ca0fac2f78d48a2a70e544fb9151a7660d243368161122647d2182c477060a51da8a7cdc51bb9274e12b89d2a29b114c46d514b854219f42d9865ea1174d1c9d64f5f839607340e789729c6b3d7c975908b02ea432a056c45b2d3900460568e35002143e6555897507522ab287bcce10752338a019c517006543d687a868d0d0635ca87accf10cfe33d2872c3a529764d427fbc02f004613cc6f9831b09fe1d0c75b94ff0bda00ac925855f03a64cfcaa04e5586063fdc72a87fea17f149c790507ba54623da80ad01520f643e2722c3231c9a4b9c722507ba1ee41ec275801f217e439487a91498c66451e0bd9396a28b177c093882080ab111402a513f8062516ca644a6593ea299289eca0912ee278c74f8a0080eb01d4b064a2189222882888d111067a457218cc31909e617b2897d13f0c5a44f2027c2230462013a7a1cf4304620bf20b6d15f225e4084881915d02da455a836d1552272089c8d54b73a0da459c8b0862d22c9134619184d1099a543a37ec6fd2a81181e5228ff116e5083e303820f257545063078c1d04be30fa235c02708d53b2e0148ecb01cd44de07781df2629447e6928cdb052e3102880c15b1dae09fa809d013220543468ad91bd0bb647021ffd49907fd432621e8334a1074614843915b230e4324383917ea03f169c6dd4f99a756336a71fc68d053a097c2d994ad106536c61d9864e991f0f644c84ad1a4522b44592828916112b46145829518451af68cb84128a6306f471f8254800b05e4002451986323912027d083203e007c89b911f0a3253a435d86bd24961ac48a89101005e5504027823d04b2045c6ec4519a23e007c8a091530a324514279827d0e8e37cc8a84519a2a6026c8a4911f003e450489b91512202146417d832305a245341f08363229e452c2989146901355d402747d18136323a28cc4eb003e13fc017837d0a36173c13e86b30e02014c404954084fb017492386bf04f90df602e87cd0faa1f4492b86c304fb1f6ca65807905261602129c4eb0a324e3c93f40478c060a4c7cc4019808e00643234047a5224f040b48047232245b484487312245011e323929127824e7431093f31dc648dc0c785f301da0fac20b94e50b2e231c1248db106762b4404393f12b26094c049833505a6011c1be8773127a1cfcaee8d0b2bd5011e0238ca72bba09f46674e6b80be39ac9f693e0845708ac96e90d0a7970cd41bf8338a5234a449f28a62a5234fcc9e3510da5224434132826314bd4f1e91b8254a78748dc2ff534fa69e4b229e0cc2b031d4efe05193511a154ef69338cee8eef1ddc15753b98d12178a9ced39d031d4eae4f18bb719e633c40aa8a94a743580c940539da18a55929cbd4cf27da16029c8ceb107793fa60c894912859067e7f4819ea71b10b43965387874e4c9a9bfc3b11d394dde69f883292bb0cec9bf41a38d0225740d18e96a68f1ee40d09346834706840cd81a3287511c60ea84290b6209a493941558102152c47e40b984d21a142d884290a9602040e982a301f61284af894490e721cf439a86e10f1606a43e1813128ee018c23880b904f2010c02481549f631a347d844c79b8a4fa20cfc44307660b940cf84c70721476e13491daa64f074c02684310d1209a4b26963c8f3f1e7c9935375810649ec16a86c69fd30ecc17286650ce6110c7f4471d8e3a58ca9aec52703f505ce013817327c14d56a288e22a693575c452533d99de2ae41318c56a66f09741318c149dc71994771533386763a82956c1e311b524061e98901253219ac9564d199a4227bc1d08d18a0bf0bbc20c42ff86320bfc82f5331abaa2d2a83cc3ef06d93d6e99890791eb54cc686e909502ee47227c4c6591f114cae2a59600a64b2d5c1d18b54a647338c5a48d3d1a0e352a647c561191d167e316859ea63b47448e4832320853d0627f81f28ca7194c2f14e1b9e822c8e70d82951645404e01790209cf7404c73d52bf8c2658e2922c05f068932c62938cb08bcf145c2f351f586920e3a8f9cce32bc6350a20dcfbb083503262c180c8a3e320048fa91f309e247c28fac4eb09da47d270dd561166132c62788e1a959b095c1328cb0932f4914307447d959a3062065c02325024afc027406b819601ac23e8996a437177c90d531b8bbe208209bc13f07de04da69fc5171a7d4c4e0bb84988b3b1674aa14d9b9a86366c2128db2a4a3549459e50618ab241826e1c7771b85342e3bb8d0b03a6279a835c1cb20d53efe928860e9997332c7df4d0b8eee370c54e4b378d0212da2e2cb371a1512a66ee85c4858b13bc16240cd819a12a2926cc170b7231aa6e1c1db1b8512a692684a8a62326f416b89c8a4ab004c92a4c7f98e2108c63f530b99aa28e2978d2f10c1d35e624e84a1094635e2982c25919294bee919815889f3177c27c51fb8cc647ea966d2cd187102760ec9355013924a613f953712514bc64e48421138904b68e4913d238a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x380c3a48ff50f56551c7f34e038ffe009c00d85330e9259c47ee4df587a635e26f6c2dd006238123bec5d90efa3a626f3c4a1093a176418b84332af20b12299c4a1093a14ca6f1c49f093a59ba249c49f093a124cb464ddf87d222026e5d40d2cf117e618085f890cf4a3474c4533862e14cc00d446b82f611aa3ffcfff0ffe219c6e58ddf1f46221c7b98e5d004e0b243a384f31de209f47a84ddf893e127472e833f1fde1d8c3d5849502f63d423ffcffb10ce128c72e8e1106460c6c7f18f7322a61ffc1f08fa31f9241e4aa296752029372e7c58dcb1ff60c3c7084ddb804e0b226e5ce111cba128c250803105ba1d3c3a187530ec21d543cc8867093a007caa28fa305923dcc8a98fe3086a049c79b430389461284018830305b9199e32e866719e12d2e0268b1f274e04aa333c4a319d2127467784a119d6067c66d849f19da069c4f18667152a23f467986951201199e24f8ced094233ac24e8cef03c6042c333424d849a15d258dc4a71b9526564199461101919160ec961685ff3d4c322831705fd1916322830d06164142322d04b23bd181e00782f286e70ec49b94131809a074c3db87b90dc2490409881a1163d00ce32385a727a6191c9ce8693095a2c6c1ca83b50762263c94c81c9035a078c77183f307ce162c28482d31b8a3afc53193f30c8a38d420b85fb06e6181c0198995198e4034114901c8a134fcc284905e9637191c34983ed097d263e1f6864686e72c6c1b98b4b1662263c5a484a30a9238fa5b4c9bf185e312c67f8c42932b26543078f170a2e30d44e29297171526563078f1718d900ce5b482230066291c51989691472145c2a583a7080900ce026899d2b2a00cc4ca4dd181b20ca235ec991169e0e845ab417382e61af2063c173018d0bde0b982f69b9705cc77a452182e6148221bc173086d33760b98dec85eb05cc17a461782e6185a007c173001d16160b985848a5705cc29544e382e6138a060c173018132c61d495e2992b13ac11f81b8947f12440e88e1d25622c82303ca330c0e291c2588a3e963f074c9dd4b03a02241920ebc1d703962d52557c72b0a2e0e8c7c44a1b84d2556a4ffc1cd039e278a4e6ca6b04ae29fa400d33714311f5622b93b68f8f078c8a6479b874e0e644ff46fd9e2a33ba20cc43d066a106420983e9144d1a7634e894c8d374dc46764215842a3c4215ec37f057919dea6b8b828c973ea491f4643986231646288fb1138118de1d7836e86bb05cc331866b0ce60a141ae44afa3d2413495e916b223a479c2758e4507e24792194d00f21c64384275863721a60ca416890c3095e438431b90d306520b4487190c30c860fb422a90150c8e437c2ed862d1ae9190e87090e30ac2430c194813d19ba2aea194d0e10c86438c31b90d3218613ac8078329095f4364196832720ea437466e90d5003e4c6a194d0e30c6e434c807864305f612bc19490d5006239c43ea86b72cfa41d2257d0e30ac2430c80784eb0c860bec86e8cdd0bbe598c3ea879b21be12bc21c4643a01e41d485c8677202a438427f81e721c613ac325863721a6430c04d801f21b239141b190dd21ae437c1f086428cef438c87084eb0c6e434c86183ed21ba391400f90748c9718dc869867721b20d8c83a90d721be403c870801f0c6e434c87190c309d6192c85c4677a01e18dc86990e30cee43841f6832121be4054323862d13f919de86190dd027a337418f89748c6f18dc8074671aa8a49743a18e0c8c6f18dc87046698cfe4d0a325c1e709fe391486e83ed07c24054321c00b21b518de861833d217117c653c8299146915ee2bd85f118220a6460e45f185360a5464a457b96322c0414b8b1e88ef123c3008149039e1cf439b86ef0e661fd4a4f818126d211dc97080b10af50c463258636854f074c99c9434854b10fc18841bf85461f1a0dcc4ff0df906c6375816c82e705cc0df82a50cd206c40dc82a70cee04dc0c68b030dd63c4c53185f707da17c2320ca1b1b5d1356191917484df4cc4a389535148507d615b805f03e9088e7af95af2615088627789cc83df39e418b84d4830f01fc0f84173844205cc0c38f4b1fe654a47278ee90d363c220c3c173044254a40c382a5054e07bc7188e251c3e088c71541ef89de07bc1378ec71bc509be0c382a5054e0cf46ed8de71bbe088e111826f047e303a0f7c1871c120cf4799417382e607bc11081871c9e389472d8dcb0636084471541738442009c40086690ce21904159818703ce05cc7768e031bb6383c55784ff0a4e32c441192871ba2190c2b883e51be93bb601382a51d8e3ba47fc8f4b0c5e4e5c0b486ea9d8f009c0c38df3067a1d1c789827d1d8d05ce40086690ce219041528ff31c123d3c776831b00ba1bac0b48172895312a490b522187760b3c1de4a0593ee0b3c5025197816200bc3ac51879f7623623acc02102461d628bac02f230e17648ba5187864623ea8bad2e70c4942d6017869c8f13149402f928b27da1e2224cc4af093142ce8e892230c5e4882858d0b102f205dc84c50b1a1624742856d0ad212942be859862f216942b6857862f2159455e84d81752341039e0e78eda815f02bc0128175299a4e7c073515386c61ffe19682d0862b0c543ff41c5856a0712126c24d0e2541ae0789569017e1ef2101c54b0405194e06c82950475192e3258652a0bf) (ReplayFast.packedGroup 6 0xa400d819507e6018416e801b07e60d8c1f3833f00d60c0a19fc49f093a3e5c73b96731f1d01aeb3c87630f0a1eac19f806b079a3ef219fc3411d1101860ca806105f60b4216ec88110f205dc16e43039fd63a440358f9e832b3da40ca8f6c859b198418441959eca00a40ca87ab058a3cf20cac7dd09d63d9479e86330b023b3a030c029059a0c0c0308195067e063c73784a306ae067c1da8347169d0d5e251849d06ae0d1c5b04357893a0ebc5aa834782ee3d9219fc19506060d1c25184a1076a0ecc6a741958606128c250849d032a34cc69383b11a350c2e0ae8786832b0b340308e6f060600a40ca8f6502ee0c2c5a0419580c20c0c251849d032a0cfc695837f06da347a19fc303059a128c24f833e832b0c0c16684a3093e065419fc1e103120574177cd29076234720cac2cd144e006c251849f093a34ec6958f7502ba23dc26e8fc307c6106a030c303059a006c251849f09421274030833f032a0d5c69d8d2b1a663dd40ae88f711c606241778f6286af289c00d8327065a2c3c1a3cd79075e27ca0cac061144e128c24f84a103c206240ae8195064e0cb41d9931f294a35da0cac01b093e128469883e707da3d1c0ca433f80c2289c00d849f09420d8c443833f03c2062495c815d07662cfc698433f910e0184513801b093e128424e833f07da34ec49d8d32867f221c1b18a2700360cb458789f280c300a40308363067e0d1a185c4a3093a0c2c1da83af16c10d1e1b18e891d2239dcb3c87630f560d061628328867f006c1f382cf061605dc7de8f9707aa0f32030c01b00520b44193832d07ce0cfc6e98def1bee3a54030433f867e0d047bd96771ef10d061a084410eaa5a047dc433f803e127c2508e851ce63a3473f8de9099a45147344303859a00a400d849f093a21ec440830310f205dc19f83ed168e0f745a2433f805221e40bb801b0946127c250833f068e2d7c5ae844307b90d1e014887902ee006c24f84a1033e2d941f683dc867f05dc251849f094212745b08b6d16ce0b941ab430b8946127c24e8b43168e27c45a2430390f205a444082dd85ba1e9cb4842dd80361dfc1e683e710d10b36014801b07e63d947b68deb1ed23cf4767801f09d64522162c49f093a05ec319849680c33a641a08e048053006c0148e1700c20fcc71b406185ba0c0c1668e41058a01840148e17093e128424e95691c4e54b43c08795086639442ef8e2c85bb05a418582dd00463732185ce4b093e12741c442c580c2045c250849d060610d43cc8749058a3942181c30b00c10b360148e1707d6006a030ce47003600a41f88e168053395c0308e370052006c250849d059a1d0c3a4877f0f320f3472083e31c8e0c0c21a830b862e3942181c01b00c238dc01482cd0e861dfc1e68e4107c6391c0918dcc85bb0b3472b42db862e100a030c01b07ce39041e687830ec2018471e83471c41018600d83ed1c8e21c44438dcd088238ea00dc01b1cae0c0c03087ff05b639041f08e471c9659a471e88871c760b7472842db8ffe127c00d830b1c2e49a43c18761067e0c0c16d82d0867f006c72b830300c20d8c19f8e3c8617006c72b87ff061639046408e4a85b7006c728830300c21ffc193832d1c8e0b6c6e6444189421274091830d1bae0d0216dc3c106460b6a1a0c4a3094259aa185c3e906070c2c1a0802306050d0600d8e368617006c6e643038ffe13d400d8e571c964e84aa3406190e2006e00d87ff10d6018443488790c5a124c43d8ddf0c5a127498987ab0fba547c4394061990221e200dc7ff00c213c418580272d064a043a487ab2a8e3ef418587ff00c2006c01384f125021d243d595470e861d3c6e58f9706063f446f38fe68607003c7bf83031bfd0c2e03087ff06160d0422083631f2e551c3d587dd2a3e3b52220c34100360b42207c415254e104a1e5c44124c90d0603087ff1eca551c3d587dd2a3e3b3a185c7ff00c2128caa287630f56551c7b284a32a8a1d8c3d595470f0a0f2c7de83e91d121e247a2406b80be128c24f830a80c301ac7ee80611eda128c24f83ef1d223fac8a98f9f00be0c2eb368de280d701ac70542dd89421274185877c80d701ac7c387ff0946128424e830d00620b743aa8799086617647fa406b80c23db44438f9f00be01847b687ff0946127c1a087630f0a1eac1e596a31f8901863ff802700c214cc7ee400f881e0dfc1798d7900d612ec00740618ffe01847e283cb0f0a1d24b4640619fd61ffc24f849d2d1a1d243d5849502ee0f94748401b803601847b685f91fe914ce2998ff480c30bec3ff8327065a3e1c7fa969b1fb9006e17d87ff0942127400d8327065a018416d8ded0bb210cc3c987970e9e1ea47044ded894612847c18e0500620b743aa879907d2384216dc4a309420b6c3aa8dfb1bda3e0a6fdc4a1093a176474c84331e1e3de216dc4a1093a1e143cc83cb086617647e0406189e212847bd8fd51bf60184793401b8ffe0bec25184a11c3e3da4013801b05923e0c3a187470e9e1f6c16d84cf10363f9a70fc5f91bd61ffc27884a11c3e3d540308f189c3f1ffc00f84f106563d8478c8e451d5938467ea84a1093a59fc7464e0f90ce0b222fcc01b05f61ffc0138e0f0bf23e1a707c02705921d0c3a4874f0f56382674c95471efd380e251849f09425a146a7401b85f61ffc013832b0036)) (q (ReplayFast.packedGroup 6 0xfcc0538334888f4e1c4c84441887a581a188c67f08821ff418885e310261964aef44418cfe1f9c408847a886b103c2098b5888672ccc219840f16b110ce59984130d1226440ec82af0e7a1dc421982d305ca2d3c4068b5688671a244c881d9055e1cf43dd8e1916aa112c0859265283e24ec5ab92c513ca106e19a83e725fd104e1328b08881f2d5c8fb8b55081e1efc39f89910d1a58745688883110a1b2c578440f932211345aa85c1258a4e2c2f989e487bb264458488330e721c7c30f83dd168211642fa840387e6544a1eec4610bea162c11d43d59876216c53a43cf85a60cda1e6c6890c890e260928de486bf182c07241eb83d61aec72f435792b62884512848d14550d1e3078b1108422c321a0ca471472099451a433fa48658d218bcd5b14020ea46ae4303a5f6063a0dfd5dd1f56108c1e74001800206fa180c00122950bbe0008e3e85c7000483042478002091a16ec00125410b6e00086228597000437a42c780024982162c0010c690a96000886483530004a5a41a780024fe20d2c0010f89066600081a8832b0004355417580021ba20b9c0010cbd01ae00087ca80c300043e140298d224bf200dc42d0d49003e7db94071da500060b98061001e0004742801b062e3a3200dc01b054a01ac0ca84a3093e0bba00dc17300023a3403081730002003c74282a5033201ac0ca84a309420c5c0d28e73059a0dfc693400180d6003c00d82cd02e601ac00d830b032a069c1d882a5001e018401480010cba128c2508b5d1a4e33dc0ba8d7a8037065403581a707620a9400d800f00c200a4000865d0946127c6948cf91b060b140bac17502ee1ab418b8fd0858b01840148e0d0e921eac24f849d092a1cc477241a7854a01ac0078199032a0ee41bf81a7003601ac3338173094235646ae830b067e2d420d3c6670002127c0d386511c6637741668d1d156e328450182bb84ba0aea152c00f033201ac0ca84a309420ecc1da8e0306ae353a00dc00f00520184013849f093a3fac7ee8ff505ba0e2416d400f80520184013849f093a0a94162801b02ee12543d387ab0efe1d241e68e0d058e0bec0cc81951f0e003c7e2401b883a05cc030801b0b1639847488dd31fee3a32162c173034a3a3401480610946127c250849d02ee12543d387af0f561d3c36287491cea1324171800727c10a960b98e8900c2006c6ff83e31f7a0f343c287491be63f9a0d2c06109de00a4013830110ce0b2a0ccc029034a59e43b187ab033106960b980610052127c24e8f971cee05dc24a87ab0e92252c7cd419980c200a46e584ef02e63f9c6f18e8c80d7127c24e82a5034a34ec0cc8b6d094636040b9819500520b141bf830302ee0b74739806b1d19069624f849d054a0692181c195093e127425182a51b020dfc0308f7f06023f9a162c06105860db424f849d1ac60a960cc8173032a00a4030802700021974250849d054a0efc1dd82fb1ab62d546b5866705ca0b7416487490f560cfc7448e73058a0c0a19fc029000219740bb81751efe0c0e03586ac85bb05cc1a08028854b06640b981950052128c24e82a506920c0c5b08d89077a284467d82fb05ba0cfc1a0ce9102ee3faa19fc4a3093a06645b0802900c2009c32b88230a4e32a43378cce85bb128c24e819916c205cc0ca8061058600a400d858b0002197432b86511c460a6439b96250d5a1fd4035863902ee39cc6fa832b07ed0a9603082c306d906660c78173854a06640b9801b094212741f583f10902120c33581b5287231bc6ad42a5833205cc00d849f093a31bc6b141a5894636040ca83af1ac5066600d84a3093e12840cc81a5054a0fac6bb844725a6198c99642a5833205cc00d83eb254a4cb20d2c173019e0654030801b07660ec40d283eb07e20a920d2c195076206640f1801b07d63564223835f25a506660b980cf032a018400d849f07d60fc40cc83b30762199c1528ab71ab2359468e926d034a097465042a589424d7c24082cd0cc2346c6ae83411401066600d83f107d6033c25184a103320b3419f8d4e8333128c24f8d51003631bc0b9c0cf032a006c2c5849f0332194424e83eb07e20d1c936835702e60dfc15283cb0826105433581b5090a32ac6d48d6315ae4cfc1d784311a7505ce0ca801b07d60fc4067834706ae128c24f849d1aa636042a98173093a128c0ca801b07d60fc4067834706ae127c6c09491199e354c2a9926d194e0f5417581c309d20b721eac19500360fac1f880cf068e0d5c1de41a5800219740cc81a502a20c5c20243578946127c207837f059a35446c18cf9076a34a4507835725324cb40d68ac31e5e4e1c6c243578cba128c24f81a70cc61a549698d8511fa2b0a166c9010cc60b321a3c19500c2000432e84a309420c0c19f8d4f1aba356467583b32922346c50083410cc21a546e48d5f274a2b4441b4341894233ac2518d4f000219740cc81a5034e4c7c99693a515a20d0455a433f832a0184000865d0946127c0cc81a5034e12841da83b11aee35ec5068d2719ee5244666833f263e4cb45ae8ac105160d06356831716950cfe25084a3093e35dca488ccd0002197433086930d2a37246bf8d7d16ba0a3441b4303893e128424e8d791ab60d246c942dd98c6362c11c8d8c832b21ac0308879005238343a487ab058a2102035c02900c2009c1808e0e80c3) (q (ReplayFast.packedGroup 6 0x7168c0917b09fe1d3c9258407038a45b44439173056a550c2969610838b0acc29691228057007c79184d3038a45b475b8559005507168bd918109d600bc4439173038a15643bc86490f9a154476141c5a2f64604443917309a63c8c0e284d709a6007c017874f2496550ca648f41080e58440818f210c1107c6187831b22e6221c8b640ff8116460400f917b005e0144a6f86af22da1d3c9258887080e45ccaa19611293601743b6878b03e1022e00f84eb06421f4203cc2b709d613fc01781e71e46022c03c87c10de61bec35f87610fb61bfc29d8f410ab2422400f805f01fe551472f86a72a9a0d14041837b039a052407e830582ea1dca03cc08b230213ac18285590a761f7c3ec874b0d3e37cc3bc916d061e01e48b9430581164604791802b22da01e48b980ff2111022e27f8ea3271e399a03cc32721120b4400f918d00f2022c8c9402b89fe0c6c01583050e410716275837681ff13ac0f3830f1e46007c02f80ff086602342a881c506ea0dde3e687d72a7e0c1429f43758ada00c415a874f24ba1a6426c94c9068a02a48c4840107bd0c162d685fd0b1a19f40308eb4838b017c00f84eb03ce13f4018830f056a07143e093fd0df64fd494386af0d761d8437f867d2a32598472f83451e82074c0a28601054907c6018874f24961364a6489591e8103fe02f843306ea0ddc00f81e709fa00c415a84eb0c92101c96081f10abe1c0c380924b0dfe03fc35b86c30d521f6c3e686fb2a32598472f83450a7e54fc2da83c703a60514300846d0609022e276801f06c646348bd91910c5a1c143ef86c30116457a03cc05f07e610d40bb80790d764974a8e83e7231113d61f9843489bb2b1c31544cd866e0d8c19a4445888a5232264ca95157625dc67f8ab2895310f426181ad25f218349e744a394c610d224bc49d092e423433b8b771552539a24bd5e3092e2c440e689c8893b26f461d8b83155230e224bd5e3171e4d2463d44958d2218fa1c5c6890d0636e20c5cc5918624d245c3403b80760c340c588fa800b0014318859a836f06dc6df83ef08aa115c0c78c5b081d06de24b8371036e114c111844f08a210ec20e849d071627bc7da8d23123e2a9468d8cdb178e56c434285b1053a3b6c040854b0e721cd43c587fd2566018491a856f09290e2e1d3913c836f4ca41f78787036e4ca41c58497889e34643cd8496843b08642c3821c894305ec05d449f83ce4ff224ecd21092f10ec74e84511aba33c455d8e9f1ae112560aa86852592080c297803b0a060e4c16f851120e1124e0128021200d120e8df847b8c5a46ea22ec081014a4cbca4d4449853220e2223c57d24fd07ae012817703d508ae81a822b05a20d8c8be84352332423c0bb919d0a4a00848b3864716e6063c04586bb24ba54748c583e1027a464c0918a48845710d4196919302460c9c8bb80312332466c17d88fb0d5e1ad43a786d90cb6462c8b38005095208aa21ad0cf219a13ac839900d003e41cc86590c31c6a18cc9cb90bc88671d7caa1441389ba172a207ce3501750f761338cfc854f483c317921084132a5c12c8c8c83af4a54afb413981f6074c026848281d3072c13392c281770a9c0eb8b5101d22ccc05d8b550842323c5ab40bb854e2ccc074868907ba28f44c881d9055e1ce43fe87230e3e075c5a885b116ae22645a0889308ba2c74a3d80bb1fe22d6c584861f0b263bdc104813908f60eccb2d4139805e1d6411d40bb83ae2d4415380e90d120f7451e899103b20abc39c8723282a51ec3fe8b5711322d0422e873b0fd21cf43b8878b0b6249cc2f485b912b215cc27682d301760cdc1ca83b3169e11ec0418ea12c8e1914292805f003e04e21eec0e90d120a9c0eb8b5103aa10a407d8e9f08e20abc3208b410b161ce4067844f0f1651dc1e083f8854f2ccc20980e883af03a459981d704d210d451e41d781d2075c5a082a716aa2ccc9928710854f2ccc0748e19147a075c5a0844716ad075e074899103ae2d545998433147a09a421783d916ad075e599843319aa03a43448a3d04d20abc39d87e90e7a1dc44c8819f169e020c2008883110a2d5c35e847b0a92591c9b69573101a1914292850b0a220b4ca64805f24ee1d4c3a88b1d0ec21bec30282ee81d32d5c15383dd147a03a458e8b3304ba02d439e87bb03ae58d44c841d796660f7451e8b57054e03a458e825d016a1cf43dd938d168212b40eb868b16b210742118b510b8217cc20784b5072a3d344778896881f279418483d30caa1852074cb57054e03a41d4899081d32ccc20783dd147a0a9c07486a4881f0a9c25683dd147a075c5ab8b59083a108c2168b5116821124936948b2c0e3cec16983c116a62d3c7a68b5b13ca18042a494852b3a3b9c3d943dd96b2369c5998b1d07ba095c58443dd96b22d5c153899107b2103c5a08dad019e407c1ee440f854e2d64216841f147a103c5a8448387364dd223dc99116ae1a345a786bd10750a9e5aa8b5916ae26441538b4108b647dc51e8b3303aa0a7434a870b0bea162463385bf16a2517458e825d016a1ce439a8723282a08140e18b0929aa2c9430d814309060652153c2a708f5120e0408af088f72bc48fb8a3d009a0e9c599868d010258f412e8c6716390a9e8fb8a3d166610742228b5101f60a9c074c2631611029e074845f07721c2c6d685f5261e) (ReplayFast.packedGroup 6 0x1ac64fe8d47085e339c13486b08b57588c2d547598a921a2c74947558eaa0e941d38adc8eab26041d1897e8ea734dc663474b9a9209a4671472f83823422390c9932b310f7e20e858b0bba0f7a38dc45500551c1622782cf12c9192e3258f5884a713fc12946f59c463f2c9b546e98aea31f410046d981de36b2361c43b294d1afe30795b90c1e336468b46a3997a1a8a35ec48323811ad6195838307711ac61ec8d4a8d570eecb0383be8b3b1674a8c45c78b8e0952351cc3b051a30a2350c1dd03b627aa348d141218e095c1328cb28ccf0dfc1b64369869a0ebc1b44433a206458c81091650116456a1bbc377086514b6147852c89a7089c269465f8536210a09cc42702710bb61d4936e8227044c176438b8d1a0e2a24ac5a70929085600b82148cbb075450d42cd88760b32008c05b002109d60b482748cb70ad489f41a3874a068a171c55f05c5195e1d3937686af36846cd431d872a0c7203ac3570f420e9c03a4161872a27dc1a48161279a498a252d2cb094915be2b7872e89930cec1b5435392ba4daa177c6811ff90b9e1738977152a2ae455d82ef157e0d4c1778abf152a0a5c5354353a6a624e452942e785ce0d4c55284c90c53116c63385e88993316c17343898b1619fc1c44391840a1f4a173c39106a62a94b1882e687230bbc55f85ab01762a54711873d0ee20a6417389770b9e2aec33f8ab320aa132441d84112ae620341c7c0710a722082173cabd0b5602ec1a98aa505de2afc2278657152a388c39e87330c522acc25f84c10cca06ac0d7838f07220cec173936b20f62ada314c371152a0bbc55f8abb10ba217c4bb90550c51195e2d580bb06a62a941778abf1576217442f8395076625dc5598a950c53020c2a4867f053a388c41d95732bfe191439e87350a22142c29b80710ee20deca8c86af0d621be42f285ef8b5a01821c4c38905c516ae54a897702d20d4c55d82ef157e19fc0ec8a53010229ac14b961d0e7a1b343b885ab1566415482e88ff1d4116ae1a98aa50a5f0ecc642435386a6316c54a8df90a5e25da1a9c977152a07641a982ef157e2aec41985ab0e7a11446fc86cd005602ec14c8a530f460c8c9a445ab92ee2aec54a88330e761fa439c87fd06a60bbc55f8abd0a2e246432c8ef714d50e262d585ee86a72aec1d3897685df25dc00c80bb13fe2aec54a868d14d60a549ad873d0f760e2455e8c5b05de2ae47bb8aaf06a63f4a177c389157a2a5455d8019017629ac14a935b0e761fa439a92b30e7a1b344bb868d0c4218a45528a530a9615d4964865729720bbc3d188a50a4e08f4288850b0a7e49f4a1b4657872a193a314c73b0fd22aec7928a5287132a5455d8019017629ac14a935b0e7a1eec4bb8691203e2a941c4852f95760e9c01d80bb14d60a549ad873b0fd21cf4366868d14a652843d18323063611448d1438995762a9454a8ab9095a1cb420e865686a7294c2a58a95157a0bbc11e8353107a29aa177c54b01022a540ec829d157a1a2442e885f124229fc41994492c7a1914177873d0e6a0174297801f256615d40f6805308e61abc07e8f2103310d4e2a580810d12177c28588332c7a191439a801f256615d40178629286d00ee1c482d100760cb463385f507e604f4a4680bb0bd238d201dc38905a20cb41dd85f507ce0c9c01d865b06a64bbc8fd81c280770e24168832d0bea0f9c80f83f3064e0dd40c780bb0c3e3d6c8408329238a00ec8d7465b87120b4419685f5203e0fcc0c789e48b030a5c49c82ac87130b446dd83f30b020b449c984551b760fccb4e8a0524aa36b47bb83e7071217a46338f71267a098c93343898bea0fcc96c82d1005610d41c481232062158480f969d15064b5c81741b7872a06da32bcf6725b217dc25585c10bd2359c0154581831e16020f7c4ef03dd19564ea83a313ad19464e989e08c93118419c463f99c60e9468646358d964b12315cf9d1f1a29d41328ae28b8f4c042e387a488fb11f431546318c6251345cf860e8c632e5c5c1825b178518ae6488c3b04b6344a23ecacd08f9188e15693590715185616287be8c1b33c41d389e28c1733bc0e08cec8c0b073c0ec89888bf324e4b0e45e9943220044e6459b948e098c59e45898f462e222c3c1d90a75160628780ba8afb170c4794463918e118c01540738566009435086a30d321afc36c874300e6038402688aa826310b41d281311ff915ce213835a8adf1eeca42453b8d061deca4942078c06081c148827a8a67164c2f3452d828e5092295c0750f42145c5b84503835e596226bc60f14ea30ec4a48c6c89a71c6c925823f0eba00247a0446d82c2500a219c3f307ce04f4287818f146a25a45228a391466152c2198a470b4e5a745248a43052e24e49a9443384ca20f421a917f2052465c8824401864618921efc5f51ad10f1e9018df286ef4194581905886eb063c80580ba83e3515c6a441c58dae139c59c40ff8d9658d203cc6630cd619cc94d852a80a308c41179014805740b48c79107005601e48c8402b805646440459088805746448448051012a02640154051803e45ec8c081f1005e03fc02881c50d5d01e629280788057007c8c084eb005e3c8c8bd81f10056071435787430f9a014c164916d110e45cc28f95092246156415a801f09d613fc01781e700ba149c9fe87c105be491c304814b2995)))) (q (q (ReplayFast.packedGroup 6 0xf4c4a140978f7619d439986ef03aa0a740a48f2901ae046c04b81988313033c08c8188878b10cc842424b81f216dc030857904950dde275801f1c890c661f7802a862b0c8c36840e5a2c6032c19491d501ca469c84c90b10e6244aa072d1d5062a4114065832907da0f848eb80e5238d0c560658329208a04840108315027a0c648ea82d121320d8c0c791d1216246d451d8847109225a42928045068a471c1f391d70c8e18b4524434580be02c4626951c86334114065813d06520484109c2cf05cd032e82280cb07de472c09391d123aa0fcc8eb86470bea328c316837715cd032e8ea80cb236a411488b802f21320c548d383192396084c195872506e219c2109d1a700be0adc822802f03ce007c8d882fd1bb61d0c3a7925d0d324a4c1a283c50801032e82291d5222e00bc84c801f062a0e547a4833b0196025404c8489234e0acc2798319239616646ed85ed0e86045c08e874f0b3e46c472a82130aa2584485f86088b3f0cac1bf8dc514f91666244831505f60bf41bf8dc50b320ef2271c47f09c516668ea9099234e38343a487e3208a445c017831923960c5425c91d109e60fc41f2807b265a475c8e38a890b3d0c6609383188913445c8229099003e0c548a98887239646c41f481270912471a065c3150196469c1b1915307e617d46518a08819741148ea9117005e0c5416184f329be0beca8982fd06fe371406583bd022e12ec9c889d888030f948e34315862a41148b18401208a46f484c809b003e445c895802f10124a3a18ad1d5234e44ac27991bd208a0c543a686c5251e4262072d163004202c42b882330242039436d87f7103a4742200c1210652049c1f791ca86ef045c8e8837707e60fa48eb8ca3238e475445d912a86ef41148d39513292e445a118c1410d79001684380052146402419e907e800b0ddc85387ff213e421c2ee823120ee08cc80481232142001484943778ffe427c1188377213508c684d83f3043e426c85290930ffe427c85384f1210e17741189009100216643f9869f2146100483f48018ae20fa484e47ffa1360fbc84d907707da426c85390a320120f8484e8197210d0c2e1b782c3061645440c789f703ad0c2e9b98dc7061619841f28dc88fd705741a847dd93f2350c0ed8c4b0fba2d2489b93e501de077c6618fb71a9647cc9d8841d091646dc69e8c99096652c469a47dd9a8605a414a93b10922582424a8d4a8fb302045e84189812a06240a1819889c3073c27041f18fb207c413291e08fb325041eb4241810201ac16e8719048215d23e4c43b1a711d563aa90f88cab19541d283a719591e6e4e789c90916271a393c25d28f51b4e20494070c3d19de191963c815f19dc22c80ae8cef116409e462f883a36841e9918681ef03d407b86a68b4310749db4583828e06622b2c6eb065113665c18a4f01b22bb2269d2010ced12be14b93b081c7248c14b80e28907575c2b2447b95c2578c55143df95aa36942d042b985ce036405d42b588a2319a0bfc04d02fd08fe8df91bd09d6456c8de903d2126007c81e910f1c8a08fa153c0ef252108fe1f791b8843f00a410f83f3028211ec8e0421f843e46fa108c52509fa0ad427586f900620ad492e869909b21f241a241d780520fbc10881d70906075c10fc3f3028108460eb83f3028247020ebc3f30c8e075c8ad91b9238217742fa831d1a99075e1f9864703ae483495b85f5242a3534191906883af075c015823107e64adc2fa860e83af0fcc32381d707be460a0ebc3f30bb217d46a683231462345c606838b01020f7cb1e4141942a0a9a06fc9e5059e1e82057c3f30be902a663f8a788053426c8f491a1225a00a4873802522ae02a48f581410c5e4e5a054c0af228641342c1802921ce455c84d8025225a46848f4916b0fb21e6c741826d247a087c15c80a901be1b4c85a911c815f00a4873909b225a468405791e8805312bc8f491a123d618bc0a0912d0a4e07a48b591e71cca413488e87d90c1e13fc1088029228623b43b191e30ae2075a108c205047e089c26982110c1e1c9ca0d826b009a26e23ecc231045e47ac25790e68fa33a84a1492c48a0712fc28184c08f97099456443dd87ba45a23e2d58915451f0e2cd8b05146a0974580459b8b3628e412b8a368b37098c12c8b1886833a1c1a082670b351c5e0cc871704051e9e0b894ef0f4d1f060c782e706ea02ec71a81271eb51ebe30894128f5716cc3d4457f8b521bac2bf82828c970ebc32547a9a772538c76d40af845202ba3d3cfed14c51e562a487948f4b020c2a492a926d91e6e826812121cd1e5e2a587958d0a15a20f5c1eb07ce40aa0f5c0b103d505f604a817c8f2711842fa458d8dc21e2c3fe84ed8eba3b2401884ec82ff076c1d2889b268e366206bc6010d0607540a48299091e1bd4683878f01ae05fa2a6c2e506922b3a276c683053a591491a84710b6213b4a8484fd0b1a1f3434f874f0df217943f5854d00d50c7618e877a8f1f1bd49b8846727911e1e875832121e510062ec84008f0b2ed43528bce844313fc110407582c201d23c1c29b1ba102e623480b88f030e8493d477da73202ea1d6c0ef07591dee81e91bd06463b823bcd2cb19b907c60f889fa8ec7064491e90531e3512261868dc109111d86a5783538e660d4a3afc2951f8d035e06b922716c51d760ea878f1db5) (ReplayFast.packedGroup 6 0x45943989084836f025c87b83a904ae325a0c1c1ef21fd038682380e1206e401c072818309d6410c0db8363207614940e381cb209218b429f87d707d24974a8e903e8397038481b83f3038f0ca4249900b0306038481b81b706c640ec29290072086397c35d86c524ba1f84a8e881b207e0f9c82441b7a0860394070903706ea0fbc1f990412092191c2ec862d0bea35d2070d007004e03942779021039606dc2ed904907e2071c1f1832920161d3481f80b10dba03841338eca836f072c810900701ca060c8238e0d0e861d1492e869f298a40e419581b7077a371403d845314c5072e8109007004e039482081ef202d071e07284ef1cea401a0dbd00703060dc41bf95452075060e81e818301ca1584823418381ca411c0db95f9030506de0db904701ca405c27f902107e60fa41f790490bea40fc18e8ca325d2257c2b88f0b203506de81e80e5208e06dc81b95f9195e0b243a387db0816406a0dbc1c701ca40f48238561065206dc0e582fb07c20fb43239043031e40fc824862d00ea136c5bd84531f29072e81e80e5208e15840c141c781ca40f48238561063a060e80b82532035026615992c71bb5002627582c32a26376c3a2869f001240848208e4d202d00261619513022e04f46ed87450d3e1d243cc87e30e9a1b143a1877f004e13ac7c285ed013602640038009005e440c752911309a2177c27c9663099e13ec2af93e11046060c067911b10c20fac1e89110830710e40fc82e30f6624920b0d0e9003104966a686b11561046e8458f0c81cf4bcc9ea409d892a2f3204bcd2113f202746a18ce3012e039c5a4960918960a5484b93b081cf039c671809d1a864f9408d818f054e1a941ca88e68237027420e8f35276e2ab2073c9f9013a350c671868f012e34f46a586010916039c0b0961d276242ec39e839513ee1074399836b276e0cec1a5834d155a11d42118f35078234d42de88d881cf02746a180971a7a352c2458ce316923c1437a93b10676209a06bc5a7257d0276690809d1a92035c5a48ce30236352c7f8952301ce1cf45568693039e025c69e8149053a00cc4fc8183097e0ec40928d2d0106066407d80f906da34d464c86c1281e37741b082f4830702746a480d71692338c08d8d4b1fe2548c07387390ffa1e2c3708735155a073c04b8d3d029253e414e841d087634d407d847108d21d7476483c32c8a065402180830555049604e8d4901ae2d24671811b1a963fc4a9180e70e7a1b3455681cf012e34f40a494f9053a24ac4968395076234b4041927b0c8a0664024806f0232047c07d80f71a6a1f7c21d84cb21e1046e67180d71692073c04e8d49012e34f424782990a76164c62540d793f202746a48ce32c462ab40ea95231db61cf4366939d1a9624ac49680d11a6a10ec6e3839501ae49ec08d8d2c81af24b4495809d1a92338c9ce8d4b2c462ab4a9180d11a6a10ec6e3839503aa3b6c39e80971a7a05a4a7c829d0092010c06b811f1a420ec469680830c8a066402d814d1c91035eb118aad125a24ac04e8d4919c64e746a5952301a234d421d8dc701ae046e1d88d2081af588c556892d125602746a48ce3273a352ca9180d11a6a10ec6e3839503aa3b6c39e877103c253e414e8d2d010619140c4864101e61b0c169939b17a103460ea81251db502766fc80971a7a47dc5568ce3013a352c06b80d11a590276228883e812f348408d89f11a5a071c5a481831a96338c7828e23012e1cf4996845312821dc4330809d0676121c1b6848107d24b3a0c1c84d02350276a4d8bd0812f27e40e38ce30d06587439e86cd053a2d240e6811b13e234b404182cd1a6a24ac4968aad030603ec04b809d0b9e20c40cc927b00de01c40a3814502de010c34c8cc30e861f349af88ab0a3a0d8c8f741c79726046a0c1cd490cfa2ab40e9892b125a338ca91961d024b1ce439f858c8237338c092811b1a96058614b8c4a823704944fc8d43023618443d88d490cf22ab49b18b49052a312a092c9f91a86046caf1812502c2352c69083492a9e0f4c69a835708461f745564161824a27e46a181db0d1e0ab439e87bb023638745a481c71a4104964fc8d4303b61a3c156873d0f76046c1de81251a9638745a4830b1a4104966a189f9077a046caf18d210f5e12541b5834f0c5d046e0b08dbc81af2d240e5848f02921a0c04b82991c461cf44fc86cd0106380493d81190e19034604b89f903aa1a0c3108f05055a1cf43668b490e661eec70e8d431a421f640528043013a01c4377892b06e227c469e936b0f1e123ca4f80d103e9027604b86830c423c144fc8d212712035c0418d2c812f075434186211e0a0ab439e86ef0f762d2404b811b1a8619d42488e8f030606740928123013a27e208dc0970c424c8c1ca81d50d063c1415687390ffa1e2c370873f125624b41668d35106235243a584ec812f0e540ea86830c423c14156873d0e662d2404b8d3d26d60cec1b58d20812f025c1ca89f90136046c4188d48823718847828949059a34d204bc9f71b7e025c06bc1d50d06188478282ad0e7a1bbc5a4932313e2350c2488b2126c2330a04bc37103aa1a0c3108f05055a1cf43998b49012e350c1d589f10eea34f492e936b2a8a1e3a04bc39503aa1a0c3108f05055a1cdc3fa873d0f762d2442c86751a9210742118d350b82025c69e83492872)) (q (ReplayFast.packedGroup 6 0x33bc678868b277a076c48789110592107482d95e90b823774a2f8c8b19da3be40a486148593152c04082a303b647e41f38fdb054e1ecc026804900de4acc96485750a4e147c0ca8145828e0514374412b86e2278c0408cef19e2045c09583e715520a9c00f859c825702441df8117277a33c467789e30256173c164901f0df90b262a580810d16240c98c956f09ce255a095c41d077e0bec08b80bb13c602041518cef19e21a2c9de81db121e2444779810b0d5624ec6458ced18e63be40a4890326321ecc0ca801f006201bc07ec0fd08e502466788bb70a964ef467789e304c21074095809119b633a40d98ef3075a02ec13c82d306620f2c1f4813c84f3152c040868b03b620346ea8491127909866788bb70a96278c040811703b6243c48891f907ce3f6c55482a70f6613ac9598729259215d427f802f041e1cac18d8cf3007600a2107c52700ba007c02984730d5e1acc92b86f904fa083c9ae4091883a04ac66d81b31de6042c16480910ad506ce0578338825710746778cf10d164ef44f181db0e56107c6798ceb27ca4edc09e84b30176033c30f860a813f116c2fa40639862027c095824903662c1404f8c3904f2123461b80630256098461f901f0c1e30c41678c3b137a0cec1a78759083a10bc2108a67186a4c1c28442799862027c13c42619862027c0958c3903662c1403189bd187612440bbc44b0fa104ae61c89bd03662c140e68c3b00c615241d08083185e127461f84912b3a1fe41878902813f30c40318c3b0a9226f4041809f187e1a4c7f8947914ce30bc9f288fd0c1d027e4de81b3160a073461d8063010609842478c37059a30d427d8c2f1cb21db416f86e10c1e47dc533804d01f6027c2138177025513ee2008c3084c330c41308401859e0ed41b74261937a018c6178261186a0b7c30791f70272299a16fc063187630bc2068c3484c3018c61d89bd03662c14166843b186e0524130860f05be299c71993a302160b4c3318417101a0f043cf876a85bf30ec617854d1379098661789bd03662c140e68c3b00c60e848fb8eb114ce06b4026805505a633420d9cc3104c237e461c8401137a43a4533806318760b7c0d984cf186a3c0c2118c2f0eb2112e19d824885bf09846fc8279987226f4031837118761f4419d8249077a0daa130d0e914ce018c61d8549137a020c30782791862249c1304279937a30ec03190e914ce30e4217827905be30ba200c9bd21d2299c0318c3b273a30e424e901f0c1e10bc16fc75906760924618427980c613ec4de426191fa30ba031c063186210046178247872a4d5a0aac3951061018e6198063186205540b9c3af26ad055661d8c2f27ca055487491f7048d05560aa869508a209146184155937a30bc533804d187630e4216855480c730cc0318c2f0c1e30ec4de8b830a96055453390e9160a0734395855f1871018e2258c3b0c1e1a1461988c3137a0bec2c18a6703a609842db8c39033e30d42d88b83054602042a585bd29721e5c288850b0b3e029402180630b321c4c38a878b02e651dc91a85230aee0b7a031c081054603ec2d881d30726550491a87010f1a1e443c592470e2a0bd40d2820100c6148c13c81fa8b3f1b242cf86c68b7b1f9c3f2859f8f164acc2cf45b78c1e112c619858314ce098453182fb1e1a1edc3d9878b2566414c61a859fa46a0e4c2cccc3b137a592c5c1444b9866112c307859914ce16dc61c8b831e1a1ee492087b325661edc3c589bd03a6046c02187bf187630cc2cf868511862314040854b05da15d42de82c501f2004437145bd85f630cc6088393246a110461a45b79866183c225859914ce167c227802a8b3f10bc2148c39033e30d22ccc5830895163651191f90cb239ea2c1cc310af30ebca4a444b8c1e30ec4de8c2f0af2112c53345798a2e1a1421885790fde2014b2789188af31b3c3738b1f034250d2225c60f185e112c2afd37f1861112e61d844b187113ee02684fa8aab0f9c0408b82893b1274617454d82aa2e0a284c4e91e61127661d8c3927ca183c21585170939091e5c18b05187226f41d48c3f1c3a1ee43f492410f661ca4959868b259a230c462854b01024b247928203163e183c5338da718221b2c60f86eb028e091ca4344fb987213ec70389bc89f71a1c340860f27ca30fa27cc659080911d607d847489df012474144ed84c62062273c4eb0bad136e54e8973149e215442b8a8d0d1612ae36584b482bf12ac0af44d19b9e279a267c43f0fd5132e134875c89130ebc2a642558b7e095223bc29908ed11d60e98b4a8023009400841fd89e207f2236c2630ca5068e02681a288974b345574439931e57e21e8c9c9052e28aa122c3b1097d090e1518243048a1c5a19fc55507460f42153c3a9067e4d420e2c4e70dae0a9c0e2430b86160e9c1d189e6881718ac1d395a0880326f41d38c3a87371004517839b1b2110061d38399142d0f9e1d48fe12c690f8e6ce90b71bf90f768ca921b2446177490c43d1874a266a1d5d0f713c109660bf94be8073376401c826304b227421b0cf7d08d90d5e0578334861718fc4f441b7836e194432a83a304ae279a0dbc3a7036d0bd6151808102e90b26085844b26fa15aa159c54907322462155cff105cd0a9e0ec899884a73b8c28441f9839e188a0fad16904c60f720f7c905082d072e14f8582838f) (q (ReplayFast.packedGroup 6 0xb3ca274027a066009c811808f011640c2047c0e1011e10d48029031004e408c819902f0ac222fc3ef87ad02f618cc24c8318811f40c4070902f02f240cc2758561200a00942239018804f40cc1619019200a408c01384f31c1a1d1c13e80e0811740a4802808b086a40bc1ba8363204e023c0f59034811f1e24070408b87de40bc01583f307d240d481585d90ae222c480c40578016023c02b83ed01160fbc8a983e1086a08ac3c4870722f1022e1f683e107de420a02bc09b0116158402b9108811f023c0158323013e0fcc21a818f1c6a04f436a409f87e604f43e0408f8016007c3238b73011e00ac191801f09d6027c1ee9199224a0df4312409f8bea00ac191801f09d605ec9cb912709aa176421a8d4d1aea0fa49c0408f89d643ec8a3910880174214219910309fe023c1f7800b00760fcc3238b73194635d2005c1e722c20d8c8ac83e907e645740059166811f440c0f39013210a10cc8b080e1003e10d40c78e3501760d8c8ac82b70a4a0d148ae83e101c200ac09e8753062901ae2298ff12c4602ec0f1813f020e36ac9658e9d0772386406788e123ee4e8c330866500b627fc30f81f90e721c8c3fe80a701fa035404f806b011d03f605d89ff00b6357c6528d752962095c66480dda82a081414140d580b63c0401584251ac2357464f85930a2e1eaa053cc591882314c3078c1504be226204fcd2513de348c49f8d1c80d73a7415e816480cb1de428385f680b70244032939d0176016c675806b19e6027c21480fb014e1e4437380e900c5029e0358cf319e21a1402d8ceb013e03ec2148117012201949ce80bb13fe16c448889e31d6651dc1e080a70a7a33b40a483c301aa36c42278ce91f5a020c2a482d901ba03f4304846f05b903f67e684671f2503762a480830d0a0cec3d286091dbe14441518fd91836390a06ac09f00d6045c7cc40a7813e01ac08b809100ca06ac2618f98813f0244155806580d6027c05d90e91f32024404f80bb0b5601ac679805b19d6278c6788cf50122243c4888c85072a0ecc674854900c601941518bb6813f33c4035809f19b618340538efb00c5029e0358cf300b633ac2588bb6813f27fc0b48cf100d633cc67a867d00b633ac2d880911222278c031861f1df6027c4498c8b204a0a840818239196e3aac6769285029218043788355014e18ec06a80dd00de0c444088815102e142c391819905ea061c96f40a78cfa180424786391022202c3fe80610ab2178a04fc9ff05ce316c757406b812201ac66d845b0d2a03f40488df9012201ac66d812b014e0b9c22d8c67203e43d4048901f19ea02ec03180d908b6027ca41858b038606ac13a8ced1fd23bfc30d83eb0ac904ae048806b2c62336a07ec5bf0bed01ae04891f713c6016c67582e7084e18340358c8b176e020458f86c90dc217a46c7406b856a024202dd0530122243c48889e319162edc040806b02d243a49ce85ab19ea074c07c80fd19b6067c6748fad21ea15440ba8cf3124216cc12681ed059a0ff467686c70c02028c05282a500b6007c0958e4882eb02446fc806a81fb02440358df900d60bec8748f9880d733c4048806b1f5a183416f406b80d602442548ff127ca3e62035c0bb00d6139c05d8ced02924a1404889e3176e020464580630c3e0b2c8fb82e680d7024467984b5191616cc87a8cf5176e152c15080910c020b1c180806b0a2e490407e838519b5040600f80431c9103f64f180830542243c48889ff02921e040518175058a007c037810101f9139e1668090896b0b3467643fd81220b346768cf119160a844f18df9273a16ac6798cf521ea16cc1fe860100c2336c2a48385833e33a216fc19f19b504ae0a5814d196e0e146764091976e4ef467889e319de076c48789110546020404882e7093a04ac36784b5014a047c0ba412b99de024417389e31222243c67893bd093a10b466d95e920b604ac3df8773258a2034674901f05ca0b7c37e44b599de024417389e31222243c67893bd093a57a482d85c1083a152c040868b03b61c6436792c90aea4efc052805d005e007c2f98cf5096a1ecc3f28e1d29723a0c0a58e48896b33bc04882e713c624444878cf1277a12742168cdb2bd2416c2e0841d02561da43ce880d19d20b949eb82df28be0f0434d80ba893b152c04082a303b647e41f38fdb15520a9c3d987bf0086012495992c90aea149c02e83ad07973c840a2894c875b0b140ca8261aa8203dc381414581020512008c11901b200440ca409199e2152c4f1808119de4ef40ed890f1222045c04891f907ce3f6c55482a704c21ecc27583bf25661ca417d849c8123045c678854b13c60204677868b277a076c4878911079602441dd83bf05f616841d684b5263255bc4ab87b309d64acc394849da59215d427f8419805e083a1e5c41d02564ef467889e319de076c4a28cd119d202441df93b7075b107467786fd18e6125477982c982160b9449d412b85a60b241d6812b077602421d6c9e31222243c6778cf1277a0b2408b85a10102076c8fc83e71fb62aa415387b3006213ac27e830f25661ca410792c885930b4c678854b13c602041518cef277a076c48882e7059202ec16f91f907ce3f6c15387b3009a010c02492b3259215d4741869d0a3e052c0ca42df85ce33bc82d95e9085a170420c8cda85930b9c16989e30102) (ReplayFast.packedGroup 6 0xcc1d083950392589c6348c510886018c6e38b0b0ec20b3463041c9874e067c09fcc4113e2311c03183a7006602f46208395027e2c1c0dac4c90de905e60aa83a1074e0e546208c51033e05e474e925882f30e9c62081550c1e00cc62e813f0176187c1d08c51033e314c71187390ffa113c2d88735053a47342b0855b05b504fe1ca925b072a321430796230d1a0a741d38395006629a4620900103e202f4af88dc713e21ce439a8c470ffa18040bc855d00c216c409f41798c1e591409fc43b1889041e031868d020e47dc0318c5718ba4e6449c882b017644dc611410781020b9c0838dbf188242a462b410780c61a3401982e7010231041d38b1f24821cecb0e8df90c3d00ce3498ff10c8e169c019947918b600cc26181c9095236c434994790c8e169c2c58ff1273a188405d805b05ce04dc39c871f020e11b4629410788e203ec6b88a0906f2355a019c0330c8e3fc49ce810727a62b442d38c5b0c4204fa083c2d10067191c9e980330b4e3fc49ce8621020e386c1eb813f804e008e8aa91652242008c09f41078c8e041c1d880330b4e3fc40bc82ff1b8a298c2d24179820e12ec21d8107076200cc349836d279e094c23f8606828734fc5224107a68a5a549ce80bb083a23a40e481e305ce016c228864f0876316c09b8739020e357c6ae8d1b270e280209bcedb2bd635c2083c0fb0dc21ff46d780d918b2310444c860e8147028c68789eb1a260ea434581cb0286059c65f829f036a06ac5e18081026e2a841208106826f05e409b8d032716154c7dd41378146343c4f58d130c422f0c49e808102f21ebc09b8cfd1cb2339422b88da826f05e41a4813706d909060b38cbf053e050c0bc86110146343c35089eb1a260ea41e9848106760d2467e80830a921d64304841d01f249b464941cb82f2188468980a31a1e27ac9a08b15067633f4750893d178505e604880a399e6028c65f8179028e2e4c59e417993d6072c55081d3014632fc68989f119fa152404183a1053e090430480fb02f1090612089eb03962a840e989f119fa020c0518cbf053e344c19d848703560b349b38d0319ca03ec1828e588483072c55089f119fa05e433089eb28f204e467241cba65a19840bed4130f8d05e61668d0281474f4c0b3861d090e0cec1368d1728962cf43e980a3047a3fa2051c9eb039a344c33f8bc30102016c4f88cfd07423a843d2845d270a58443b987692a821b3c3f287010146591c92394ca82a7152c04082a30486090200bc0170af905369f286ea820750bc1f184a1194502f604d8ab1028a351c8fb8ce7017a35341328c4e817b34940a28d4701362ac470c8d39017a327407bc4531b5502f667381451a8e026c5589623169a27f404b810306f23a741d88d2e8137026c0e58ce681730ec46e3409b93fa074c05c80270246047c07b8ce7028a351c04d944b1da5026e4fe8097029a2d341bc8d2f210a05146a389fd013602f48ad414d828a512c6a340f793fa025c67388330e7a33147db817d169a27f404b88330e6a0a740a28d47210a2e4c04a8d4102a6065205ec3b11a4902e605c89fd03a605146a380970056339c3468c770f9102e6673809717aa152c4fe88330e6a4acc2ba87390e46512434682a303a624d44998179080a155c27584ff0a4e02e42e781b904964fd205cc09713fa2f54a2481d30a9605e42ab852710661cd49598575080a13fc27580810e7a1b34051805d189e1cdc39c868d008601240a28d47126a24cc6a6822d01723274aa08d390e061bfc16692750d4e03dc37d8d41040a034c0a683c9017905e61ca8c4f17aa05146a3893513fa24cc04b88311a9a05e405c81ab0a0234e20bccd2502f2313c04b8bd513fa20cc39c868d03a605146a389351266353411680b9193a34e421d926b246209120e5c263189d05f6377814702fa072a0a2cce7053a093c55880970d1627f41d481db126a24cc6278263253a1a9439e87350e761b3495987e917aa152c04087a3114a512417694b9003e047c275852700ba06540a29396849f049422c824f024a12b49db87a11a4a02bc126c36f049a0db2127d3b7012e1a2c4fe83a903b624d44998ce7276225542558bd4849b0d241de4125895a353413a824f083a259c092811524da0f4c6a0824d27b62d3213acc1317aa353404b868b13fa0ea40ed84ad126a24cc2a5808119ce19b4b1e84050cf219142ab94490e6a142c28892b30e521064101424f847a27f404b83a91a9a3aec3dc87e924821ecc95981db17aa020410182ed0f2e02940179541003e414c3818d390d6e339c38e8052849b27f404b893512662f54115c3a90d163be43dc87e924821ecc39492b30f7e052424681db0546152c04082f504064b241768945297255bc01684ff00ba01c427583ad041d084e2758049272d07b60f683a5074e36d20fcc4311a7d07d6134842901f611c4a3b957702a1036e06d8e4883db28bc1d18a2a83d71ab41c4873483cf0e9c1d18a2883cb0a1c2d44197a6420db20c3cc4f059e31720bcc39b23b104fe293813e82eb084c3aa4165930a2b945738ae10a82298209fc4f31c290436086824e825707942c2407f80fe0292083cea91a0503f6166897a81ab293c8748aec814f1a3c33b8708813f07d48b487cb152d023e3de95930be901a607080e522c2474c1948197238900f6034803c8117))))) (q (q (q (ReplayFast.packedGroup 6 0x108c5c38b8d02f2183a036c063003a072404785490a962e248868b9515d2292c12e8b7f0b8604440938e53051a2e0410a8b8702b6063c4898db7069a01b2093c01d09162e345c3815d26f24ecc1ed92712835023e00e81c9011e2ba458b8341146a1f0c135812708462514586948b12a1023e0478063003a076c0e4868b027e394c65893590e7a1cec36687e90ad2177c30781fb12721e8c0938a7883f700745ca8a4b0916108c5c38b8d02f3133c5c5408f80c6023c8868a4b04ba4f0c5bf408f803a076c0e4813f00020204031801d03921a2c09f817914ca063c7c6825d215248dc7db8455011e07ec60e417980c600740e4868b031e033caaf94bf02f23e3422a81f084830ebc120426b839204fc00e887710ea1274574402186760d2401042598a6e094c34586f70de61ae43548259288a4c6403e834284b34b143dc92410f661da40ed80712a161fe440695190f0107ee1468c0e82a7152c3d987b90f7e4acc92087e90e7e15d43d188a50ace0ddc157411d810207742a5889507ce288c7ed82a70f66007c27592b3272e4b22000d65f0f664acc3dd87bf0a964cd4abe868b111225149648575003e3a0c138827305ea00040a9811d0baa09ac9249540810b00740e881c9027e597c0b48063276211249f2908d11da23ac3658b2e800f1a2c2a588a51fb614442ea80010a4614fc3eb9257249607cc0fd8007010a3d0410141f3840207fc04481f284a7142c2a3957e84870b94912424188ae0b9419841c98392018c1208a75003a090c6418449162609649a9873d0f76094a12cd1370d45090e121824114ea007412c90e91656098697292cb218a4bda12cc60f0d1e578c9a9841d132e10ac39e810b012e1eec97c825921d22c4a12ccef918b231d42a982cf0a11090e1208a75003a090c9a9873d0f76094c9f28c8284a7272c0ed94851c3a31d49b18b1284874f9464182990d4644dc5894241803a1a3c4e581db022e090c30782411f4212dc3df86a50e7e045c34789cb150e170c0888b9101025874854809727ca320c351824b842a309432642418486183c08b801d087e090424a936519062a1c3a08b13099e3162120c2430482183a121c6790039090621f801d04822c4c224883f1905090621f8c75003a4f94641848b27621a8c0f8d2d92535072e2e09237287105e600e82592a3502de215841f0c1e12cc638402193122c4c7508b0a803b315c0108c7b027e272403180b714e641bc4cf81cb02f209a412e85c305f604445c7810903e24f942fb8cd72612085400e41f1804202dc53981cb08aa41ba084c54b03b21a34156932b26921cd427581b9109d02de05b81f10c1e00848278457083a31ec084813f1892145c9bd916f27e6125a0f8c021016e413c0a8c13d0212104c2e3937b0cc619cc25240b783e217d44e48c7b016e018c0ec868d055a1cf43b8815118922e3c226841d00c627240ec8c7b0d1a02dc156873b0fd21cf436687390f1604fca5087a3061e369c92641f1939231ec05b806303b21a34156873d0ee205446248459016e100c09e415198f62724230835703660b4c1d781f0823f15d4017805d003e0f2a010cc7b027e2724013811f049610745c7854b0102018c34681d90aae10143228057004231240e58657063629cc3079155016f43a49f28b76804331ec09f8b8f0a96272403181d9080a20cc39a92b30aea009ca2480810d1a19142ab84ff005e1ca439c878b09d6149c02e811f086a008446e88df05f609043078151023207d405b8c6a82a3237446f820e823f018c4e48b8f010231ec2a58027048629cc02481d304a6033c09f88dd11be1a344199449080a191439a805d256609042ba811f02a203e4130424384a60bec0138c7b027e237446f89c9022e090c307868500c620cc39e87350e761b3495987290fd22e3c2a588a5289215d473194b90a22142c20c42539392009c624804d14e6090c30789c918f6018c419873b0fd23c945c74243815e090a125c02b086a009c09e812314e5090e12180ef27ca11646248b772a2e00aa121c063048331ec4e488330e7a1dc41208461015e0d5c19c82d3101a315c1d78c6284831c6c53989c918f620cc39e8771004e107412081230bea0b4c21a880d0b460fcc6318eef0c96315a120c41d0bea009c1ab833514e6048c27a411f8c1e045c2cb8179023e02de05b9053182d02de4e4804918f604fc03188330e761fa439e86cd0e721c8c39a868d053a074c46f946924de2e3c2a580810f2e30b4a248e6304960664288852700ba02dc24f41f1901a318a0e5c9c91892018c63d868d027e072c60b82bb01022e3a0e5cb8f1392312463d813f00c64c9c30793e5009a074c3d192410e7617fc9ac81ad16ee4b8c613417980c631ec4e481d3022e009c837899f02f2490439d935927ca4f0c5bb417980c6272463d813f0f462e3a09fc13f0c1e0e540e580ad02f2072a0f7c8ef1fc9072e09f860f072a20c48f0413f827e07240e589c503de26fc4a0896d1d3e018a0f7c1c9089e072409f81cb138a173c4a0896d2b4210a401541cb827e07241ca8033139e173c74e843b059a018cad08dc7138e12fc26089890cc606b40f7413f827e07268f08179848e3dc209fc3a7039204fc0e5817900c5072e0b981c983920e8462f8c512c4e173c46b806314da027c214847101f605442c587048393) (ReplayFast.packedGroup 6 0x588c0f18989091e271c4e08453265a1984a0988da8007001c30789cb000200cc4e7867f022e007403195a1053a000c4c4908d1116123c39c8735138e1ff416689c5085216c4b22946305c64732001c00100c600cc4e781e100060a3497189ba8007018c307865d022e568430789cb027e000a00ec60f139600744df8517083a04fc8ed8062803b113c0004007800e00740318605000200cc84689890c1e272c09f80211f4a224c4df851726922682010c001022e272c01989cf1fae1ce423b87fd138e0b344e28899137e235c4e0401d80c60004019908d1312183c4b695a1000200cc4e7801d137e10c47c8802b0876271200ec0010066273c445873d0dde113c013802b024610a4a4f89c5059a271a003c0012c4656844b680630c1e272c09f80b5000707e44df8001124e2702000c00100da2624003807b000201b44c481c9027e00749f289cf13422704001879b26c6133c0318fa72bc618cc7ed40038052000403681c9131226842a593e5139e007403d80030d76492c92b813f2cbe4cd4abe80770f6614dc20e845908aa4acc988896d137e018c12e850d004247b40f9407b803a077403140778392000403689891342152c9f289cf005204fc00e965f266a55f400187b30a6e1aec959925724964edc031896d004220648f6825d040207fc0448f4080db018c00e81d10002072409f806d0c1e19e44b6807710323e944d0854b0e5626fc22b815080ef00040e4813f003a01b4307867912da11244e78029091a05ec4e089c72bc61074978842b07a6042c49d8553137e4e0417584e880db000400e81c9027e11249f289ce806f4c1c1e9855309d20fd2014c001039204fc01b860f00c6007433c896d005226240e889a10a961cac4df84570892273c14e868b00da4bc482989b91f4a01dc2d988190e6a018424685fb27e60c244e3406d8002072409f80370c1e018c00e867912da00a44c481d10a961cac4df84570d4a05447d24037800200a44c493e5139e00740e4813f0892018a014c001039204fc00e800727ca273c014913700c626ec14693b126c61e6a014c1c90002001c9f289cf027e0074014815b27be018c4e0818f246e001401b879b099e4d84a488fa700f60fac8564037a7622064857803904aa070a014c001000e26ec031802180024f944e781c9027e007414693b12bc61e6c4e084cf1f4d001e3078001000e25b40e4813f003a19e40314007839200044d0854b0c1e007403181dd0e561f544df400180420584014860f000e072409f8063003a19e401b81db0002565c5c3854b00da1cac05d82e718a231040bd845719620b247df406d8d16152c04082ed0c8a0a9c36685df0fda251a000c06d00c6072409f801d1032394c0ed800115d101b6014860f006e00843108063039204fc00e806d170d00a69f28020800f001c0e48549006e00740ed808e800f00dc1b883bb00421884031801d03b6072409f800702d24f049f280290c1e02a404287591cd61392003c02127ca072409f80370a9200843108063003a076c30780a9112a0f64af987b30f721efc3dd825f0a164acc3f4873f170e02ec6cb8006815300740e4813f00c6183c01b83710776020c0ed841d01361f3c407825f05a630546ee8fbe813710742ef83cf132900de0108063003a0724345813f0152407c3078161013602a416780370c6e2e2201bc1c9027e018c00e80210152407c3078679059e188401b8125023a28d45858241068d0496246806c806f072409f8063003a0084054901f0c1e19e4167803714e2318422b80b7875e0ce2054c02101524f9430740a9806e008403181c9027e007433c80a9170a29a446588c9188e08ac8748b06815310ac28b83250bc100de0108063039204fc00e84950c1e00dc05480b7276a4d841a4954f07a60edc44a8cb10f6e386c56987fd0c8e162c46640b7803a076c0e48c431cda2e22054c037004212543078621003a076c0e4813f06e215241de872b06d62e1419d893d293500de01084950c1e018c00e81c90d1604fc01b809b84920cec75087710eb21e9439e85df10650216041868b0c8a0a9c2ef8276806f0084b0582fb039204fc031801d092a183c33c8621053a076c3458b8914da2354469854b01024d8c585806d010a32c49ac96250d5a3a04425873d0e6a13ac27f85df02de066439494490ff600dc1074085971202040e4813f00c6007433c8a6d004205ec9f982a72716108462f406d83b61a2c962888904a6394c40c87b30f721eec0a9828b04be4acc3f480068043018c00e81db039200849cc8b9511da23ac2a58c5d00da183c39581250456026c63c960b02ee31a2036c06d03920074031802127322e5462e816903b61a2c042848d18f212cc638809b049e0e5c05b8c6919624d84375409b8392007403180212732123463c8b9518ba24f409f960b18d2112ca4d406d83920074031802127322e5462e808111d623b4345813f14f219e4854849d0c1e026c1158187083a02a42e08c791e62154ca2f82eb0385008601090e900d90086031801d03b60724345813f15d22c5c49c961d1066187c37580010c662544a5c935f0fda1dc4010408f8e563102036c06d024e023c57441278392018c419873b0fd21cf4366813f003a1a2ca24893905da1e8ca5c88a5042629e2047c063039204fc00e88190d4a2e54525848b0cf2)) (q (ReplayFast.packedGroup 6 0x16c4b2282e32415017e000803318b901560008033003a187a012c00100663174018813f0042045c00380012c620094628403180aa00c462c4055800200cc641801d16260a64341961d000500c60038001076a007458980331906008439c878b006231d4976860f28f24d9c1668661035631b49ec848480630d4c39e4021800e0004010860f0d2a00c4a3c82e68063001c97a8000804300c400e800700060004010805500be28d45378e23033e0b9c4978a6c80bf04fc344801d000e0a7400180010066078c9b38c530c3e02ec0cf82cd26b6314462a87350a92180424785870d5a17440304055800e000401980548063001c00080330062015653c81e326ce3172018c0210002001c00e8003006228d471182e7076a0b3c6ca836514da0cec1a486f514e100c60008007003a078c9b380bb0002001c0f19367004204fc2d88689053a000c14c8e230e7a1cd439d88cf11a21dc43f48e9d076631440418549082233fc3ca80610a7214dc03785fd0c024f8a010c007000229d40f1936718b1007600380010a5e000400380030066008400e8c8318d21a34b0e892f18b9007600e80550c1e1a0c0108169000e0bec00181d9053a020c02f813f082233fcb0e873d0e6a1cec36687710fd21e049b6880d0f2a007c01888ff1cbe13f435d874f05c216c4171847080bf0004003892718b10156000800708b65232012c5cf000e00043148024803b00746284021803a0004019802108110096001800705f620ccab988cf11a200a41734021a896000200ec007124e0002003c01d0c1e00046fc8021000e1a34001813f00aa017c02680252c32587439e86cd0b11009602f811700aa01b4010801d0c1e000c003800105322c2c16081390f86131c012405f800200743078695265a01540108007000600040198a6d0be2586202ac05500bd01b602f801d0c1e0004019806d129e31a2036c003000e0074307802100be000401991f714f201b4026868d027e076404196190272334415d8c7105a64fa42bd406d80021a54001803306e61114634813918e1017e00e860f000e00040198003020e2e1a010cc410042310c02ac001003a253c3074021800200cc003868d000604fc2a480210ad21fbc39f80548043008453488c9119600040198c4f003a001c3468003027e00a402ad61d196a3b4a014c0830a921a340ec829d0e7a1cd439d86cd0ee21fa43c0837b2c8e010c27e85390a6e4fd428d85fd0f9a01843a785b505c10086000801d23ee183a00ec003000e04fc0ec80010066007401080291192310c2a4808300aa045cb118b071da6388c356841116d21cf4038806f0d9a1ccc3b8878126da0deca7886af24ba0844247924480ab000c00e80291886020c00385491192232c01085cf0d1a04fc0ec829d07ae29a4419883b080a26542ab83cd0e721cf439a80490086144428585370f161dc49b6805f03ea53243a885e50bde1bea014c01d0b9e000c003813f00024c9c0148a6d058210345318a6f0876453a014c0012c46001c09f80210006145c00e81d91c3200942068b0b05324d245c440258006317c41a8b0c804300740018007027e000401980bd18d24c9c2068a791c3231c200ec5cf0006001c09f81d9000200cc00e80bd264e145c53c96230042134c2a5840501ee1a42010c0010066007400380bd0a2e001c001813f000200cc0ec934917290076003868d000604fc00e961d0e761fa401093270a2e3c945258003000e076409f802503150086000802126fe3102010c001004231044f883b1036a311a010ca691192232c003868d00060074b0e873b0fd21cd439492b30e7a1b3409f80211842180c5c2854b0f2e52e43d18e81032615d40d485110a6e010c08f81f6804329a40038003003a04fc1368b850d1a587439d87e90e6a4acc39e86cd29721e8c74084ef2591007600080330532007465a8b06803b0a640018007027e07640008033264e145c00e962309a6152c202825f01ee2c0200ec299000200cc51a944b14c9001e00180010066320c04b801d0c1e008453a804d000e00a463684d71f220154589402994ea10c4001804d00522c4c000843b0172316202ac0010066320ca2586a2800f025c00e860f004229d4001804d15b64004003402994ea2b6c000803319060a647eb83d50e7a10ec16680f90e6631d460c9371078249b2010c01d012e000407b8020804b4dfc0004021800200cc641962316260a6408b860f0d06000c0ec8c1912121cf439b86ef0e661fd4010802918da0b3463a860126d6123c0a493712862489ca4f818101624a0c012835e8053000c0ec80010066320c14c89090e7a1b3439c878b084a16e47b783070f462e42010c0010066320cb118b130006076414c89090e7a1dc45c880291d7a0c7c186802080531dc4000830f064200869cd8c6526fe316200ec00123ee00040198c83003a2c4c14c8003012e29d4026868303b22e44040961d0e7a1b340aa80a4803b37e40004007800600040198c831e5a3192001c9c1000e00046fc8002800f00040018063000e0754019908d1396273c33f82ad0e7a1dc439c878b0042114400e8c671371008600080030d2a51e44e0401d8006000422889bf000e1a544e5813f048a3ac44e181ad003a271402a82d32736268200ec4272729001e001800123ee25b2001c0010066273c003800312da) (q (ReplayFast.packedGroup 6 0xdbc0f084c50cf603bc228841d019e016c1738c5b03aa04dc320873901f61b8421d8d1b1abe04bc500401387de004a002c0052306015c8c2401387e2049c0208013125200043238059024a04d202ccb73004e008c07686ea8083049c00080b1021e033c07883f102c247c4644804103c20c0c6db833b00b204fc0928b7300ea10f405e4125809e032c11380e1023343fc19e913880eb0004a03816116e6009c08c80bd00462234369812506d201d209fc13522ce45c48cc846b211d04d602780cb01c246ac19e911a824f02c40619569043a01e603c93c6821f0fbc0874125872a0ccc1b7911e823f26dc14b89a4823b0f444f340418082503a08cc16902c232ec83681c7224102c622b83ef01620004087c2b107e23d0a058c0b1026a043c07783f108a61164aaf86470f4202f48598b7318263b4c11e80e1222a0f1c8d2410f8b8e508a058d3010162009c0708c1327ca003a058c45901de4c0408b8001182602c49818b2301ca3b448b29155021b13ac2f640b1822e00041f8800f23e241b476885ec80eb01d40584107865600f203ac41d00ea041c5158d9f15c2074c9c18ea0820f1d640038a77143d02c65728db5087a29dc6d140759596363421e8a771afd00961ca800d05f601541898025011a01a6132800080ab003402a84532a250156b1180330dd61f1c984932c801b003474d8075072a01a400680b121d204f420e81c50c8e00041c68b7700a21a945578054816300340584075801a01d4058c3ed027901d6034800d027a0bec22983e121d2191c0588107021a143c85880750f0d043619f800521da484c9039215003e07f2083d06720160cfa058c0b1067e0c8480140b18c8e05040584069801a0384072806906420c741f68647031e08c4058c50f16fa145c5bd4069801a0bec072813d08a60fb41f083bd077e43a432392f700d24de4295400d85f602c4035803307e603bc22983e91d3a4cb41d88363021a114c33192d30066003437593090f8d003617d80e101ca0c8c18791b3239e473484a91c3235a14942788571001a13dc17840b185f60fcc07782c307de0fa408381d7077e0ef41b183710c8e03bc17d810f0162038407283230a5646cc8e791cd212a470c1b08721225e57d2058c37105f60e343758b7726c210ac29580b0821f191c077810da63a0f741c641078c8e000417d802503da326c03a859323a501d603a8dbe8203038419180e481fb13e43d440f5805255ca058d21f243a42ac90c920509e218b492740ad8382033c04740ab99be10b43e240a99676025457640a59a2a2f1404ac08107cd00de1678457006d023e300937125aa0f042c583fa811b0c2c1d540898a921d92043c095032a0464055849a810b06740a5814f054e04041f3407ba69e58d203bc4db153d01b60e28b39167a3b0459a4067933a224444780ff16f1018e07a865a80bf224cab486c10219015671a8b3a809303948b2831b00164552021c4390ef500f61df8667077900c60268aa12c322b22012c1e71b660e9451640219812302c5d78239173900761c3803c80230ea4a0e400785ce00844b9829d000e088c00e801112fa25a44c08001052a00944bf803310621a542288985072a0ec44bc8549279214ec0f58e22804b001c4b48973000200444be84ad004a261401883950ec21d52018c2950e82507411990c0804b12b4003896912e6000414a8021003a407c3aa93b0804326044b9868d003a001c4b4801112fa260c00095a1052a510423b8985006625fc91d839502ea0dba00ec01112fa001c4b4848d091e25fc01989848023008400e80112abe25c200ec4dd004a1d52008c01d130a001c4b489731c4600844c0896b0a9600444c182e7072a26044f880ad12f20e644ba40218002001c4b4801d130a0a6c010897f130225ac2a58465105a20bc4b982231c463a2c9a4873d0e6a14e429b877125661ca417389f112f202349f3949b0676019c9af93e312e208347144021803a26140038969089225ca00ec2e7000e25a40198a0712fe18444c0896b0a961ec44c189730e5625d400e82cf2b421a9420e8087120e154c79885c909d10076019960b09b9004639a89810cfe06a42d880fc800f004400e802127ca26140008973052e001c4bf896b26a61cf417387712c1609244bc84dd26990096b0582e68043007401093e5130900864be800712fe122c010800712fe0004257897280430b9c1238010803b00044c18161130a164c003897f002225ccad083590a2a25ec4be843d02ba0d441734011800e25cc685801d0022261200ec975000e25fc4c0929127ca2abc4c14011800e1d544ba897f00020a5c7e395e32762260c20f82e7091625ec267897c800f00cc4c281e1000226044b982971bf2260cad085930ece1ce439d82e70ffa1fa49b389750566179c4bc841d0171000e13283d88003018c003800100061004008400380621a340018021003a001c0008033106658747c6825d08b6319c2bd4011803a02ec39e805f00aa00840128f8d0c1e1cec3f487710e721e2c39a8003006204fc08b801d000e076414e8001119e2344227806d18a2190c041841119fe20343ca8049008614e429b806f05a613f400881f5066e0cd4629925f021e03c4251406d8002001c0128021022e00c402f844f1f1a183c39c87fd0e6a1a3409f829d0766067c629925908e2) (ReplayFast.packedGroup 6 0x1ecc39481db02d2180c8748a4f010a081ca438b97040a170c08881a70f7a020c0d681bd17720d340ab4135875243ba048c003021612b420e93b7027e04d404885c1083a0a3472982e7091610b45ed8bc728be0c2417586610c32005209ac3a9083a4edc09f81db0006133c000829124d60504729848b14b210b45e6813526ad04fe09f84ad0006295c5dd842d051a2f2c7c080b102e62f9209fc0030846107c5278a51051a0b9c058817314a9042e085813e82a726dc5fc84232c6905460a7842317e9000e5d2815117622ebc001810b175a054c5759623149a268c5d09387124e2e8a0a9c15302ba29320a9c9a3175e000c5d98ba1174a0a640a981511762042c5d68163175627c446b8ba72c322e8a0b1ce230e6e1fd439e87330dde0a64a4f882526e2033c2c583c108a60fe20aec9a3175e000c5d98ba1174a388c0a88bb102162eb49c38ba3076a51e49b382cf1b2a0d9433281af174e0cec8fa86f51755054e0018bb3091e2eac0a88bb102162eb41668ba9174a27c45d389a3175e2e847118d95081a0ed45d14003975e05445d88685134600cc5d681db075203a45d0800104ca000c4198aaf083a108439e8ba317521eec9db8aeb1df22eac01b8ba482a3054c9f28bb302a200020a9c0331766054c6fc8aea82a72e845d789a305322e940a98ba32c32253c5d34153a5da2e920a8cbaf13462eb41d48ba127320a5c65893b115d62e942458bab099e2ea4211841f149a1b645d1414f874a0ea4061809703de2f7a0a0cb9717422ef42b788c0827f0184606413181d204c48748afc82632f0c0988295000104c60988bd31786038c60483a92bc64ec4b0c841f091a2f845f68bf717fe04de1a493a882632f0c0718c09075203a422b8001276e2bf414a93b1091a05045f040e9a21a0004098813f01c604dc3438a4f085e3c3442887b70f662e5c370876900322bb426c80e914ee3a5c0798bbb176a17345e095bb087a2ee46828ddc826f2f0c098c13700322bf452f8c090d1e04fc0718001221a036414a813117c207045e9814181622ffcb058bec826f0064071813f0cf229740198a33000244343af8295000629441738137012602c4331866b0ce6295429a8436827f038c1ca83a50752030c6048a5d17be025c217960b17822ff44738afb091a415c000413780661d6c91d841d0126241c09b848d15fa10bc519413797fe10bc52c413597b60ebc093c0b117cd042e0718061178a302c08580030001042e0308bc501c6302c1d4867914c210742158421017a2fe4085800127b6099457f9201103212345f18c01016212245f7412580020364133810f8056004c21a40e3936a01844db800113661a144d2826501c6261c14a94410e7a26a43dd811b134e0494210810f135904964d9811b134e0b3c3ad8543072a037ca2389ae823710ac396410f848e26cc3428f0d1df2001c01b89ae81c701840b089b680c301844da89b3134a038c003842f00020a5c77589610ac23b72071c061135226d400089a51366164c1ac82650a2a26b44d79363130e1d04a6880df0912269a034c1dd134901860308c0900222f0c0348001052e1684658406980c22f842568069012610740308a5f178630241d480110fd62ffc2458f8d103101a60308a5f178630247c683d880c301a40308a5d178209a438e842f0cf2068c16b8bf50186025c2458bdf09122ff2030c06903b612b41d48061113e2274527842f1e1a1edc3d987fd0ed200048868de112622abc08d858d1eae1e145cb8bbb0a22142c32c85ad267614dc3798757298e20342208bb880c301a4000910d00c101a600881db00d20ea42d096350f7e1cfc071810f0c623b6a087c0e30b422e5c6f0800081c703bc0ef961480c3164c1d481db0d020a7476d83d91032038c07e87350c4e174c0304069978203bc0ef85a100d258545ce406983b616cc47c80008023004457e8afb07522bb40878aef00d21c42087c0bb0c422bb457d83a90cf228cc269949501620ebc57940618ab20182008c01117be2f04224839501cf0e94061804780ea025a008d39900b64e645e183a9113e124412992c50f661ca43da87f5008e2e8444e81db00020a6c7b585930c7a039c00885390bfa09643e893611771011e24886810c060a4c51f9253008e38a431c85911e3900465e080111779030e1d480c281db26cc1d189a701be108c0f789ac81bf0e741d489aa81870e7c5f540b1a6a61cf43b893330491023e22493991c460e541ce873d06a626ac61e89ae80f3123c04740759c461cf41a98c3d17f901ae06180791dad016600981911fd20fd406f8041815e003201fd56b07163b64687401380260fbc01f8107007e0fbc00080cf07e2191c20e836f00b236fc22b843d00810166323841d0462282c6b98d6f0d1601646ba845908aa0b9c0bf80bc80b335cc505800300b50106173809121ea098c3bb86410e7a03ec3dd8d5b062e225201fc44f07de004c02084b9097610ec01f9079032e138c303403f88760f94020806b01de12ec25c803300261144000841d019e1ad415e919f00ea00fc25382e700b6332c87a8c5b03aa04dc1ad805880eb36dc0b182f680d712ec00984530876503c17983830b090106019845107de000420e80cf00820dbc035805b05ce187c87a8c5b044604dc1ad843b00b31ce468d8d5f14021b84097404187de)))) (q (q (ReplayFast.packedGroup 6 0x4900808f01a202ec5779619129e2bca068c08f0d2a004403a81d927ca000490093590e7a1b3439c86e108a20554068961901ba4cb4173824514a903760268b1f03420612068c011004201d4047815508a21a540ec93e5000248049ac80690b9e2f1c45088a3265a0914528962d179200a4356408f811e000c01093e50002480403a8011179e58645f48af917ba07649ac87370fea1cf439986ef00d24d845fd865f091e20949b88a5b293e162c1e0845912c5023e57c8021179e004403a81d927ca000490093590e6a1ca4034868d0c0614b40a39355173608142e181a724ea4c340d08bf314b6109c9d74075800226c401089a700d24f9408f91f7000e01d4a2c873d0dde004434680d90cbe26bc1668573135901e64d682cd135d01d66fc898680d34f940348021002226dc60380bd17c658644a78bee80d300849f28c07017a47dc5308be309a61a544db844506e62fe409c8bee804301d404780211bf22f72010c01100d207649f284d326b201d404793e500422f7203ac08f08aa0004008806903b24f9417d85cf0d1a4bb460388af115a0a5c07293590e7a1cdc39d80790dde1b3439987710fea1fa457c807517f6582c5f483a12c8e49ec4068029071e33fa061c01115e64e645f7408f811e4f9400a84551b764b642d18eb8811f4f9400a85c30222092a034d3e5018626c44db808f0db2001c000811f00d1023e9f289b7018626c44c38011011e26a2061c45b0d2a49e44d440b985a620345f440798e761fa497688ad115e26c417d85cf00221b640b9935714b62fa41ca8029011101d6247949f019e01e2010c45518ce2e6434a88a9114e26a45f182fb0b9e004499682e7106258c412e839501ea2f5a008c01118164f940088c0b0066300c074802121d22bea010cc090022302c0198c0301d200044d982951f9e025c22b80e70022302c0198c0300021a3c13294410e7a1eec14a8ef90eb62ff421093f3120e2fd2008c01115f601d40f080dd14ba18846fc8c090002516439c87fd12622fd421d8bdf2472512c05c9233004248dc93a84df163501d66018075052e000203ac621002a004457d815b27be018406e8a5d0d0626cc03a8b9d0b8600040888157012e11549778753261236da03ac0610b9e004457d80dd14ba1a0c4d981d901f209744038e7d0e721cf404b86e10e461eec22a80e50a3a1f34925807517ea053ca4281cb17f901d612e80f908461c9c203946a8023037452e89b302d201d45ce825d0186300c008874102a24a22061c0dd14ba01d45ce825d1fae1ce437080f905321a0c4d9800101b214a40c28bdf083a013404b83b5278901d614c80dd14ba26cc711873d0f760344601849105de4ec404b8bdf072a01d406140d19c461cf436680dd14ba26cc0ec80d11812170c3858097009a2f7c4d98831072a0ec493d8bea81a3037452e89b301a24c9c073cbdf072a039a068c0dd14ba09a445a88b3012e03442278bf5059a04542e68417120a2ff206ec62101ba2e74076810b01ee300a076c0dd1b4e2e7206ec0ed01ba1b642308afb03662f7c1ca83b50892300a06ecc0904be18840858c032c462bec7eb87370fea1ce4391823d0002164c010882517fa18740b382cd01ba2fd2076c6211366076404b80ed02163024601825f0b66588c57d8fd70e6e1fd4000859311f220942128bfd059a2fd2076c09723ee18840768afb1366300c1d2844881db44dcb1180151805039e09f89b301da2bec073803318161a0c4188c091d3a2974026843106ce0002073c9b301da2bec601868f01ce302c000829526a61cf43dd9357012e4f94a3e842b1811039e60189b301da2bec073844881db239c60580ed18060dbc161818f0282087a076d25b1b8e3024b118a5d124e10ec04b8e9f17e9024674e809117ce2954166938717ca2f24265844f065d024674e89f114b24e1c5e6844f033e140c5f882d30995011e04883b1008e2bca048c085074e02444188afd270e3a7451940df8a2e164c13280fc81230dbc16181d7031d02165e48aef0762496c6e38bd3083a10ecad98000808f0ec45e481e12c4629549c3939117d900560018015178a011c1448000808f0054001888d178a011c57f8c0b02164d4c39e87bb010a02f436c8a6102a62f8c60589b7021602c40f78bee810b00545e293530e7a1eec4db8c0b19621074001888d008e2bfc9c693b714c1011e60589b702160a2c2708cb11ca62f8c39e848d0f7630040238bd5271a107c53084b317f1011e60589b70162582c5f740158216000c0428015136622cc45a8bc115f6153c1ca80c3074a011c5ef40158006037c00a8aed1eba000200ad399026a024420e848b01762bdc00a8a3309664b6457a9413083e236c57781ab0f2623946d64015883a108c2168af515de1704a2f83090aa60bac330801481bf2694ada8987092226a422480df000e03b485d40df872a0e8c4d380af0c910216001810b010a2694146806921d2001a034c9a900d226cc000826328b21cf43dd938d134e05cc06f875b290a108c4d784cf13590216085888d010a2f7c0018bc1051a00040a080ef012e1b641248a5d0676098c23c875b17fa108c2678bf481df2f040ab8a5d01de116478f41579ffa4a7ca2c4141872a0e9409fd357012d02461468e52810b042c0018091026a016cad38001000604d444f889d2c6a) (ReplayFast.packedGroup 6 0x30345e9944b074e01f4001403780ea00a403181e1006e00cc0238021005a3e3400880b50e7a1b3439c871f03aa000414e938717aa02142c983a100d101d60148033004200b47c68011016a1ce43fe8001136e26d44d384310a65018e03189a9005a00840088be1270e2f1a031c02117c226a401481e1006e00840168f8d002202d439e86cd0e721c7c0ea8001053a018c2c9852f190a0e545eb806999fe49ec0c4823a80c700a40198be2806f00a4019800109a60a24a2580028053011c010802d1f1a004405a873d0d9a045c01481d5000200dc4d88af9270e2f3c034807f00c60a2414b800327e201d2031c021005a045c0148011006e26c49c38bcf0e7a1dc439c8079011e018a03fc9b10f0201fa047c021005226c4008841d0126581c05c8ddc80c700840318021005a045c0148011006e26c49c38bcf115a22bc3fe8f8d03aa000449888f912c2158c2d685af0a2214dc37987572992265403fc17317d101e6010802d022e00a400880370e3e3e340ea80010d1a2e6c0138019045a301c0918593047501a6010802d022e00a45ee406382c201d2023c021005a045c014804717ba011c010802d022e00a40008169006e01fc5e789b11f1a004405a873d0ee20b3c124863706763a845f4404780020a54010802d1f1a004405a873d0dde00cc02389b5116e22e4606865f17c22ffc4f88bed0742586407a4047806600b400080d9052a00847c68011016a1cf43b886cd0e721b840ea8469008e26dc45e8bf9025e2f540cf8bef074233fc1bc880d24f655cc037807100c5011e016800108d203646b68079008e2f641668bda808f00840168f8d002202d439c86e1025e011c5e683b51b2a0242023c01113e20b345e5892f17c900b60008021002201a40168223146644340038a5f00523b6c52d873700661fd453082e70b26011c4128a5114b20ed44f88d9514a900b6034802d0066134c047809d039e026a04ec033000200444c38aff008e2bbc46b80ba81370044034802d0066134c000808f04ca078c04d89b717c64d9c74e80bd07620b045f7409b80221a34034802d0066134c000808f04ca0aa439b87f50e721c8c2c98825013626a45ed8047178e224c5cc823900060b345ec83912829026e008868d04ca0aa439d87e926fe026c4d582b311ae269a04dc0110d1a0994154859326fe1cf436687390e3e1cd414e804711ae22844518bc9074233fc93d809d0141023e0198021002226d457e8c0d17c202245f689f117fe123c0b140898d1a587439d87e90e7a1dc436681d90742104467f880d24f60e3c044402d804200b401bcc050262042a016c06900020084008826500fe00b4071810b07b21074210803717b22f1c04783bb17ae026c3f8408fa7f60b9420d8242806f0994008802101c620cc39e87bb07b20ea4210841d021601fc3468037011e0b3c05b408f95de53d477c8137179900de008802101c620cc01b83bd1b2a2f2201bc0110042038c419873d0ee21eec08582cf011e00dc0588af3101a0b4c86440b18022008407183a90d1a0a5477c8126811f004401080e315ea2f9414a80b0805b0004034807f04ca0714008868d053a26c445788ad179e2be441982950e721cd439b871f0fea2f740168c070b2620945fd808f013a582c5f48fb319fe02860378071010e08ea047c9b100220e84047409d833a164c13288330e721c7c14a868d0c8a05ac11d402d8c4201a457c800100fe2f3c4d88265002200b40cd814906f22fec047d60b17d100b6000806915f20a5403f8bcf01c218841328011136222b445781c5005a15e45f4402d90661ce438f8735052a0a7467f837900de01c4043802d046e02cc239407f84ca0714008868d0a2e01fc14a94410e7a1eec08d89b1115e22b41d3883d090603f42a285470b2a163c023928680ff261c4148af880d343a403440758216301a034c001004200440038a5f0052296c0198a61008e29442d580210052249c52d404783b20e9c06f402981d2042a010c0110052077402383a300ea4f9400a913700fe0084b2f87bf0e7e000414b94591ca6001a010c02900fe122c010807527ca00542568001011e26bc4d480692921023e03f82970052122c03a93e5002a44dc02380110d1a055cb0c82e714b24d8452a407f80ea00a49f28015226e011c4db8a610e1e098c0004075805201d406b807f011e122c2468afe811f00a403a80d700fe023c0238011013a2bfc57b877d26c219bc0618f0315e90276014807501ae01fc047804700224e646008be326c219bc0618f0317f1023e4db8491130d01fe014807501ae004402383a300fe26dc224898680ff00a4008807501ae134c729407580524f9400a40478052008400889a7008e2bbc9cc81450b4e4afc70d8e53091a0272023c021005212b49f280bd002a011c2458bcd29222f1c034c18f07d20932023c02100524f9400a913714a200444d383a909da0002014c021002201d4047802907420e9c5e48bcf178e1a541b94029811e05a4008807500d200842e7807f179e2f1c45088a30d2a588ca25837314a2000c023962d105600a4334873a80ff01d403480d101ba296c0268001052e038203ec04d02d20764301828d10561ce439e87350dc21b343948b1f014201fc0ce81a100fa09ec00082630416036c09440dda1d2023a068cdf9011f004403a802127ca)) (q (ReplayFast.packedGroup 6 0xf7a010c035008e0b9a008c02b006a002c0f083b3076a48cc47a8c8902260b4c02d8d550ede265479c400b806a00040058a892b4618ac298833b0022316c9e2841d089e2b7c6f88759006e027a008c001006a002c5448531067618acad18011083a008456f8c5b0eb20ebc04f4021876a316a008c395000200d40058a890a62000c31583412b46008456f8c5b075e1334008809e80432a2401983b300be1e9c0288ca30ea600ea005c001006a002c010841d021e4d5c15c4021804e00ac19c8053000b00840024053878a00cc03086ea8017000417d8395001610741968013021e014c1da843d00b208d471a808300de01b202cc0272242404c034908512de07a406c80d300ba01ca029c013081d002e01a80530a62002c1d784cd06c60944ab4805880a7000401a800b075e0ed402980f1262e04aa029c3b5072a009c17d8435008e018c1148053059e0ffc064913521fa44cc762913080a71bac029922b2abe2a42005c001006a002c1dd808701e2503cab4812b018a24a41c18ad102d9021e15c843480c7009c0728069210a015c8b2400b806a00cc1d982e7008e03c4a079569017e4c5c49486170dd612f407291650016418c29085a880b31d8c1fb403588ae01649db8035027a4b2c0018001010e018c04592e5011e2cb46608b6e811f000412d8265190e2dba045c001071a096c2bd406388fa3e940008339072a04f406782fb019603840318033209e1a2c04485df010a2dbc051872e811342548d180092399018e070813d019611f408b80631946142c2ef85a9212a44a48d191cd0ada2daa043d30106ba4dea031c00106720e5417d8fa508fa1a440428b6f122a245c0e6801500c62b6201ac059027a000c1f9813d276e30ac167861f194600d4b2d808b047d00d69db813d18560b3c30f80eb07d23cac17d8395064e04149db81171946021c0819115239246bc01a91c4810f038400092cb1e564edc0f18dab27463e9423e866126121214063812d250a021612b810880b3115c02c40838d4a01b2034c02701ca45948aa901302190166874805906720cd4041806905a60e54965813d0056000487480eb148202142c583eb010e4b949f98b292a923ebc044806d256a10846604089852a0a244c58995164d021e0b8857e810b191c375869727be09fc1c085cb019901a619c92cb00664c3c91783b30dd623c4aaf95ef0509016609e90e900b20f14615806880b304f4193808707e64b2c09e90e90c8e0214375838d27be09fc1ee85cb00b1021e072800b22c9021609e83e91e5643a40f192ad1b564e8c0609309043206c2041d08501ca4594004915480ff2a5c12b8a8080fb0be43854047808e10d203cc9e11216243467081bb0939010601980411da501d69e58eef05d20562038c2970512277a037c99916ea56c45b34069859e187a031d22f00b5007619a8eef003a0db41dd40618982211425f405395c20a6c521403b800e291c5718ae715420224564400f8002003c9818b22806f3ea41a68216805f0b3c01d4029950e00e404a899e80430e5419c83371c5e0b94502401589220084149801480430ea434580810546124470e8015128a4c643d9814700e201bc0438862802b152c0408957128a22249628537003e1ecc9598203040200bc8f68efd00a5004616982788007004402d8011000600cc5e289a50042293c0148bbb059a10ec5de80150d2a37e4976824515da2ee42638149091e00040418b9705360b2a00ac0111786000c010802917760b345de89a5149e074c00a8bc100662f1433f8001221a1bc42c98aed124e2ed40268517026500860018015002200cc5e289a5022e47dc06a8bc3039a000401086f1177900a60088bc1134a01845da83a700060054527842701f600dc36f86e50052200c5dc83b110622f0c886889880c31004001403783a601349a5402981060b5200ac01100522f0c4d280cf002a293c0e98bc1000600cc5e2867f006e113c21d8bb51776145c026910d103d00de008803700b5011e0158123004d00de00880291786033c00a8a4f0006443426c802b124e10c45da4029819e005400880031bf2136200ac011000600548fb8bc2802b0044001811701aa00cc5e28021177a123c5e08015176a145c2299219084a04ec5dd402180064cb4330817d008d0056008800303c64d9c02d40038042000c310801500c200a401b8063031e004c0f8406380c200440008a4f15da41ac3c140378042000c3108015000200a46e18011134a2f0452783a9006e2ef4a4287b5255e197c5769101031d011e008805a806f188475580148053008400180611b4e008400180610022188400a845925b200a48748aed03223c1c5dd800300020a6c0108011178226941d48e1d0f6a1fd43d9879d09221a048e48eab176e107c5de80ad176900a6a9b82830356236a001c0110052000c5e293e500020584576828f0c8e00dc5cb86311d7e361a01bc011178a00849f280e9005b4fcc9bd402980222f1401093e501d20044323858b27e600a49bd8b9680530044010800127ca04c40748bc1134a0ea40ed823d04b63b045dd86130bd63ae2010cbbf002300840168f8d0002004405a87390e7a1ff43b88047005200cc01b898715fa2bfc9c3893115de2bd40cf8af31d4202ec19d8936806f00a40318927005200cc0168021002201d401b88b71172) (q (ReplayFast.packedGroup 6 0x469f28033000e43a4001800104ca0a545968b7525ca4b6c033400b8066010c00582fc8013001c87480030002001400486eb2abe004400781e300aa3864020845f0d2a019417f400f800a07145bb8c9b001d0046132825729b6369c2bd400f911a42342e2800f0536345448d891d0955003e59d887f10fa12aa004c00900aa02bc22f95128013002400682fd2bf2002e0839512801302bc22c9512800f000c0008005000e0024005803300324f9423190530022003c0648646802300140008003000e00240058621004e4214072916500ae008a005c0050002000c003800900163edc282944b1a160042005c0bd004e025c84280e522ca4484881800b00ae144429b81e909fe173c2c991550132254c8b34011800a025c05e867f000600047db82972abe0234670890d13c2242c66f84aa8017009c84280e522ca440c02b801f04424552004c09714fa0f5c82993e5017a0ad433f800912ea2a4c55582970bf1002604b8263011a01e2003c001001200cc003802700260044026800b289627d2008c033211a512c03889ed0522276a003c0090066001c001800114c6102cad187a720a60204008801700360004003840b2b46298c829800301020044315853101ca145c5508031143a0d341a58f3e80370004003840b2b46298c82980030102004400480330f4e038400bc051009e01ac00540119f1a099c0268d0301c208bc0104009800e00040028d0b0012009c00980110032005c00d84d115422abc54f401b8eaa0a54336826f0286291a00bcd0b009a005c75389eb024a263200bc2950cda09bc4ce833f1a7e266a008c009004e001c00b801b1a020592004cd0b000e000c000800514c618ac004840b2b462b7c829854b009a1cac4638aa110da21bc07f95e305122a3a003c00300024f9400382bf056a00440138013005201346fc908c8053002c4fa81e122024c52008d3e5002200a4131930480532a8c12b8a8a8043109c23a4011950e152c01c8081054619fc00880e101ca0404026830f004229ec54c8a130b7616e4104878b034a180402d89f11535008601c80e1009a2a1cb0c807f129e0b9a008c29b1bf2166a003d3e50006342c0088027002e07b400d800715462b845728081003b152c0538404803707b40268a2b003627b200bc0050026009c685800300020a5c148808d002e27d42688a9f10aa215c03b8029000d005e026908d023a10b4010802a802701240134011a7ca00040088013002e0074551825727862a2a00ec04d04c627b200bc0131a164f940018001000a005c0038755003a0a5c14889f509a22a7c42a885700ee00a6aaf80ab01fd00760098017000e01140258003010200143aa8001002205a468593e501ca040400e84d1153e215c4468b3721ca152c289807b1fb61ecc741869d25661ca40d4814b03ee080a00ec0050eaa4f0c542401780260004008804d278600e2009c001000600449f280e10026005c00389f515462b8494d86ed083a4b6200bc2631a2227b421680a480270004070822f0006004468593e5000a0a5c148808d0026223400b800713ea2a7c03b80812abe02ac1f340179b3210b407985ff0051004e9e1899e80234f9400881ed002e0384080801308f5005e8468b77001608bc446817e80234f940088017211a01340054017a7ca004468580e502020c840098007002e2a7451c8a9f09223d7403b4017800e342c34195e3150a587456e857d0a620b9c553834d1589004e0268121007241ac194401181c20a5c8468b7700160a6c21680a8801318ac56f95a31512020482988c707cd001600880050002004c2fa92d90012005c00e929b2b26506c9f28035005e27d41318e38805f00149f280090002004400985f50006005c00e8df925b24a6cac9941b006a267c4468a8700720ce41ca833505a6173c17d80e101ca021401785e902e631bc104833b1fbe32549c240358022001400080130bea0fac0048017003a48dc7978df925b24a6cac98169066a0b4c06793e505f6043c01b88530da627d465d81730846334c65c8ccd132a277200ec01306720cd4a07807d003a04aa008c18f000a115400285f51ece4b6400b800105f6168c0088eb90502057c2e18111245900462fa85a327ca1bac2b2875301ca124c0348225002244ec0c19138805f561408c4017805e0012008c21b002e5642005d22b052e0a545244009800a118408b85cf05f64b6436c80af25960a140a6806901c20394044800909fe002c8fe92e70a31002e8d483772121002688c910b001241f2002c2fb006a002c00c800500060044531862b000208f42a595a320a61e9c0408c851a1600fc56f83a900760f9c25b8fdb14461ecc27592b3040606e490490d100260142008c00b00420e540058005000600d400c82fb14c618ac000823d0a96568c29887a720a6020419d80111a1600fc56f803b07ce12dc7ed875914461ecc275809f25660dfc10181b90726176c8ff403b807e342c0df858107bd00460f083b3076a4ae40c64005806a002c0088021004e00ac19c8c850009004600580110043004c0c74011800200d4005801902d20bec015801100420ebc91080370076056ca0381e50ec60fd201dccbb13ea10bc35f403781ca4484842916522aa13aca764021802200d400580190776008401b8075066900de015832707e60fa45b99237082a) (ReplayFast.packedGroup 3 0x28001000e045c87480090006018c28282611645000e0048007000a002c00193e5005a304a005d1f701ee304a001c00721d2001400080090a0a038405e80030016351460985310b963b341a7834b0f4227dc9d88e12801707140028097022e173c6d38651036e0214670890d121600545984009800e43a400280090026003c00593e5001a0ac401e8312801f078c02a8e190082117c34a80650561002e00280090026001c87486eb2abe000c000908d0102071464d8b77001e00748ee4009800e43a40018001001200cc9f281c5004a00340058011005a2b6423e8b6f0a963e9439595630146245c48a92510c69)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35938 : (runProg 6 (evenMask 217) (s35938,get4 s35938 0) p35938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h82 h84 h86 h88 h106 h110
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R Z6712 u118 118),(R u1 Z3 1)⟩,⟨(R Z1153 u24 24),(R (R Z4870 u38 38) u72 72),(R (R Z7791 u110 110) u116 116),(R Z1153 u24 24)⟩,⟨Z2189,(R Z5502 u87 87),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z6016 u68 68) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4152,(R (R (R Z6928 u70 70) u83 83) u110 110),(R u15 Z308 15)⟩,⟨(R (R Z1495 u85 85) u94 94),Z4983,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2342 u110 110),(R (R Z5584 u90 90) u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3267 63),Z6148,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4468,(R Z7331 u83 83),(R u15 Z529 15)⟩,⟨Z1821,(R Z5102 u90 90),Z1821,Z1821⟩,⟨(R u49 Z2609 49),(R Z5739 u96 96),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3501,Z6428,Z3501,Z3501⟩⟩,⟨⟨Z695,(R (R Z4748 u72 72) u120 120),(R Z7668 u92 92),Z695⟩,⟨Z2009,(R (R Z5419 u87 87) u90 90),Z2009,Z2009⟩,⟨(R u113 Z2946 113),Z5828,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3699,(R Z6588 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R (R (R Z6818 u68 68) u92 92) u94 94),(R u1 Z37 1)⟩,⟨(R Z1287 u81 81),(R Z4894 u72 72),(R (R (R Z7849 u110 110) u116 116) u118 118),(R Z1287 u81 81)⟩,⟨Z2248,(R Z5522 u90 90),Z2248,Z2248⟩,⟨Z3177,(R (R Z6043 u70 70) u85 85),Z3177,Z3177⟩⟩,⟨⟨(R Z376 u24 24),(R Z4329 u87 87),(R (R Z7018 u70 70) u110 110),(R Z376 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5010 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5620 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R (R Z6246 u83 83) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z579,(R Z4556 u38 38),(R (R (R Z7423 u85 85) u92 92) u94 94),Z579⟩,⟨Z1837,(R Z5127 u96 96),Z1837,Z1837⟩,⟨Z2700,(R (R Z5758 u38 38) u120 120),Z2700,Z2700⟩,⟨Z3572,(R Z6472 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z7690 u94 94),(R u15 Z735 15)⟩,⟨Z2040,(R (R Z5443 u87 87) u96 96),Z2040,Z2040⟩,⟨(R Z2991 u42 42),(R Z5860 u120 120),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3737,(R Z6624 u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z4040 u72 72) u120 120),(R (R Z6834 u68 68) u94 94),(R (R Z139 u68 68) u83 83)⟩,⟨Z1349,Z4916,Z1349,Z1349⟩,⟨(R u106 Z2272 106),(R (R Z5542 u38 38) u90 90),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6079 u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4376 u90 90),(R Z7095 u92 92),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u110 110),(R Z5662 u96 96),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3376,(R (R Z6288 u83 83) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4644,(R Z7587 u94 94),(R (R Z617 u68 68) u92 92)⟩,⟨(R Z1893 u38 38),(R Z5148 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5782,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3620,(R Z6514 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4817 u38 38) u72 72) u90 90),(R Z7717 u94 94),(R u79 Z753 79)⟩,⟨Z2083,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z5922,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3765,(R Z6663 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4088 u38 38),(R Z6855 u68 68),(R u1 Z206 1)⟩,⟨Z1404,(R Z4965 u87 87),Z1404,Z1404⟩,⟨Z2288,(R Z5561 u90 90),Z2288,Z2288⟩,⟨(R u127 Z3248 127),(R Z6107 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4408 u90 90),(R (R Z7125 u94 94) u116 116),(R Z481 u42 42)⟩,⟨Z1789,Z5053,Z1789,Z1789⟩,⟨(R u113 Z2532 113),(R Z5713 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R Z6330 u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z657 79),(R Z4724 u120 120),(R (R (R Z7639 u92 92) u94 94) u110 110),(R u79 Z657 79)⟩,⟨Z1923,Z5168,Z1923,Z1923⟩,⟨Z2871,(R Z5806 u38 38),Z2871,Z2871⟩,⟨Z3665,Z6551,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4849 u72 72) u96 96),Z7740,(R u79 Z788 79)⟩,⟨(R u106 Z2164 106),(R (R Z5479 u38 38) u87 87),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3092,(R Z5980 u68 68),Z3092,Z3092⟩,⟨Z3817,Z6686,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R (R Z6724 u68 68) u70 70),(R u1 Z9 1)⟩,⟨Z1238,(R (R Z4874 u38 38) u72 72),(R Z7824 u116 116),Z1238⟩,⟨Z2211,(R (R Z5506 u87 87) u120 120),Z2211,Z2211⟩,⟨(R u63 Z3138 63),(R (R Z6022 u68 68) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4169,(R (R Z6977 u70 70) u92 92),(R u15 Z317 15)⟩,⟨Z1501,Z4989,Z1501,Z1501⟩,⟨Z2347,(R Z5598 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3271 63),(R Z6155 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4512,(R (R (R Z7339 u83 83) u92 92) u110 110),(R u79 Z544 79)⟩,⟨Z1825,(R (R Z5106 u38 38) u90 90),Z1825,Z1825⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5745 u96 96),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3521,(R Z6438 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4754 u72 72) u90 90),(R Z7673 u92 92),(R (R Z719 u70 70) u110 110)⟩,⟨Z2019,(R (R Z5423 u87 87) u90 90),Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z5832 u120 120),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3718,(R Z6596 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3918 u90 90),(R (R Z6822 u68 68) u92 92),(R u1 Z44 1)⟩,⟨Z1294,(R Z4899 u72 72),Z1294,Z1294⟩,⟨Z2252,(R (R Z5529 u90 90) u120 120),Z2252,Z2252⟩,⟨Z3189,(R Z6052 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z406,(R (R Z4335 u38 38) u87 87),(R (R Z7027 u70 70) u110 110),Z406⟩,⟨(R Z1628 u24 24),Z5016,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5638,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R (R Z6252 u83 83) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z586,Z4576,(R (R Z7439 u85 85) u94 94),Z586⟩,⟨Z1846,Z5134,Z1846,Z1846⟩,⟨(R u49 Z2712 49),Z5763,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3589,(R Z6476 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4804 u38 38) u72 72) u87 87),(R (R Z7695 u94 94) u118 118),(R u15 Z741 15)⟩,⟨Z2050,(R Z5448 u87 87),Z2050,Z2050⟩,⟨(R (R Z3013 u90 90) u114 114),Z5864,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,⟨Z3745,Z6632,Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z152,Z4051,(R (R Z6838 u68 68) u94 94),Z152⟩,⟨Z1356,Z4920,Z1356,Z1356⟩,⟨Z2276,(R Z5547 u90 90),Z2276,Z2276⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6084 u70 70),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4381 u90 90),(R Z7111 u92 92),(R u65 Z449 65)⟩,⟨(R Z1735 u38 38),Z5034,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2509 49),(R Z5678 u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R (R Z6304 u85 85) u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z622 15),(R Z4684 u120 120),Z7617,(R u15 Z622 15)⟩,⟨Z1899,(R Z5154 u120 120),Z1899,Z1899⟩,⟨(R u63 Z2814 63),(R Z5786 u120 120),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,(R (R Z6521 u94 94) u116 116),Z3637,Z3637⟩⟩,⟨⟨Z758,(R (R Z4822 u72 72) u90 90),(R (R Z7723 u94 94) u110 110),Z758⟩,⟨Z2102,(R Z5465 u87 87),Z2102,Z2102⟩,⟨(R u127 Z3061 127),(R Z5946 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3773,Z6671,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4108,(R Z6868 u68 68),(R u65 Z233 65)⟩,⟨Z1413,(R Z4969 u90 90),Z1413,Z1413⟩,⟨Z2302,(R Z5565 u90 90),Z2302,Z2302⟩,⟨(R u127 Z3252 127),(R Z6123 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4416 u90 90),Z7153,(R Z485 u42 42)⟩,⟨Z1798,(R (R Z5088 u87 87) u90 90),Z1798,Z1798⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z5717 u38 38) u96 96),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3445,(R (R Z6338 u85 85) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z671,(R Z4733 u72 72),(R Z7643 u92 92),Z671⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z5180 u120 120),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R Z2884 u24 24),(R Z5810 u38 38),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3680,(R Z6559 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7752 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2171 106),(R Z5484 u87 87),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3096,(R Z5990 u68 68),Z3096,Z3096⟩,⟨Z3829,(R (R Z6692 u110 110) u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z6741 u68 68),(R u65 Z24 65)⟩,⟨Z1259,(R Z4879 u72 72),(R Z7829 u110 110),Z1259⟩,⟨Z2235,(R (R Z5510 u90 90) u96 96),Z2235,Z2235⟩,⟨(R u127 Z3153 127),(R Z6027 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4183,(R (R Z6982 u70 70) u94 94),(R u79 Z344 79)⟩,⟨Z1507,Z5001,Z1507,Z1507⟩,⟨Z2364,(R (R Z5605 u96 96) u120 120),Z2364,Z2364⟩,⟨(R u127 Z3291 127),(R Z6163 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4519 u38 38) u96 96),(R (R Z7347 u83 83) u94 94),(R u79 Z555 79)⟩,⟨Z1829,(R Z5111 u90 90),Z1829,Z1829⟩,⟨Z2658,(R Z5749 u96 96),Z2658,Z2658⟩,⟨Z3538,Z6448,Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R Z4759 u38 38) u72 72),(R (R Z7680 u92 92) u118 118),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z2028,(R (R (R Z5428 u87 87) u90 90) u120 120),Z2028,Z2028⟩,⟨Z2976,(R Z5836 u120 120),Z2976,Z2976⟩,⟨Z3724,Z6608,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u72 72),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u1 Z92 1)⟩,⟨Z1301,(R Z4903 u72 72),Z1301,Z1301⟩,⟨Z2262,(R (R (R Z5533 u38 38) u90 90) u96 96),Z2262,Z2262⟩,⟨Z3196,(R (R Z6058 u70 70) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),(R Z4356 u87 87),(R (R (R Z7031 u70 70) u110 110) u116 116),(R u1 Z415 1)⟩,⟨Z1659,Z5020,Z1659,Z1659⟩,⟨Z2475,(R Z5650 u120 120),Z2475,Z2475⟩,⟨Z3352,(R Z6260 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z590,Z4584,(R Z7568 u92 92),Z590⟩,⟨(R Z1866 u68 68),(R Z5138 u96 96),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2719 49),Z5774,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R (R Z6484 u92 92) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4809 u72 72) u87 87),(R (R Z7702 u94 94) u116 116),(R u79 Z745 79)⟩,⟨Z2058,(R Z5452 u87 87),Z2058,Z2058⟩,⟨(R u63 Z3024 63),Z5868,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3756,(R Z6644 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4072,(R (R Z6845 u68 68) u116 116),(R Z164 u20 20)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4956 u87 87),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u106 Z2280 106),(R (R Z5551 u38 38) u90 90),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3235 63),(R (R Z6091 u70 70) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z460,(R (R Z4387 u38 38) u90 90),(R Z7117 u92 92),Z460⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5044 u120 120),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u49 Z2515 49),Z5693,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3403,(R Z6312 u85 85),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z633 15),(R Z4700 u120 120),(R Z7631 u116 116),(R u15 Z633 15)⟩,⟨Z1906,(R Z5159 u38 38),Z1906,Z1906⟩,⟨(R u63 Z2826 63),(R Z5791 u38 38),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,(R Z6531 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4827 u72 72) u96 96),(R (R (R Z7727 u94 94) u110 110) u116 116),(R u15 Z762 15)⟩,⟨(R Z2108 u42 42),(R (R Z5470 u87 87) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3073,(R Z5958 u68 68),Z3073,Z3073⟩,⟨Z3795,(R Z6675 u110 110),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z258,Z4116,(R (R Z6882 u68 68) u116 116),Z258⟩,⟨Z1455,(R Z4974 u90 90),Z1455,Z1455⟩,⟨Z2314,(R Z5576 u90 90),Z2314,Z2314⟩,⟨(R u127 Z3256 127),Z6132,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z4424,(R Z7165 u118 118),(R (R Z506 u66 66) u90 90)⟩,⟨Z1812,(R (R Z5093 u38 38) u87 87),Z1812,Z1812⟩,⟨(R u49 Z2546 49),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z6347 u85 85),Z3458,Z3458⟩⟩,⟨⟨Z684,(R Z4739 u72 72),(R Z7651 u92 92),Z684⟩,⟨Z1977,Z5185,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R Z5814 u38 38) u120 120),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3686,Z6566,Z3686,Z3686⟩⟩,⟨⟨(R Z940 u20 20),(R Z4860 u72 72),(R (R Z7766 u116 116) u118 118),(R Z940 u20 20)⟩,⟨(R u106 Z2178 106),(R Z5494 u87 87),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z5996 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨Z3842,(R Z6700 u110 110),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R (R (R Z6781 u68 68) u85 85) u92 92),(R u65 Z30 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4889 u72 72),(R (R Z7843 u110 110) u116 116),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2240,(R (R Z5518 u90 90) u120 120),Z2240,Z2240⟩,⟨(R u127 Z3164 127),(R Z6032 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z364,(R Z4320 u87 87),(R (R (R Z6989 u70 70) u94 94) u116 116),Z364⟩,⟨Z1516,(R Z5006 u96 96),Z1516,Z1516⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5614 u120 120),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3317,(R (R Z6234 u83 83) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4548 u96 96),(R (R (R Z7351 u83 83) u94 94) u118 118),Z567⟩,⟨Z1833,(R Z5116 u96 96),Z1833,Z1833⟩,⟨(R Z2670 u20 20),(R Z5753 u38 38),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3543,(R Z6455 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z730 15),(R Z4764 u72 72),(R (R Z7684 u92 92) u110 110),(R u15 Z730 15)⟩,⟨Z2036,(R (R Z5434 u38 38) u87 87),Z2036,Z2036⟩,⟨Z2987,Z5856,Z2987,Z2987⟩,⟨Z3729,(R Z6616 u110 110),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u72 72),(R (R Z6830 u68 68) u94 94),(R u1 Z103 1)⟩,⟨(R Z1310 u18 18),(R Z4910 u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2268 u42 42),(R (R Z5538 u90 90) u96 96),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3200,(R Z6064 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z424 1),(R Z4363 u87 87),(R (R Z7057 u83 83) u94 94),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5025 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2497,(R Z5657 u96 96),Z2497,Z2497⟩,⟨Z3359,(R Z6276 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R Z613 u68 68),(R Z4600 u38 38),(R Z7578 u94 94),(R Z613 u68 68)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z5144 u96 96),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨Z2764,Z5778,Z2764,Z2764⟩,⟨Z3616,(R Z6492 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4813 u72 72) u90 90),(R Z7713 u94 94),(R u79 Z749 79)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5456 u87 87) u96 96),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u63 Z3036 63),(R Z5872 u120 120),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3761,Z6655,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z194,(R Z4080 u96 96),(R Z6850 u68 68),Z194⟩,⟨Z1397,(R Z4961 u87 87),Z1397,Z1397⟩,⟨(R u106 Z2284 106),(R (R (R Z5556 u38 38) u90 90) u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u63 Z3241 63),(R (R Z6096 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z471,(R Z4400 u90 90),(R Z7121 u94 94),Z471⟩,⟨Z1782,Z5049,Z1782,Z1782⟩,⟨(R u49 Z2522 49),Z5707,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3417,(R Z6323 u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),(R Z4712 u120 120),(R (R Z7635 u92 92) u94 94),(R u79 Z646 79)⟩,⟨Z1918,(R Z5163 u38 38),Z1918,Z1918⟩,⟨Z2860,(R Z5802 u38 38),Z2860,Z2860⟩,⟨Z3651,Z6540,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z766 15),(R Z4836 u72 72),Z7733,(R u15 Z766 15)⟩,⟨(R u106 Z2115 106),(R (R Z5475 u38 38) u87 87),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3085,(R (R Z5968 u68 68) u83 83),Z3085,Z3085⟩,⟨Z3811,(R Z6681 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z4136 u90 90),(R Z6896 u70 70),(R (R Z272 u22 22) u38 38)⟩,⟨Z1467,(R Z4978 u90 90),Z1467,Z1467⟩,⟨Z2319,(R Z5580 u90 90),Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z6140,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R Z7172 u118 118),(R u15 Z518 15)⟩,⟨Z1817,(R Z5098 u87 87),Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R Z5727 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,Z6410,Z3465,Z3465⟩⟩,⟨⟨Z690,(R Z4743 u72 72),(R Z7661 u92 92),Z690⟩,⟨Z2001,(R Z5190 u120 120),Z2001,Z2001⟩,⟨(R u49 Z2930 49),Z5824,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3691,Z6579,Z3691,Z3691⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z4865 u72 72) u120 120),(R Z7779 u116 116),(R Z1046 u22 22)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5498 u87 87),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6008 u68 68),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,⟨Z3854,(R Z6706 u116 116),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R (R Z6713 u68 68) u70 70),(R u1 Z4 1)⟩,⟨(R Z1154 u24 24),(R (R Z4871 u38 38) u72 72),(R Z7795 u116 116),(R Z1154 u24 24)⟩,⟨Z2191,(R (R Z5503 u87 87) u120 120),Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R (R Z6018 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4153 u38 38),(R Z6970 u70 70),(R u15 Z309 15)⟩,⟨(R Z1496 u94 94),Z4986,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2343 u110 110),(R (R Z5585 u90 90) u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3268 63),Z6150,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R (R (R Z7332 u83 83) u92 92) u94 94),(R u15 Z531 15)⟩,⟨Z1822,(R Z5103 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2610 49),(R Z5741 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z6430,Z3505,Z3505⟩⟩,⟨⟨Z696,(R Z4749 u72 72),(R (R Z7670 u92 92) u116 116),Z696⟩,⟨Z2010,(R (R (R Z5420 u87 87) u90 90) u96 96),Z2010,Z2010⟩,⟨(R u113 Z2947 113),(R Z5829 u120 120),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3701,(R Z6591 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R (R Z6819 u68 68) u92 92),(R u1 Z39 1)⟩,⟨Z1289,(R Z4896 u72 72),(R (R Z7850 u110 110) u116 116),Z1289⟩,⟨Z2249,(R (R Z5523 u38 38) u90 90),Z2249,Z2249⟩,⟨Z3182,(R (R Z6044 u70 70) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z377 u24 24),(R Z4331 u87 87),(R (R Z7019 u70 70) u116 116),(R Z377 u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5011 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5621 u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R (R Z6248 u83 83) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z580,Z4560,(R (R Z7429 u85 85) u92 92),Z580⟩,⟨Z1838,Z5128,Z1838,Z1838⟩,⟨(R u49 Z2705 49),(R Z5759 u38 38),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R Z6473 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4801 u72 72) u87 87),(R Z7692 u94 94),(R u15 Z736 15)⟩,⟨Z2047,(R Z5444 u87 87),Z2047,Z2047⟩,⟨(R u106 Z2994 106),(R Z5861 u120 120),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3739,Z6627,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z146,(R Z4044 u72 72),(R (R (R Z6835 u68 68) u94 94) u110 110),Z146⟩,⟨Z1350,Z4917,Z1350,Z1350⟩,⟨Z2273,(R Z5543 u90 90),Z2273,Z2273⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6081 u70 70),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4377 u90 90) u96 96),(R (R Z7107 u92 92) u94 94),(R u65 Z440 65)⟩,⟨Z1712,Z5031,Z1712,Z1712⟩,⟨(R Z2503 u110 110),(R Z5669 u120 120),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3378,(R Z6290 u83 83),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4645,Z7590,Z618⟩,⟨(R Z1894 u38 38),Z5149,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R Z5783 u120 120),Z2806,Z2806⟩,⟨Z3632,(R Z6516 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4818 u72 72) u90 90),(R Z7718 u94 94),(R u79 Z754 79)⟩,⟨Z2095,(R (R Z5462 u87 87) u96 96),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z5930,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3767,(R Z6664 u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4092,(R (R Z6860 u68 68) u116 116),(R u1 Z211 1)⟩,⟨Z1406,(R Z4966 u90 90),Z1406,Z1406⟩,⟨Z2293,(R Z5562 u90 90),Z2293,Z2293⟩,⟨(R u127 Z3249 127),(R Z6108 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4412 u90 90) u120 120),(R (R Z7126 u94 94) u118 118),(R Z482 u42 42)⟩,⟨Z1791,(R Z5054 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2534 113),(R (R Z5714 u96 96) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3436,(R Z6332 u85 85),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z658 79),(R Z4728 u120 120),(R (R (R Z7640 u92 92) u94 94) u116 116),(R u79 Z658 79)⟩,⟨Z1951,(R Z5169 u120 120),Z1951,Z1951⟩,⟨(R Z2881 u24 24),(R Z5807 u38 38),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3666,Z6552,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4850 u38 38) u72 72) u96 96),Z7748,(R u79 Z791 79)⟩,⟨(R u106 Z2165 106),(R (R Z5480 u38 38) u87 87),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3093,(R (R Z5982 u68 68) u92 92),Z3093,Z3093⟩,⟨Z3823,Z6687,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R (R (R Z6727 u68 68) u70 70) u110 110),(R u1 Z12 1)⟩,⟨Z1241,(R (R Z4875 u38 38) u72 72),(R Z7825 u118 118),Z1241⟩,⟨Z2212,(R (R Z5507 u87 87) u120 120),Z2212,Z2212⟩,⟨(R u63 Z3140 63),(R (R Z6023 u68 68) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4172,(R (R (R Z6978 u70 70) u92 92) u110 110),(R u15 Z318 15)⟩,⟨Z1503,Z4990,Z1503,Z1503⟩,⟨Z2351,(R (R Z5599 u38 38) u96 96),Z2351,Z2351⟩,⟨(R u63 Z3272 63),(R Z6156 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4513 u96 96),(R (R Z7343 u83 83) u94 94),(R u79 Z545 79)⟩,⟨Z1826,(R Z5107 u90 90),Z1826,Z1826⟩,⟨Z2652,(R Z5746 u96 96),Z2652,Z2652⟩,⟨Z3524,(R Z6440 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4756 u72 72),(R Z7677 u92 92),(R (R Z720 u94 94) u110 110)⟩,⟨Z2024,(R (R Z5425 u87 87) u90 90),Z2024,Z2024⟩,⟨Z2965,Z5833,Z2965,Z2965⟩,⟨Z3719,Z6599,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z3966,(R (R Z6823 u68 68) u92 92),Z88⟩,⟨Z1295,(R Z4900 u72 72),Z1295,Z1295⟩,⟨Z2259,(R Z5530 u90 90),Z2259,Z2259⟩,⟨Z3191,(R (R Z6054 u70 70) u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u1 Z408 1),(R Z4348 u87 87),(R (R Z7028 u70 70) u116 116),(R u1 Z408 1)⟩,⟨Z1629,Z5017,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5643,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R Z6254 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z587,(R Z4577 u120 120),(R (R (R Z7441 u85 85) u94 94) u116 116),Z587⟩,⟨Z1849,(R Z5135 u120 120),Z1849,Z1849⟩,⟨(R u49 Z2713 49),Z5764,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3591,(R (R Z6479 u92 92) u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4805 u72 72) u87 87),(R Z7696 u94 94),(R u79 Z742 79)⟩,⟨(R Z2051 u38 38),(R Z5449 u87 87),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3018,Z5865,Z3018,Z3018⟩,⟨Z3746,Z6636,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z154,Z4052,(R Z6839 u68 68),Z154⟩,⟨Z1364,(R (R Z4952 u87 87) u90 90),Z1364,Z1364⟩,⟨Z2277,(R (R Z5548 u90 90) u120 120),Z2277,Z2277⟩,⟨(R u63 Z3232 63),(R (R Z6087 u70 70) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4383 u90 90),(R (R Z7114 u92 92) u110 110),(R u65 Z450 65)⟩,⟨(R Z1736 u42 42),Z5035,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2510 49),(R Z5679 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R (R Z6306 u85 85) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z630 15),Z4688,Z7622,(R u15 Z630 15)⟩,⟨Z1900,Z5155,Z1900,Z1900⟩,⟨(R u63 Z2815 63),(R Z5787 u120 120),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,(R (R Z6522 u94 94) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4823 u72 72) u90 90) u120 120),(R (R Z7724 u94 94) u116 116),(R u15 Z759 15)⟩,⟨(R Z2104 u42 42),(R Z5467 u87 87),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z5954 u68 68) u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3774,Z6672,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4112 u120 120),(R (R Z6871 u68 68) u116 116),(R u65 Z238 65)⟩,⟨(R Z1418 u20 20),(R (R Z4970 u38 38) u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2303,(R Z5573 u90 90),Z2303,Z2303⟩,⟨(R u127 Z3253 127),(R Z6128 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4417 u90 90),(R Z7154 u110 110),(R u106 Z489 106)⟩,⟨Z1799,(R Z5090 u87 87),Z1799,Z1799⟩,⟨(R u49 Z2542 49),(R (R Z5719 u38 38) u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,(R (R Z6340 u85 85) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z676,(R (R Z4736 u72 72) u87 87),(R Z7645 u92 92),Z676⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),Z5182,(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨(R Z2885 u24 24),(R (R Z5811 u38 38) u120 120),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3682,(R Z6560 u116 116),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4857 u72 72) u96 96),Z7753,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2172 106),(R (R Z5485 u87 87) u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3097,(R Z5991 u68 68),Z3097,Z3097⟩,⟨Z3830,(R (R Z6695 u110 110) u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R (R Z6744 u68 68) u110 110),(R u65 Z25 65)⟩,⟨Z1260,(R (R Z4880 u72 72) u120 120),(R (R Z7830 u116 116) u118 118),Z1260⟩,⟨Z2236,(R Z5511 u90 90),Z2236,Z2236⟩,⟨(R u127 Z3154 127),(R Z6028 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4184,(R (R Z6985 u70 70) u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1510,(R Z5002 u96 96),Z1510,Z1510⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5606 u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3293 127),(R Z6164 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4520 u38 38) u96 96),(R (R Z7348 u83 83) u94 94),(R u79 Z556 79)⟩,⟨Z1830,(R (R Z5112 u90 90) u120 120),Z1830,Z1830⟩,⟨Z2659,(R (R Z5750 u96 96) u120 120),Z2659,Z2659⟩,⟨Z3539,(R (R Z6450 u92 92) u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z726 15),(R Z4760 u72 72),(R Z7681 u92 92),(R u15 Z726 15)⟩,⟨Z2029,(R (R Z5429 u87 87) u90 90),Z2029,Z2029⟩,⟨Z2978,Z5853,Z2978,Z2978⟩,⟨Z3725,Z6609,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3980 u72 72),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u1 Z100 1)⟩,⟨Z1304,(R Z4906 u87 87),Z1304,Z1304⟩,⟨(R Z2263 u42 42),(R (R Z5534 u90 90) u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3197,(R (R Z6060 u70 70) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4357 u87 87) u120 120),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5021 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2477,Z5652,Z2477,Z2477⟩,⟨Z3353,(R Z6264 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z591,Z4585,(R (R Z7575 u92 92) u116 116),Z591⟩,⟨(R (R Z1867 u68 68) u116 116),(R (R Z5139 u38 38) u96 96),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u113 Z2743 113),Z5775,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R (R Z6486 u92 92) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7707 u94 94),(R u79 Z746 79)⟩,⟨Z2061,(R Z5453 u87 87),Z2061,Z2061⟩,⟨(R u63 Z3025 63),(R Z5869 u120 120),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3758,(R Z6647 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4076,(R Z6847 u68 68),(R Z165 u20 20)⟩,⟨(R Z1390 u92 92),(R (R Z4957 u38 38) u87 87),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2281 106),(R (R Z5553 u38 38) u90 90),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u63 Z3237 63),(R (R Z6092 u70 70) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z462,(R Z4389 u90 90),(R Z7118 u94 94),Z462⟩,⟨Z1765,Z5045,Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R Z5695 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z6316 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),Z4701,(R Z7632 u118 118),(R u15 Z634 15)⟩,⟨Z1911,(R Z5160 u38 38),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z5792 u38 38),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3645,(R Z6532 u94 94),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z763 15),(R Z4828 u72 72),(R (R Z7729 u94 94) u110 110),(R u15 Z763 15)⟩,⟨(R u106 Z2110 106),(R Z5471 u87 87),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3079,(R Z5959 u68 68),Z3079,Z3079⟩,⟨Z3797,(R Z6676 u110 110),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4120,(R (R Z6889 u70 70) u92 92),(R Z269 u38 38)⟩,⟨Z1456,(R Z4975 u90 90),Z1456,Z1456⟩,⟨Z2315,(R Z5577 u90 90),Z2315,Z2315⟩,⟨(R u127 Z3257 127),Z6135,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R Z4428 u96 96),(R (R Z7167 u110 110) u116 116),Z512⟩,⟨Z1813,(R Z5094 u87 87),Z1813,Z1813⟩,⟨(R u49 Z2547 49),(R (R Z5723 u38 38) u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z6348 u85 85),Z3460,Z3460⟩⟩,⟨⟨Z686,(R (R Z4740 u72 72) u96 96),(R Z7655 u92 92),Z686⟩,⟨Z1978,(R Z5187 u120 120),Z1978,Z1978⟩,⟨(R u49 Z2921 49),(R (R Z5815 u38 38) u120 120),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3688,Z6567,Z3688,Z3688⟩⟩,⟨⟨(R Z941 u20 20),(R Z4862 u72 72),(R Z7767 u116 116),(R Z941 u20 20)⟩,⟨(R u106 Z2182 106),(R Z5495 u87 87),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3120 u92 92),(R Z6000 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨Z3843,(R (R Z6702 u116 116) u118 118),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R (R (R Z6782 u68 68) u85 85) u94 94),(R u65 Z32 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4890 u72 72),(R Z7845 u110 110),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2241,(R Z5519 u90 90),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R Z6038 u70 70) u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z366,(R Z4324 u87 87),(R Z6994 u70 70),Z366⟩,⟨Z1519,(R Z5007 u96 96),Z1519,Z1519⟩,⟨Z2401,Z5615,Z2401,Z2401⟩,⟨Z3318,(R (R Z6236 u83 83) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z569,(R Z4549 u96 96),(R (R Z7352 u83 83) u94 94),Z569⟩,⟨Z1834,Z5117,Z1834,Z1834⟩,⟨(R Z2671 u20 20),(R Z5755 u38 38),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3553,(R Z6456 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4765 u72 72) u120 120),(R (R Z7686 u92 92) u116 116),(R u15 Z731 15)⟩,⟨Z2037,(R Z5439 u87 87),Z2037,Z2037⟩,⟨(R Z2988 u42 42),(R Z5857 u120 120),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3730,(R Z6619 u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4028 u72 72),(R (R Z6831 u68 68) u94 94),(R u1 Z104 1)⟩,⟨(R Z1314 u18 18),Z4911,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2269 106),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3201,(R Z6067 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),(R Z4364 u87 87),(R (R Z7064 u83 83) u110 110),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5026 u38 38) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2498,(R Z5659 u96 96),Z2498,Z2498⟩,⟨Z3372,(R (R Z6280 u83 83) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R Z614 u92 92),(R Z4604 u38 38),(R Z7583 u94 94),(R Z614 u92 92)⟩,⟨Z1871,(R (R Z5145 u96 96) u120 120),Z1871,Z1871⟩,⟨(R (R Z2776 u22 22) u38 38),Z5779,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3617,(R Z6494 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4814 u72 72) u90 90),(R (R Z7714 u94 94) u110 110),(R u79 Z750 79)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5458 u87 87) u96 96),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u63 Z3037 63),Z5882,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3762,Z6656,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4084,(R Z6851 u68 68),(R u1 Z199 1)⟩,⟨Z1398,(R Z4962 u87 87),Z1398,Z1398⟩,⟨Z2285,(R (R Z5557 u38 38) u90 90),Z2285,Z2285⟩,⟨(R u63 Z3242 63),(R Z6098 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z473,(R Z4404 u90 90),(R Z7122 u94 94),Z473⟩,⟨Z1786,Z5050,Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R (R Z5708 u38 38) u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z6326 u85 85),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z647 79),Z4716,(R (R Z7636 u92 92) u94 94),(R u79 Z647 79)⟩,⟨Z1919,(R Z5164 u38 38),Z1919,Z1919⟩,⟨Z2862,(R Z5803 u38 38),Z2862,Z2862⟩,⟨Z3652,Z6543,Z3652,Z3652⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4838 u72 72) u96 96),Z7734,(R u15 Z767 15)⟩,⟨(R u106 Z2116 106),(R (R Z5476 u38 38) u87 87),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3086,(R (R Z5970 u68 68) u85 85),Z3086,Z3086⟩,⟨Z3813,(R Z6682 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4140,(R Z6900 u70 70),(R (R Z273 u22 22) u38 38)⟩,⟨Z1470,(R Z4980 u96 96),Z1470,Z1470⟩,⟨Z2338,(R (R Z5581 u90 90) u120 120),Z2338,Z2338⟩,⟨Z3264,Z6143,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R (R (R Z7295 u83 83) u85 85) u92 92),(R u15 Z519 15)⟩,⟨Z1818,(R (R Z5099 u87 87) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2596 49),(R Z5728 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,Z6412,Z3467,Z3467⟩⟩,⟨⟨Z691,(R Z4745 u72 72),(R Z7662 u92 92),Z691⟩,⟨Z2002,(R Z5191 u120 120),Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z5825 u120 120),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3692,Z6583,Z3692,Z3692⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4866 u72 72),(R Z7784 u116 116),(R Z1048 u22 22)⟩,⟨(R u106 Z2186 106),(R Z5499 u87 87),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3124,(R Z6011 u68 68),Z3124,Z3124⟩,⟨Z3858,(R Z6707 u116 116),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R (R (R Z6719 u68 68) u70 70) u92 92),(R u1 Z5 1)⟩,⟨Z1235,(R (R Z4872 u38 38) u72 72),(R Z7809 u116 116),Z1235⟩,⟨Z2192,(R Z5504 u87 87),Z2192,Z2192⟩,⟨(R u63 Z3136 63),(R (R Z6019 u68 68) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4155 u38 38),(R (R (R Z6971 u70 70) u92 92) u94 94),(R u15 Z314 15)⟩,⟨(R (R Z1497 u85 85) u94 94),Z4987,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2344 u110 110),(R Z5586 u90 90),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3269 63),Z6151,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4500,(R (R Z7336 u83 83) u92 92),(R u79 Z539 79)⟩,⟨Z1823,(R (R Z5104 u90 90) u96 96),Z1823,Z1823⟩,⟨(R u113 Z2632 113),(R Z5742 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z6432,Z3506,Z3506⟩⟩,⟨⟨Z697,(R Z4750 u72 72),(R (R Z7671 u92 92) u118 118),Z697⟩,⟨Z2015,(R (R Z5421 u87 87) u90 90),Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z5830,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3703,(R Z6592 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R (R Z6820 u68 68) u92 92),(R u1 Z40 1)⟩,⟨Z1291,(R Z4897 u72 72),(R (R Z7852 u116 116) u118 118),Z1291⟩,⟨Z2250,(R Z5526 u90 90),Z2250,Z2250⟩,⟨Z3183,(R Z6050 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R Z378 u24 24),(R Z4332 u87 87),(R (R Z7020 u70 70) u118 118),(R Z378 u24 24)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5012 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5623 u38 38),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R (R Z6249 u83 83) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z581,Z4568,(R (R (R Z7430 u85 85) u92 92) u110 110),Z581⟩,⟨Z1843,(R Z5129 u38 38),Z1843,Z1843⟩,⟨(R u49 Z2706 49),(R Z5760 u38 38),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R Z6474 u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z7693 u94 94) u110 110),(R u15 Z737 15)⟩,⟨Z2048,(R (R Z5445 u38 38) u87 87),Z2048,Z2048⟩,⟨(R u106 Z2997 106),Z5862,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3741,Z6628,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z148,(R Z4048 u72 72),(R (R (R Z6836 u68 68) u94 94) u116 116),Z148⟩,⟨Z1351,(R Z4918 u120 120),Z1351,Z1351⟩,⟨Z2274,(R Z5545 u90 90),Z2274,Z2274⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z6082 u70 70),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4379 u90 90) u96 96),(R Z7108 u92 92),(R u65 Z441 65)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5032,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2504 u110 110),Z5671,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3380,(R Z6292 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z619 15),Z4676,Z7596,(R u15 Z619 15)⟩,⟨(R Z1896 u38 38),Z5152,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2808 63),Z5784,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3633,(R (R Z6519 u94 94) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4820 u72 72) u90 90),(R (R Z7719 u94 94) u110 110),(R u79 Z755 79)⟩,⟨Z2096,(R (R Z5463 u87 87) u96 96),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z5934,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3769,(R Z6667 u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4100,(R Z6864 u68 68),(R u1 Z212 1)⟩,⟨Z1407,(R Z4967 u90 90),Z1407,Z1407⟩,⟨Z2295,(R (R Z5563 u90 90) u120 120),Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z6112 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4413 u90 90),(R Z7127 u94 94),(R Z483 u42 42)⟩,⟨Z1796,(R Z5055 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2535 113),(R Z5715 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R (R Z6335 u85 85) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z659 79),Z4731,(R (R (R Z7641 u92 92) u94 94) u118 118),(R u79 Z659 79)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5178,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2882 u24 24),(R (R Z5808 u38 38) u120 120),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3668,(R Z6555 u110 110),Z3668,Z3668⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z4853 u72 72) u96 96),Z7749,(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2166 106),(R Z5482 u87 87),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3094,(R (R Z5984 u68 68) u92 92),Z3094,Z3094⟩,⟨Z3826,Z6688,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R (R Z6736 u68 68) u92 92),(R u1 Z15 1)⟩,⟨Z1242,(R Z4877 u72 72),Z7826,Z1242⟩,⟨Z2214,(R Z5508 u87 87),Z2214,Z2214⟩,⟨(R u127 Z3151 127),(R (R Z6024 u68 68) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4176,(R (R (R Z6979 u70 70) u92 92) u116 116),(R u15 Z320 15)⟩,⟨Z1504,(R Z4991 u96 96),Z1504,Z1504⟩,⟨Z2352,(R Z5600 u96 96),Z2352,Z2352⟩,⟨(R u63 Z3273 63),(R Z6159 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4515 u96 96),(R (R Z7344 u83 83) u94 94),(R u79 Z550 79)⟩,⟨Z1827,(R Z5109 u90 90),Z1827,Z1827⟩,⟨Z2653,(R (R Z5747 u96 96) u120 120),Z2653,Z2653⟩,⟨Z3525,(R Z6444 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z4757 u72 72) u96 96),(R (R Z7678 u92 92) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z2025,(R (R Z5426 u87 87) u90 90),Z2025,Z2025⟩,⟨Z2966,Z5834,Z2966,Z2966⟩,⟨Z3721,Z6604,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3973 u72 72),(R (R Z6824 u68 68) u92 92),(R u1 Z90 1)⟩,⟨Z1298,(R (R Z4901 u72 72) u120 120),Z1298,Z1298⟩,⟨Z2260,(R Z5531 u90 90),Z2260,Z2260⟩,⟨Z3194,(R (R Z6055 u70 70) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z411 1),(R Z4353 u87 87),(R (R Z7029 u70 70) u118 118),(R u1 Z411 1)⟩,⟨(R Z1630 u24 24),(R Z5018 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2454,(R Z5647 u120 120),Z2454,Z2454⟩,⟨Z3328,(R Z6255 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z588,(R Z4579 u120 120),(R Z7446 u85 85),Z588⟩,⟨Z1855,Z5136,Z1855,Z1855⟩,⟨(R u49 Z2717 49),(R Z5765 u120 120),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3593,(R (R Z6480 u92 92) u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4807 u72 72) u87 87),(R Z7700 u94 94),(R u79 Z743 79)⟩,⟨(R Z2052 u38 38),(R Z5450 u87 87),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3019 63),(R Z5866 u120 120),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3747,(R Z6639 u110 110),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z159,(R Z4064 u87 87),(R Z6841 u68 68),Z159⟩,⟨Z1366,(R Z4954 u87 87),Z1366,Z1366⟩,⟨Z2278,(R Z5549 u90 90),Z2278,Z2278⟩,⟨(R u63 Z3233 63),(R (R Z6088 u70 70) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4384 u90 90),(R (R Z7115 u92 92) u116 116),(R u65 Z452 65)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5042,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2511 49),Z5681,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R Z6310 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z631 15),Z4692,Z7626,(R u15 Z631 15)⟩,⟨Z1901,Z5156,Z1901,Z1901⟩,⟨(R u63 Z2820 63),Z5788,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3641,(R (R Z6524 u94 94) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4824 u72 72) u90 90),(R (R Z7725 u94 94) u118 118),(R u15 Z760 15)⟩,⟨(R Z2105 u42 42),(R Z5468 u87 87),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z5955 u68 68) u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3793,(R Z6673 u110 110),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4113,(R (R Z6875 u68 68) u116 116),(R (R Z244 u70 70) u85 85)⟩,⟨Z1447,(R Z4971 u90 90),Z1447,Z1447⟩,⟨Z2304,(R (R Z5574 u90 90) u120 120),Z2304,Z2304⟩,⟨(R u127 Z3254 127),Z6130,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4419 u90 90),(R Z7155 u116 116),(R u106 Z492 106)⟩,⟨Z1800,(R (R Z5091 u87 87) u96 96),Z1800,Z1800⟩,⟨(R u49 Z2543 49),(R (R Z5720 u38 38) u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,(R (R Z6342 u85 85) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z678,(R (R Z4737 u72 72) u90 90),(R Z7647 u92 92),Z678⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z5183,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z2912,(R Z5812 u38 38),Z2912,Z2912⟩,⟨Z3683,(R Z6563 u118 118),Z3683,Z3683⟩⟩,⟨⟨Z934,(R (R Z4858 u72 72) u96 96),(R Z7760 u116 116),Z934⟩,⟨(R u106 Z2176 106),(R Z5486 u87 87),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3109,(R Z5992 u68 68),Z3109,Z3109⟩,⟨Z3831,(R (R Z6696 u110 110) u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R Z6747 u68 68),(R u65 Z27 65)⟩,⟨Z1273,(R Z4881 u72 72),(R Z7831 u116 116),Z1273⟩,⟨Z2237,(R (R Z5512 u38 38) u90 90),Z2237,Z2237⟩,⟨(R u127 Z3162 127),(R Z6030 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z354,Z4188,(R (R Z6987 u70 70) u94 94),Z354⟩,⟨Z1512,(R (R Z5003 u38 38) u96 96),Z1512,Z1512⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5607 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3296 127),Z6167,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4545 u96 96),(R (R (R Z7349 u83 83) u94 94) u110 110),(R u79 Z557 79)⟩,⟨Z1831,(R Z5113 u90 90),Z1831,Z1831⟩,⟨Z2661,(R (R Z5751 u96 96) u120 120),Z2661,Z2661⟩,⟨Z3540,(R (R Z6452 u92 92) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z727 15),(R Z4762 u72 72),(R (R (R Z7682 u92 92) u110 110) u116 116),(R u15 Z727 15)⟩,⟨Z2030,(R (R Z5430 u87 87) u90 90),Z2030,Z2030⟩,⟨Z2980,(R Z5854 u120 120),Z2980,Z2980⟩,⟨Z3726,Z6612,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3996 u72 72) u90 90),(R (R Z6828 u68 68) u92 92),(R u1 Z101 1)⟩,⟨Z1307,(R Z4907 u90 90),Z1307,Z1307⟩,⟨(R Z2264 u42 42),(R (R Z5536 u90 90) u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3198,(R Z6062 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4359 u87 87) u120 120),(R (R Z7033 u70 70) u110 110),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5023 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R Z5653 u96 96),Z2478,Z2478⟩,⟨Z3355,(R Z6268 u83 83),Z3355,Z3355⟩⟩,⟨⟨Z595,Z4587,(R (R Z7576 u92 92) u118 118),Z595⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5142 u96 96),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z5776 u120 120),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3614,(R (R Z6488 u92 92) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4811 u72 72) u87 87),(R (R Z7709 u94 94) u116 116),(R u79 Z747 79)⟩,⟨Z2067,(R (R Z5454 u87 87) u96 96),Z2067,Z2067⟩,⟨(R u63 Z3030 63),(R Z5870 u120 120),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3759,(R Z6648 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4077 u96 96),(R Z6848 u68 68),(R Z166 u20 20)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4958 u87 87),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u106 Z2282 106),(R (R Z5554 u38 38) u90 90),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u63 Z3238 63),(R (R Z6094 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z465,(R Z4391 u90 90),(R Z7119 u94 94),Z465⟩,⟨Z1770,Z5046,Z1770,Z1770⟩,⟨(R u49 Z2520 49),Z5701,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3413,(R Z6319 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z643,Z4704,(R (R Z7633 u92 92) u94 94),Z643⟩,⟨Z1912,(R Z5161 u38 38),Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R (R Z5793 u38 38) u120 120),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3647,Z6535,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z764 15),(R Z4834 u72 72),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u15 Z764 15)⟩,⟨(R u106 Z2112 106),(R Z5472 u87 87),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3080,(R Z5960 u68 68),Z3080,Z3080⟩,⟨Z3799,(R Z6679 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4133 u90 90),(R (R Z6890 u70 70) u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1464,(R (R Z4976 u90 90) u120 120),Z1464,Z1464⟩,⟨Z2316,(R (R Z5578 u90 90) u120 120),Z2316,Z2316⟩,⟨(R u127 Z3258 127),Z6136,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4432,(R Z7169 u110 110),(R u15 Z513 15)⟩,⟨Z1814,(R Z5096 u87 87),Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R (R Z5724 u38 38) u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,(R Z6404 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z688,(R Z4741 u72 72),(R (R Z7657 u92 92) u116 116),Z688⟩,⟨Z1989,Z5188,Z1989,Z1989⟩,⟨(R u49 Z2927 49),(R Z5816 u38 38),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3689,Z6568,Z3689,Z3689⟩⟩,⟨⟨Z943,(R Z4863 u72 72),(R Z7768 u118 118),Z943⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5496 u87 87) u120 120),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6006 u68 68),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,⟨Z3847,(R (R Z6703 u116 116) u118 118),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3882,(R (R Z6806 u68 68) u92 92),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4892 u72 72),(R (R Z7846 u116 116) u118 118),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2242,(R Z5520 u90 90),Z2242,Z2242⟩,⟨(R u127 Z3166 127),(R (R Z6040 u70 70) u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4325 u87 87) u96 96),(R Z7016 u70 70),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5008 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5616,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R Z6242 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z573,(R Z4551 u96 96),(R Z7355 u83 83),Z573⟩,⟨Z1835,(R Z5118 u38 38),Z1835,Z1835⟩,⟨(R Z2672 u20 20),(R Z5756 u38 38),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3563,(R Z6464 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z732 15),(R Z4766 u72 72),(R (R Z7687 u92 92) u118 118),(R u15 Z732 15)⟩,⟨Z2038,(R (R Z5440 u87 87) u120 120),Z2038,Z2038⟩,⟨(R Z2989 u42 42),Z5858,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3733,(R Z6620 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u72 72),(R (R Z6832 u68 68) u94 94),(R u65 Z127 65)⟩,⟨Z1341,(R Z4912 u38 38),Z1341,Z1341⟩,⟨(R u106 Z2270 106),(R (R Z5540 u90 90) u96 96),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3203,(R Z6071 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z429,(R Z4365 u87 87),(R (R Z7070 u85 85) u92 92),Z429⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5027 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2500,(R (R Z5660 u96 96) u120 120),Z2500,Z2500⟩,⟨Z3373,(R (R Z6284 u83 83) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4628,(R (R Z7584 u94 94) u110 110),(R (R Z615 u68 68) u92 92)⟩,⟨Z1885,(R Z5146 u96 96),Z1885,Z1885⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5780 u120 120),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3618,(R Z6495 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z7715 u94 94) u116 116),(R u79 Z751 79)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5459 u87 87) u96 96),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3045 127),(R Z5890 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3763,(R Z6659 u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4085 u38 38),(R (R Z6852 u68 68) u110 110),(R u1 Z200 1)⟩,⟨Z1400,(R (R Z4963 u87 87) u120 120),Z1400,Z1400⟩,⟨Z2286,(R (R Z5558 u38 38) u90 90),Z2286,Z2286⟩,⟨(R u63 Z3244 63),(R Z6099 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z476,(R Z4405 u90 90),(R Z7123 u94 94),Z476⟩,⟨Z1787,(R Z5051 u120 120),Z1787,Z1787⟩,⟨(R u113 Z2530 113),(R Z5711 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R Z6328 u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z648 79),Z4720,(R (R Z7637 u92 92) u94 94),(R u79 Z648 79)⟩,⟨Z1920,Z5166,Z1920,Z1920⟩,⟨Z2865,(R (R Z5804 u38 38) u120 120),Z2865,Z2865⟩,⟨Z3661,Z6546,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z768 15),(R Z4843 u72 72),Z7736,(R u15 Z768 15)⟩,⟨Z2121,(R (R Z5477 u38 38) u87 87),Z2121,Z2121⟩,⟨Z3087,(R (R Z5972 u68 68) u85 85),Z3087,Z3087⟩,⟨Z3814,(R Z6683 u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4145 u96 96),(R (R (R Z6921 u70 70) u83 83) u94 94),(R u15 Z302 15)⟩,⟨Z1471,Z4981,Z1471,Z1471⟩,⟨Z2339,(R Z5582 u90 90),Z2339,Z2339⟩,⟨(R u63 Z3265 63),Z6144,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4460 u120 120),(R (R Z7320 u83 83) u92 92),(R u15 Z524 15)⟩,⟨Z1819,(R Z5100 u87 87),Z1819,Z1819⟩,⟨(R u49 Z2597 49),(R Z5730 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z6420,Z3498,Z3498⟩⟩,⟨⟨Z692,(R Z4746 u72 72),(R Z7666 u92 92),Z692⟩,⟨Z2003,Z5192,Z2003,Z2003⟩,⟨(R u113 Z2940 113),Z5826,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3696,Z6584,Z3696,Z3696⟩⟩,⟨⟨Z1141,(R Z4867 u72 72),(R Z7788 u116 116),Z1141⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5500 u87 87) u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3125 63),(R Z6012 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3860,(R Z6708 u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R (R (R Z6720 u68 68) u70 70) u94 94),(R u1 Z8 1)⟩,⟨Z1236,(R (R (R Z4873 u38 38) u72 72) u120 120),(R Z7820 u116 116),Z1236⟩,⟨Z2210,(R Z5505 u87 87),Z2210,Z2210⟩,⟨(R u63 Z3137 63),(R (R Z6020 u68 68) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4168,(R (R Z6975 u70 70) u92 92),(R u15 Z315 15)⟩,⟨(R Z1499 u85 85),(R Z4988 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2345 u110 110),(R Z5587 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3270 63),Z6152,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4508,(R (R Z7338 u83 83) u92 92),(R u79 Z543 79)⟩,⟨Z1824,(R Z5105 u90 90),Z1824,Z1824⟩,⟨(R u113 Z2634 113),(R Z5743 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z6436 u110 110),Z3517,Z3517⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4753 u72 72) u87 87),(R Z7672 u92 92),(R (R Z718 u70 70) u94 94)⟩,⟨Z2016,(R (R (R Z5422 u38 38) u87 87) u90 90),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z5831,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3716,(R Z6595 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3898,(R (R Z6821 u68 68) u92 92),(R u1 Z42 1)⟩,⟨Z1292,(R (R Z4898 u72 72) u120 120),Z1292,Z1292⟩,⟨Z2251,(R Z5528 u90 90),Z2251,Z2251⟩,⟨Z3185,(R Z6051 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4333 u38 38) u87 87),(R Z7021 u70 70),(R Z379 u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5015,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R (R Z6250 u83 83) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z585,Z4572,(R (R Z7433 u85 85) u92 92),Z585⟩,⟨Z1845,Z5130,Z1845,Z1845⟩,⟨(R u49 Z2707 49),Z5762,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3581,(R Z6475 u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4803 u72 72) u87 87),(R (R Z7694 u94 94) u116 116),(R u15 Z739 15)⟩,⟨Z2049,(R Z5446 u87 87),Z2049,Z2049⟩,⟨(R u106 Z3003 106),(R Z5863 u120 120),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3742,Z6631,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z150,Z4049,(R (R (R Z6837 u68 68) u94 94) u118 118),Z150⟩,⟨Z1355,Z4919,Z1355,Z1355⟩,⟨Z2275,(R Z5546 u90 90),Z2275,Z2275⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6083 u70 70),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4380 u90 90) u96 96),(R Z7109 u92 92),(R u65 Z446 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5033 u120 120),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2505,(R Z5676 u38 38),Z2505,Z2505⟩,⟨Z3392,(R (R Z6302 u85 85) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z621 15),Z4680,Z7611,(R u15 Z621 15)⟩,⟨Z1897,Z5153,Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z5785,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3635,(R (R Z6520 u94 94) u110 110),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4821 u72 72) u90 90),(R (R Z7720 u94 94) u116 116),(R u79 Z757 79)⟩,⟨Z2099,(R (R Z5464 u38 38) u87 87),Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R Z5942 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3771,(R Z6668 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4104,(R (R Z6866 u68 68) u116 116),(R u1 Z213 1)⟩,⟨Z1410,(R (R Z4968 u90 90) u96 96),Z1410,Z1410⟩,⟨Z2300,(R Z5564 u90 90),Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z6120,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4415 u90 90),Z7130,(R Z484 u42 42)⟩,⟨Z1797,Z5056,Z1797,Z1797⟩,⟨(R u113 Z2537 113),(R Z5716 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,(R (R Z6336 u85 85) u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z660 79),Z4732,(R (R Z7642 u92 92) u94 94),(R u79 Z660 79)⟩,⟨(R (R Z1972 u70 70) u110 110),Z5179,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R Z2883 u24 24),(R Z5809 u38 38),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3670,(R Z6556 u110 110),Z3670,Z3670⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4855 u72 72) u96 96),(R Z7751 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2170 106),(R Z5483 u87 87),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3095,(R (R Z5986 u68 68) u94 94),Z3095,Z3095⟩,⟨Z3828,(R (R Z6691 u110 110) u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R (R Z6737 u68 68) u94 94),(R u1 Z18 1)⟩,⟨Z1254,(R Z4878 u72 72),(R (R Z7828 u110 110) u118 118),Z1254⟩,⟨Z2217,(R Z5509 u90 90),Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R Z6026 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4181,(R (R Z6981 u70 70) u92 92),(R u79 Z341 79)⟩,⟨Z1506,Z5000,Z1506,Z1506⟩,⟨Z2358,(R Z5604 u96 96),Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R Z6160 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4517 u38 38) u96 96),(R (R Z7346 u83 83) u94 94),(R u79 Z551 79)⟩,⟨Z1828,(R Z5110 u90 90),Z1828,Z1828⟩,⟨Z2655,(R Z5748 u96 96),Z2655,Z2655⟩,⟨Z3536,Z6447,Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R Z4758 u72 72),(R (R Z7679 u92 92) u116 116),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z2027,(R (R Z5427 u87 87) u90 90),Z2027,Z2027⟩,⟨Z2969,(R Z5835 u120 120),Z2969,Z2969⟩,⟨Z3722,Z6607,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3975 u72 72),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u1 Z91 1)⟩,⟨Z1300,(R (R Z4902 u72 72) u120 120),Z1300,Z1300⟩,⟨Z2261,(R (R Z5532 u90 90) u96 96),Z2261,Z2261⟩,⟨Z3195,(R (R Z6056 u70 70) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R Z4355 u87 87),(R Z7030 u70 70),(R u1 Z414 1)⟩,⟨(R Z1631 u24 24),Z5019,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2465,Z5648,Z2465,Z2465⟩,⟨Z3351,(R Z6256 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z589,(R Z4580 u120 120),(R (R Z7567 u92 92) u94 94),Z589⟩,⟨(R Z1865 u116 116),Z5137,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u49 Z2718 49),Z5767,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3595,(R (R Z6483 u92 92) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4808 u72 72) u87 87),(R (R Z7701 u94 94) u110 110),(R u79 Z744 79)⟩,⟨Z2057,(R (R Z5451 u87 87) u120 120),Z2057,Z2057⟩,⟨(R u63 Z3023 63),(R Z5867 u120 120),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3749,(R Z6640 u110 110),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4068 u90 90),(R Z6843 u68 68),(R Z162 u20 20)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z4955 u87 87) u96 96),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u106 Z2279 106),(R Z5550 u90 90),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u63 Z3234 63),(R (R Z6090 u70 70) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R (R Z4385 u38 38) u90 90),(R (R Z7116 u92 92) u118 118),Z459⟩,⟨(R u106 Z1749 106),Z5043,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2514 49),Z5683,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R Z6311 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z632 15),Z4696,(R Z7629 u110 110),(R u15 Z632 15)⟩,⟨Z1905,(R Z5157 u38 38),Z1905,Z1905⟩,⟨(R u63 Z2824 63),(R Z5790 u38 38),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3642,(R (R Z6526 u94 94) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4825 u72 72) u90 90),(R Z7726 u94 94),(R u15 Z761 15)⟩,⟨(R Z2107 u42 42),(R Z5469 u87 87),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R (R Z5956 u68 68) u70 70),Z3071,Z3071⟩,⟨Z3794,(R Z6674 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z249,Z4115,(R (R (R Z6878 u68 68) u110 110) u116 116),Z249⟩,⟨Z1452,(R Z4973 u90 90),Z1452,Z1452⟩,⟨Z2312,(R Z5575 u90 90),Z2312,Z2312⟩,⟨(R u127 Z3255 127),Z6131,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4420 u90 90),(R Z7163 u110 110),(R u106 Z498 106)⟩,⟨Z1808,(R Z5092 u87 87),Z1808,Z1808⟩,⟨(R u49 Z2544 49),(R (R Z5721 u38 38) u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R (R Z6344 u85 85) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z680,(R Z4738 u72 72),(R (R Z7649 u92 92) u116 116),Z680⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R Z5184 u120 120),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨(R u49 Z2917 49),(R Z5813 u38 38),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3684,(R Z6564 u118 118),Z3684,Z3684⟩⟩,⟨⟨Z935,(R (R Z4859 u38 38) u72 72),(R (R Z7763 u110 110) u116 116),Z935⟩,⟨(R u106 Z2177 106),(R Z5487 u87 87),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3118 u116 116),(R Z5995 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨Z3832,(R Z6699 u110 110),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R (R (R Z6768 u68 68) u83 83) u94 94),(R u65 Z28 65)⟩,⟨Z1277,(R Z4882 u72 72),(R Z7832 u118 118),Z1277⟩,⟨Z2238,(R Z5517 u90 90),Z2238,Z2238⟩,⟨(R u127 Z3163 127),(R Z6031 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z357,(R (R Z4316 u87 87) u90 90),(R (R (R Z6988 u70 70) u94 94) u110 110),Z357⟩,⟨Z1513,(R Z5004 u96 96),Z1513,Z1513⟩,⟨(R Z2372 u38 38),Z5613,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6168,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z565,(R Z4547 u96 96),(R (R (R Z7350 u83 83) u94 94) u116 116),Z565⟩,⟨Z1832,(R Z5114 u90 90),Z1832,Z1832⟩,⟨Z2664,(R Z5752 u96 96),Z2664,Z2664⟩,⟨Z3542,(R Z6454 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),(R Z4763 u72 72),(R (R (R Z7683 u92 92) u110 110) u118 118),(R u15 Z728 15)⟩,⟨Z2035,(R (R Z5432 u87 87) u96 96),Z2035,Z2035⟩,⟨(R Z2986 u42 42),Z5855,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3727,(R Z6615 u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4000 u72 72),(R (R Z6829 u68 68) u94 94),(R u1 Z102 1)⟩,⟨(R Z1309 u18 18),Z4908,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2266 u42 42),(R (R Z5537 u90 90) u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3199,(R Z6063 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z423 1),(R Z4361 u87 87),(R (R Z7035 u70 70) u116 116),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5024 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2479,(R (R Z5654 u38 38) u96 96),Z2479,Z2479⟩,⟨Z3357,(R Z6272 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4588,(R Z7577 u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z5143 u96 96),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2755,Z5777,Z2755,Z2755⟩,⟨Z3615,(R Z6491 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4812 u72 72) u87 87),(R Z7712 u94 94),(R u79 Z748 79)⟩,⟨(R Z2078 u72 72),(R (R (R Z5455 u38 38) u87 87) u96 96),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u63 Z3031 63),Z5871,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3760,Z6651,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4079 u96 96),(R Z6849 u68 68),(R Z167 u20 20)⟩,⟨Z1395,(R Z4960 u87 87),Z1395,Z1395⟩,⟨(R u106 Z2283 106),(R (R Z5555 u38 38) u90 90),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u63 Z3239 63),(R (R Z6095 u70 70) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z470,(R Z4392 u90 90),(R Z7120 u94 94),Z470⟩,⟨Z1773,Z5047,Z1773,Z1773⟩,⟨(R u49 Z2521 49),Z5704,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3415,(R Z6320 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z645 79),Z4708,(R (R Z7634 u92 92) u94 94),(R u79 Z645 79)⟩,⟨Z1917,(R (R Z5162 u38 38) u120 120),Z1917,Z1917⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z5794 u38 38),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3649,Z6536,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4835 u72 72) u120 120),(R (R Z7731 u94 94) u116 116),(R u15 Z765 15)⟩,⟨(R u106 Z2113 106),(R (R Z5473 u38 38) u87 87),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3082,(R (R Z5966 u68 68) u83 83),Z3082,Z3082⟩,⟨Z3810,(R Z6680 u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z4135 u90 90),(R Z6894 u70 70),(R (R Z271 u22 22) u38 38)⟩,⟨Z1465,(R Z4977 u90 90),Z1465,Z1465⟩,⟨Z2318,(R Z5579 u90 90),Z2318,Z2318⟩,⟨(R u127 Z3259 127),Z6139,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4448,(R Z7171 u116 116),(R u15 Z517 15)⟩,⟨Z1815,(R Z5097 u87 87),Z1815,Z1815⟩,⟨Z2594,(R Z5726 u96 96),Z2594,Z2594⟩,⟨Z3463,(R Z6408 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z689,(R (R Z4742 u38 38) u72 72),(R Z7659 u92 92),Z689⟩,⟨Z1990,Z5189,Z1990,Z1990⟩,⟨(R u49 Z2929 49),Z5823,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3690,Z6572,Z3690,Z3690⟩⟩,⟨⟨Z1038,(R Z4864 u72 72),(R Z7773 u116 116),Z1038⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5497 u87 87),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6007 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,⟨Z3848,(R (R Z6704 u116 116) u118 118),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R Z6817 u68 68),(R u1 Z36 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4893 u72 72),(R Z7847 u116 116),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2247,(R (R Z5521 u90 90) u96 96),Z2247,Z2247⟩,⟨Z3175,(R (R Z6042 u70 70) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z375,(R (R Z4327 u87 87) u96 96),(R Z7017 u70 70),Z375⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5009 u96 96) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5619 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6244 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z574,(R Z4553 u38 38),(R Z7422 u85 85),Z574⟩,⟨Z1836,Z5126,Z1836,Z1836⟩,⟨(R Z2673 u20 20),(R Z5757 u38 38),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3566,(R Z6468 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z734 15),(R Z4767 u72 72),(R Z7688 u94 94),(R u15 Z734 15)⟩,⟨Z2039,(R Z5441 u87 87),Z2039,Z2039⟩,⟨(R Z2990 u42 42),Z5859,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3735,(R Z6623 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4036 u72 72),(R (R Z6833 u68 68) u94 94),(R u65 Z129 65)⟩,⟨Z1343,Z4915,Z1343,Z1343⟩,⟨(R u106 Z2271 106),(R (R Z5541 u90 90) u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6075 u70 70),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4372 u90 90),(R Z7081 u85 85),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5028 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u110 110),(R Z5661 u96 96),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3375,(R (R Z6286 u83 83) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4636,(R (R Z7586 u94 94) u118 118),(R (R Z616 u68 68) u92 92)⟩,⟨(R Z1892 u38 38),(R Z5147 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5781,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3619,(R Z6507 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4816 u72 72) u90 90),(R (R Z7716 u94 94) u118 118),(R u79 Z752 79)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5460 u87 87) u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u127 Z3049 127),Z5914,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3764,(R Z6660 u110 110),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4087 u38 38),(R (R Z6853 u68 68) u116 116),(R u1 Z201 1)⟩,⟨Z1401,(R Z4964 u87 87),Z1401,Z1401⟩,⟨Z2287,(R Z5560 u90 90),Z2287,Z2287⟩,⟨(R u63 Z3247 63),(R Z6106 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z480,(R Z4407 u90 90),(R (R Z7124 u94 94) u110 110),Z480⟩,⟨Z1788,Z5052,Z1788,Z1788⟩,⟨(R u113 Z2531 113),(R Z5712 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R Z6329 u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z656 79),(R Z4723 u120 120),(R (R Z7638 u92 92) u94 94),(R u79 Z656 79)⟩,⟨Z1922,Z5167,Z1922,Z1922⟩,⟨Z2870,(R Z5805 u38 38),Z2870,Z2870⟩,⟨Z3663,Z6548,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z785 79),(R Z4848 u72 72),(R Z7738 u116 116),(R u79 Z785 79)⟩,⟨Z2135,(R (R (R Z5478 u38 38) u87 87) u120 120),Z2135,Z2135⟩,⟨Z3091,(R Z5978 u68 68),Z3091,Z3091⟩,⟨Z3816,(R Z6684 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4147 u96 96),(R (R Z6925 u70 70) u83 83),(R u15 Z305 15)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4982 u38 38),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2341,(R Z5583 u90 90),Z2341,Z2341⟩,⟨(R u63 Z3266 63),Z6147,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4464,(R (R Z7321 u83 83) u94 94),(R u15 Z525 15)⟩,⟨Z1820,(R Z5101 u87 87),Z1820,Z1820⟩,⟨(R u49 Z2598 49),(R Z5738 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z6424,Z3500,Z3500⟩⟩,⟨⟨Z694,(R Z4747 u72 72),(R Z7667 u92 92),Z694⟩,⟨Z2004,(R (R Z5418 u87 87) u90 90),Z2004,Z2004⟩,⟨(R u113 Z2943 113),Z5827,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3697,(R Z6587 u110 110),Z3697,Z3697⟩⟩,⟨⟨(R Z1151 u24 24),(R (R Z4868 u38 38) u72 72),Z7790,(R Z1151 u24 24)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5501 u87 87),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3126 63),(R (R Z6015 u68 68) u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3861,(R Z6711 u118 118),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35938 ok35938)
