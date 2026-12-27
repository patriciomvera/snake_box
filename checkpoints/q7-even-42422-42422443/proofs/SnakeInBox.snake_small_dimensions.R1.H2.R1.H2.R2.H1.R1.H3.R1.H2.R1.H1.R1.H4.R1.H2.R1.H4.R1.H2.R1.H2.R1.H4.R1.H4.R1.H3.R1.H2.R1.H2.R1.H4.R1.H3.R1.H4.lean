import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s36062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1099000919121363032) (lf 57349)) (node (lf 516111) (lf 107212853329948) (lf 129756868477016) (lf 516111)) (node (lf 16979959965) (lf 6346436649659320827928) (lf 16979959965) (lf 16979959965)) (node (lf 16443613413) (lf 9298122889031309770816) (lf 16443613413) (lf 16443613413))) (node (node (lf 22541666230281) (lf 3309875) (lf 9002983960264349253640) (lf 22541666230281)) (node (lf 127005875314855) (lf 1116987276527599660) (lf 9003002018643323879512) (lf 127005875314855)) (node (lf 58829174300683) (lf 756690504540028956) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484269) (lf 882810539720867852) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422724115) (lf 3162467) (lf 7231952420594004721684) (lf 3422724115)) (node (lf 1433647) (lf 105560632983587) (lf 1433647) (lf 1433647)) (node (lf 7852466245) (lf 819747496393097256) (lf 7852466245) (lf 7852466245)) (node (lf 16712130775) (lf 12819152934) (lf 16712130775) (lf 16712130775))) (node (node (lf 84122774184073) (lf 107214061027344) (lf 118758396592166) (lf 84122774184073)) (node (lf 35737953558553) (lf 819747494782369808) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 963864884700430380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 990893079467360312) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335435) (lf 3195149) (lf 7453115184498247565320) (lf 1335435)) (node (lf 2214830105) (lf 819747502097350696) (lf 7969876246530466807864) (lf 2214830105)) (node (lf 17248559289) (lf 7895981166252251250712) (lf 17248559289) (lf 17248559289)) (node (lf 16040911047) (lf 138546787385422) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3440961) (lf 7231862344203410636812) (lf 2885787659)) (node (lf 57728185999397) (lf 963865988708352046) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832722061) (lf 9297933718055750565916) (lf 14832722061) (lf 14832722061)) (node (lf 1657386792662171752) (lf 1004393986301149204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944596496403) (lf 3285391) (lf 8707836061681529323540) (lf 15944596496403)) (node (lf 63225878437907) (lf 10939662414) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426781003847) (lf 9298023796645367906344) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943320) (lf 1004418177033715754) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7969822190145161576584) (lf 7516479504) (lf 115460130095146) (lf 7969822190145161576584)) (node (lf 106115288719529) (lf 1135001672419213328) (lf 106115288719529) (lf 106115288719529)) (node (lf 138553297944732) (lf 9297996778346138517550) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527069) (lf 990899676537126980) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 7969732104954111623176) (lf 9463472261)) (node (lf 319523) (lf 107213658914856) (lf 7453376426261984362564) (lf 319523)) (node (lf 56630687948871) (lf 819738702581776408) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 860280996443275272) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944059559947) (lf 3162443) (lf 8117396131735627300876) (lf 15944059559947)) (node (lf 1044936279962452104) (lf 878307492667850806) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12322920488879339913230) (lf 8043645193033766928412) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 972882532805312532) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 3539321) (lf 120957285662756) (lf 1677910023)) (node (lf 16443138213) (lf 119859854573658) (lf 16443138213) (lf 16443138213)) (node (lf 6510288983) (lf 7084333445201925619756) (lf 6510288983) (lf 6510288983)) (node (lf 136905641107641) (lf 13556768842) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 878304192119652376) (lf 120958225186866) (lf 1286173)) (node (lf 9150449853405433495704) (lf 105558351282192) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 106994141370981130044981282) (lf 9298276001523035996206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 1044943972181205062) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 129751499767816) (lf 9597689991)) (node (lf 11611185285) (lf 878307491996762156) (lf 8707908145663846449220) (lf 11611185285)) (node (lf 14564253833) (lf 963853889584152600) (lf 14564253833) (lf 14564253833)) (node (lf 16040943787) (lf 990866691188293640) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3490135) (lf 7748380189865518874644) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 107214866743354) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 6862963506918730334248) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 882795693293994020) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253401) (lf 92369916026920) (lf 9002893903664964468772) (lf 1253401)) (node (lf 30239992635415) (lf 819738698689216528) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 837764095133827116) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 15839518828) (lf 8255332411) (lf 8255332411))) (node (node (lf 121506840682645) (lf 1116999920173121560) (lf 129755526299716) (lf 121506840682645)) (node (lf 16980123835) (lf 7516979216) (lf 16980123835) (lf 16980123835)) (node (lf 8929278100447367282850) (lf 864793390553235514) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 972892981051457618) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155659) (lf 3260675) (lf 1062970465587028060) (lf 155659)) (node (lf 1319063) (lf 89620667432988) (lf 134155183489116) (lf 1319063)) (node (lf 516155) (lf 7084306412609045069848) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 9298140903429819285568) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740061028098481635332) (lf 3506487) (lf 9003074032256896827400) (lf 9740061028098481635332)) (node (lf 8486322024707362447522) (lf 1135001672419401772) (lf 9003074085033454960744) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 9150341751067296202780) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 1004411577950584844) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570453523) (lf 3309923) (lf 9002839851673342902292) (lf 5570453523)) (node (lf 11142328850567594819598) (lf 1116998268757737507) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241689621) (lf 9297978760649094119464) (lf 6241689621) (lf 6241689621)) (node (lf 16577781975) (lf 1004411579695415334) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954912905) (lf 107214866432016) (lf 7969822193439333613606) (lf 88520954912905)) (node (lf 66524279136281) (lf 92365419511824) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 94565516967980) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 891820484734795844) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 81372987424776) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 864783498371137576) (lf 9002893914660080746552) (lf 2214797329)) (node (lf 581699) (lf 9150359763266782461976) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1135024762163822678) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3547567) (lf 97865930522636) (lf 5033517067)) (node (lf 92919941079177) (lf 95668451147822) (lf 92919941079177) (lf 92919941079177)) (node (lf 1941725) (lf 7895990175650529263644) (lf 1941725) (lf 1941725)) (node (lf 1990771) (lf 860288693830090772) (lf 1990771) (lf 1990771))) (node (node (lf 1677893637) (lf 3457393) (lf 91270471270436) (lf 1677893637)) (node (lf 12550856883) (lf 138551552344142) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 963862685677174824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 12819251250) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 136352529055760) (lf 129753781469226) (lf 3959660571)) (node (lf 136901614297257) (lf 95663954444304) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 864786793483468846) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 1062957277017636932) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 91268592222216) (lf 10000375941)) (node (lf 1368227) (lf 783720896249823267) (lf 8707755023276515573828) (lf 1368227)) (node (lf 12027736550504384708614) (lf 837753100017549336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016041) (lf 882810539452432392) (lf 16712016041) (lf 16712016041))) (node (node (lf 9887652997286160605194) (lf 3293515) (lf 7748515293456293724172) (lf 9887652997286160605194)) (node (lf 32438747488267) (lf 981891933365026870) (lf 32438747488267) (lf 32438747488267)) (node (lf 7718232147) (lf 9298023790048298139676) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 1044940126843371540) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 3391869) (lf 7305712384087305895972) (lf 5838659603)) (node (lf 2007225) (lf 13087146080) (lf 2007225) (lf 2007225)) (node (lf 53332287348761) (lf 9150368781461153497132) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302812360920) (lf 14496235583) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127537679366701088780) (lf 878307490654584856) (lf 115461069619256) (lf 85837127537679366701088780)) (node (lf 67623924883483) (lf 105560632983568) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 864791191529979958) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 945866978798223434) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 8560117987306438590472) (lf 11208351879)) (node (lf 30239724216359) (lf 963877534184423468) (lf 9002956972751445442630) (lf 30239724216359)) (node (lf 1613961) (lf 981868288093667352) (lf 1613961) (lf 1613961)) (node (lf 1941613) (lf 1062924286098661384) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3342681) (lf 101165002326036) (lf 11745222795)) (node (lf 59926403964941) (lf 1135009371618508858) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973368901) (lf 8043555127638289121320) (lf 5973368901) (lf 5973368901)) (node (lf 1135043461982863588) (lf 1004411579561197604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 31337759285257) (lf 117660831105059) (lf 9002956954059747770404) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 83569326358544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 864785691690139692) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 882803389875388466) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 774708756574732316) (lf 129755660517446) (lf 121506572181645)) (node (lf 12550774941) (lf 138546787516432) (lf 12550774941) (lf 12550774941)) (node (lf 7047258181) (lf 9298122885732774887482) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 1004423677276291154) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1062977062656868447) (lf 1204357)) (node (lf 1269911) (lf 1116999920441557020) (lf 7748515314347014651954) (lf 1269911)) (node (lf 1564859) (lf 756688307798474776) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1116998268758130752) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342520455) (lf 3326265) (lf 7231790286609372577804) (lf 11342520455)) (node (lf 1384489) (lf 837765199141748782) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 6862963500321660567580) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927727) (lf 972854491702034444) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 3228009) (lf 8560172037099036901396) (lf 14161191059)) (node (lf 131403384971407) (lf 1135012667535654947) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544200349672228290580) (lf 9150422822457658785832) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 66528440393785) (lf 1062972118746890278) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 119307280490633) (lf 107215269134352) (lf 7748515307749944885286) (lf 119307280490633)) (node (lf 66524279021593) (lf 783720896249823248) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389402717) (lf 1135001672419770412) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 1004413780731969604) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483101701) (lf 3490065) (lf 8707529810309797806088) (lf 2483101701)) (node (lf 6509830161) (lf 963877533915988008) (lf 8117513249515194957880) (lf 6509830161)) (node (lf 1630403) (lf 783709904489005080) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 138546787516512) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3293509) (lf 118756651761676) (lf 13624254603)) (node (lf 101716168319113) (lf 95665028358190) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832672909) (lf 9297942725255005323292) (lf 14832672909) (lf 14832672909)) (node (lf 7986896979) (lf 891817739512496148) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312403) (lf 3277173) (lf 8707610890496253411364) (lf 10537312403)) (node (lf 133602945163411) (lf 117658683834454) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415303) (lf 9298140890235679752232) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 13153894463) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644171) (lf 878294296514854936) (lf 8117396148228301717546) (lf 3959644171)) (node (lf 16711688377) (lf 864791188308672528) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738600517664) (lf 95665028448302) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056863) (lf 1099000917779185732) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 9002758780282980319240) (lf 13221798021)) (node (lf 10773096719422698307588) (lf 819749694678155308) (lf 8560235113882099269700) (lf 10773096719422698307588)) (node (lf 1630405) (lf 8043645190834743672856) (lf 1630405) (lf 1630405)) (node (lf 7315742795) (lf 891787499385962504) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 3490127) (lf 6789140490831622602772) (lf 11610988683)) (node (lf 102816082665643) (lf 1135014320695902262) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227757748243) (lf 981870488190664732) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867109) (lf 1062972117538930708) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282175639) (lf 3539325) (lf 8560118002699601379364) (lf 12282175639)) (node (lf 1351829) (lf 138551552344160) (lf 1351829) (lf 1351829)) (node (lf 8120901657) (lf 7896026213243641315372) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302006923448) (lf 14764703807) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164982626875768844) (lf 981891931351760920) (lf 129754720993336) (lf 10478164982626875768844)) (node (lf 94905178124557991190806554) (lf 6443089936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892547) (lf 963870382258569270) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 990902981514461258) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 7969876220142187741192) (lf 13356032135)) (node (lf 56628540203047) (lf 94568939520044) (lf 9002956974950468698186) (lf 56628540203047)) (node (lf 1908953) (lf 1134990677303361560) (lf 1908953) (lf 1908953)) (node (lf 13429734148749317144620) (lf 860268902083624972) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 18143082815497) (lf 3318163) (lf 115458653700116) (lf 18143082815497)) (node (lf 130303739125925) (lf 105558351306816) (lf 130303739125925) (lf 130303739125925)) (node (lf 7852499027) (lf 9297933724652820332584) (lf 7852499027) (lf 7852499027)) (node (lf 8121147479) (lf 972867685841567780) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092911641) (lf 107212852920336) (lf 9002983975657512042532) (lf 48932092911641)) (node (lf 135801968418983) (lf 756690501989793808) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 864785693971841068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 1062954527366152242) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 783715955829489692) (lf 127556905664586) (lf 270363)) (node (lf 1581213) (lf 6715317487938654404632) (lf 1581213) (lf 1581213)) (node (lf 7315693605) (lf 105559559356480) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 1098993765584617535) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 6051162634893771505672) (lf 1204359)) (node (lf 1564823) (lf 774711499381112872) (lf 8117513246216660074546) (lf 1564823)) (node (lf 1441187619047669792) (lf 6715389545532692463640) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040927463) (lf 117654187327566) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342651529) (lf 3522875) (lf 8117234002149041668108) (lf 11342651529)) (node (lf 31338833174537) (lf 864786790463569966) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663117) (lf 8043555121041219354652) (lf 1663117) (lf 1663117)) (node (lf 131407344877742) (lf 1062954524816015372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161240211) (lf 3244397) (lf 8117513229723985657876) (lf 14161240211)) (node (lf 1071961176664260750) (lf 117660831105102) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 8043645199630836695080) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 882810541734133802) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6789122479188201341064) (lf 119857706909712) (lf 97867943788586) (lf 6789122479188201341064)) (node (lf 12953526455) (lf 94563234840592) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 8043618181331607306286) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 972885284470063172) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 6789140484234552836104) (lf 4630618117)) (node (lf 12953329817) (lf 107213658783784) (lf 9003002001051137835064) (lf 12953329817)) (node (lf 1459221259480481796) (lf 6863008534118911098904) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 860264503768612872) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624369291) (lf 3227975) (lf 134149814779916) (lf 13624369291)) (node (lf 1044936279962468516) (lf 1135002774548742190) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 43435743043599) (lf 7084387479601361141788) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 909808494965243924) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 3424633) (lf 108862657576996) (lf 10537312389)) (node (lf 1466533) (lf 1135024766928781398) (lf 1466533) (lf 1466533)) (node (lf 9076798002144061571222) (lf 1116985074618597416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283609) (lf 13289119814) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698127515) (lf 878296495538143256) (lf 8117513241818613563434) (lf 14698127515)) (node (lf 106115288604825) (lf 1116992771199516688) (lf 106115288604825) (lf 106115288604825)) (node (lf 843877) (lf 1116988373153349678) (lf 843877) (lf 843877)) (node (lf 974959) (lf 1004421477447696454) (lf 974959) (lf 974959)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 107761266884616) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 878304193461829676) (lf 8707836088069808390212) (lf 10773348923200854310916)) (node (lf 1777863) (lf 9298023787849274884120) (lf 1777863) (lf 1777863)) (node (lf 16040960235) (lf 945860934235734024) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3359063) (lf 9002749779680795328532) (lf 1171471)) (node (lf 6862972516324592599178) (lf 107214866595898) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 1134992876326617116) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681444) (lf 12819136548) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 3441023) (lf 7969876235535350530084) (lf 12282159239)) (node (lf 1098979476094877844) (lf 1135043458626453624) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14564384921) (lf 9297978762848117375020) (lf 14564384921) (lf 14564384921)) (node (lf 8389615723) (lf 15570821224) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361549) (lf 89620399128600) (lf 115461874925636) (lf 10537361549)) (node (lf 9224227823600260169882) (lf 117655261069328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1116992771199991862) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 1062960575552520266) (lf 2023615) (lf 2023615)))) (node (node (node (lf 22541666164743) (lf 3522863) (lf 8117513223126915891208) (lf 22541666164743)) (node (lf 100617059377319) (lf 94568939651116) (lf 9002984000946279481426) (lf 100617059377319)) (node (lf 1044953874094915720) (lf 6346436651858344083484) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16980484331) (lf 860280996711710732) (lf 16980484331) (lf 16980484331))) (node (node (lf 1224996691971768328) (lf 3473761) (lf 129752305074196) (lf 1224996691971768328)) (node (lf 15906218149) (lf 981890282822516800) (lf 15906218149) (lf 15906218149)) (node (lf 7852417045) (lf 783718700582027304) (lf 7852417045) (lf 7852417045)) (node (lf 7986798647) (lf 1044940127917113380) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107210772) (lf 94568939094032) (lf 9003074047650059616292) (lf 84628054252200188107210772)) (node (lf 9076653869361651826838) (lf 85768349646864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 94564443078700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1004410481391730744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221207) (lf 864776894657355804) (lf 129756465823826) (lf 221207)) (node (lf 16980123805) (lf 702645111196188696) (lf 16980123805) (lf 16980123805)) (node (lf 15906709733) (lf 8043744292016778559552) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 990910671653404760) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 1044956072647655516) (lf 90117)) (node (lf 778255) (lf 963877533110681628) (lf 134154915053656) (lf 778255)) (node (lf 1135012671697289372) (lf 6420223625954293252120) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15906676933) (lf 981890278326222912) (lf 15906676933) (lf 15906676933))) (node (node (lf 79790579942186610048679940) (lf 3326259) (lf 9003001974662858768392) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 1116987273641484332) (lf 9003056061838852423768) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 7895963154052764991516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135037413930598572) (lf 882782499154460684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570207763) (lf 3195235) (lf 7748461254658811691028) (lf 5570207763)) (node (lf 11142112669538808283150) (lf 105564055928896) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5973254165) (lf 819747497601056808) (lf 5973254165) (lf 5973254165)) (node (lf 16712130743) (lf 14966636582) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462613) (lf 100066497314832) (lf 127554489745446) (lf 101715094462613)) (node (lf 66524816023607) (lf 837761893560287248) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 963864885774172204) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1062950674377728056) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3244301) (lf 7969624018563054534664) (lf 1597579)) (node (lf 2214830097) (lf 878301994170105896) (lf 8117450199120411656248) (lf 2214830097)) (node (lf 1153027620231119008) (lf 8043555118842196099096) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911015) (lf 136347495825486) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3473729) (lf 91268860657676) (lf 5033271307)) (node (lf 57727112224777) (lf 963877534318641198) (lf 57727112224777) (lf 57727112224777)) (node (lf 1810629) (lf 6862972507520915324956) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723052) (lf 12819005460) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1677893651) (lf 3375473) (lf 9002983966861419020308) (lf 1677893651)) (node (lf 11289668611578869858322) (lf 13087146062) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 65426780905495) (lf 92365419823144) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950943288) (lf 1004423674591936554) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7969822190145161560200) (lf 10939662352) (lf 118758665027626) (lf 7969822190145161560200)) (node (lf 106115288719513) (lf 819750793317302288) (lf 106115288719513) (lf 106115288719513)) (node (lf 794719) (lf 864786791201767470) (lf 794719) (lf 794719)) (node (lf 16980549869) (lf 1004423676336767044) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 8560027915313891016712) (lf 10000343173)) (node (lf 352291) (lf 1116985077504344104) (lf 7748524331441874059332) (lf 352291)) (node (lf 12027736550504854511682) (lf 9150404799263056248856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 12818907144) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944059559941) (lf 3195211) (lf 8707691942095406694412) (lf 15944059559941)) (node (lf 1400875) (lf 107214598160438) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 864776896805077020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315731) (lf 972858889748545556) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 3187075) (lf 127554355527716) (lf 3691192343)) (node (lf 16443138197) (lf 1117012567442522202) (lf 16443138197) (lf 16443138197)) (node (lf 8120901719) (lf 783720898397323308) (lf 8120901719) (lf 8120901719)) (node (lf 141303956185305) (lf 14966931530) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 864774695634100248) (lf 134152364916786) (lf 15944730714125)) (node (lf 1531963) (lf 963875879145439248) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 7084387493895012302902) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1062958370959122502) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 134149546344456) (lf 10134560903)) (node (lf 15369347237) (lf 94568939372588) (lf 9003056050843736145988) (lf 15369347237)) (node (lf 15637995657) (lf 963853890657894424) (lf 15637995657) (lf 15637995657)) (node (lf 16846250155) (lf 1004423672310235144) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154239499) (lf 3539287) (lf 93468420816916) (lf 3154239499)) (node (lf 1417261) (lf 102265521045562) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 7084324435803647606824) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980582645) (lf 1004410480049553444) (lf 16980582645) (lf 16980582645))) (node (node (lf 13745439023113) (lf 107214597963811) (lf 9002902910864219226148) (lf 13745439023113)) (node (lf 65424633258023) (lf 864774695634010128) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 837764096207568940) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 16376127604) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805813389) (lf 1135014318682636312) (lf 134153572876356) (lf 10805813389)) (node (lf 1532077) (lf 136347495694352) (lf 1532077) (lf 1532077)) (node (lf 1876069) (lf 9150449853951027707962) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 1004421478253002834) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 1062972122370768988) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 107212853477404) (lf 129757942218856) (lf 1319055)) (node (lf 516151) (lf 756688305516773400) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 105560633245760) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740061028098951421956) (lf 3178809) (lf 6051198665889813790732) (lf 9740061028098951421956)) (node (lf 8486285992611741450374) (lf 1135014320024813612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 9297915703657241051164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 909832137485139980) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3342691) (lf 7748515297854340235284) (lf 10134659219)) (node (lf 91277957943849737030778894) (lf 1116998271643877440) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852498965) (lf 7084387486198430908456) (lf 7852498965) (lf 7852498965)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349909) (lf 105557411520528) (lf 8560118003799113007142) (lf 101715631349909)) (node (lf 35737953443865) (lf 92366493253648) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369947) (lf 1116987273641721900) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227553884) (lf 1004411581708681284) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1089541) (lf 3408145) (lf 7231790284410349322248) (lf 1089541)) (node (lf 4362346521) (lf 864783491928686632) (lf 7969885253729721565240) (lf 4362346521)) (node (lf 614467) (lf 9297933715856727310360) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1117010363386036310) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3178821) (lf 101164465455116) (lf 9597722763)) (node (lf 128104447402149) (lf 107214061436974) (lf 128104447402149) (lf 128104447402149)) (node (lf 1810573) (lf 783712103512260636) (lf 1810573) (lf 1810573)) (node (lf 7986913395) (lf 882810540257738772) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182728842672787832836) (lf 3482023) (lf 6789149506826970382372) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 981902379597906006) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 963862686750916648) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 14966734898) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 138549404860432) (lf 134151828045866) (lf 6107144219)) (node (lf 136901614297241) (lf 95665028186128) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 9150449847353957941294) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 1062957271447494724) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 6789149491433807593480) (lf 11074117765)) (node (lf 1400995) (lf 783720904101576748) (lf 7748542345840383574084) (lf 1400995)) (node (lf 15503909063) (lf 9150422813661565763608) (lf 15503909063) (lf 15503909063)) (node (lf 1117020816129425576) (lf 882780300131205128) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 9002893890470824935436) (lf 9887652997285959254020)) (node (lf 58827831894059) (lf 107214598307894) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151123) (lf 85768350056476) (lf 5839151123) (lf 5839151123)) (node (lf 68727597867123) (lf 1044916484390510612) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 3416479) (lf 8560090981101837107236) (lf 5838921751)) (node (lf 12416491669) (lf 136350381572192) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882073) (lf 9297942734051098345516) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360888) (lf 14497079384) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164982626875818004) (lf 107212584894488) (lf 118759604551736) (lf 10478164982626875818004)) (node (lf 11584834533905444192282) (lf 1116998268757737488) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876131) (lf 9150449851752004452406) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 1004418179181199434) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 8707691939896383438856) (lf 13355835527)) (node (lf 25841275035655) (lf 981879282807103532) (lf 8560262136579375169606) (lf 25841275035655)) (node (lf 15638143173) (lf 9298140881439586730008) (lf 15638143173) (lf 15638143173)) (node (lf 68727060930667) (lf 1062972116733624328) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222791) (lf 3359067) (lf 107762072190996) (lf 11745222791)) (node (lf 59926403915789) (lf 1135014320964337722) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852466259) (lf 774711501327269928) (lf 7852466259) (lf 7852466259)) (node (lf 2023543) (lf 909817291058266148) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 136352529055779) (lf 8117540260117842952228) (lf 48929945329673)) (node (lf 101717107859607) (lf 83570400100368) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072629275) (lf 7896071249239915102252) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599003) (lf 1004410480989077554) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345237) (lf 774704902311346204) (lf 134153707094086) (lf 14832345237)) (node (lf 16980074669) (lf 6198808653873847435288) (lf 16980074669) (lf 16980074669)) (node (lf 7047258149) (lf 9298276008120105762874) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 1062964973599031378) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1099005865245966440) (lf 1335429)) (node (lf 1269903) (lf 1135014318951071772) (lf 7969876243231931924530) (lf 1269903)) (node (lf 1564855) (lf 9150341748868272947224) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 1135012667536048192) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3359035) (lf 7453151215494289850380) (lf 92919001325701)) (node (lf 31338833174565) (lf 878304193596047406) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663173) (lf 7084324429206577840156) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 1004421473555382284) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3309929) (lf 8707745989688981749780) (lf 12013723795)) (node (lf 131403384938639) (lf 1135012670153392192) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711205908) (lf 9297996775047603634216) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 66528440295513) (lf 1099000915765919782) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 119309428007061) (lf 10939383824) (lf 7969876236634862157862) (lf 119309428007061)) (node (lf 11511056563710617518104) (lf 819749693805658128) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510321693) (lf 9298276000423524368428) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245789) (lf 945863686705791044) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 9002677715489687502856) (lf 4630585349)) (node (lf 6510092321) (lf 981891932425502760) (lf 8707809059874974351416) (lf 6510092321)) (node (lf 1663171) (lf 783709905562746904) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 1135043453861691488) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3342661) (lf 120955675049996) (lf 11476787339)) (node (lf 128104447385737) (lf 107214061568046) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906414733) (lf 7084369465202851627036) (lf 15906414733) (lf 15906414733)) (node (lf 7986896947) (lf 891794096455729172) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657349) (lf 3252619) (lf 93469494558756) (lf 86321931657349)) (node (lf 8929061901273685835922) (lf 117660831318102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 92366493712424) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 13154902084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107389979) (lf 774702701744513048) (lf 8707691958588081111082) (lf 6107389979)) (node (lf 12416524441) (lf 963870381587218448) (lf 12416524441) (lf 12416524441)) (node (lf 106390194929471084095537184) (lf 1116988373153202222) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 909835982755938374) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 93467615510536) (lf 7231862348606289805445)) (node (lf 10773348923201055662114) (lf 878301994438541356) (lf 9002956971651933814852) (lf 10773348923201055662114)) (node (lf 14564253893) (lf 864774697781821464) (lf 14564253893) (lf 14564253893)) (node (lf 7315742763) (lf 1004411577682149384) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246853) (lf 3539279) (lf 7231862348601457147924) (lf 10537246853)) (node (lf 96218878664843) (lf 864793393975787578) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026183699) (lf 9298140883638609985564) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389599349) (lf 1098983322371915796) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 3359103) (lf 8707691955289546227748) (lf 14429659287)) (node (lf 2007205) (lf 136352529055856) (lf 2007205) (lf 2007205)) (node (lf 66526963769369) (lf 819749696624312364) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854496202495295672) (lf 14765514844) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86322065875085) (lf 89620398997528) (lf 134152767569976) (lf 86322065875085)) (node (lf 12550824107) (lf 7516831760) (lf 12550824107) (lf 12550824107)) (node (lf 1892515) (lf 100063075106870) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 990902975072010314) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1122313) (lf 3359023) (lf 8117450172732132589576) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 94564442988588) (lf 9003002010946742485066) (lf 88859811120685952419553314)) (node (lf 1777801) (lf 1116976278525575192) (lf 1777801) (lf 1777801)) (node (lf 13429788193594314407980) (lf 860277698176778252) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1224988445433233416) (lf 3375457) (lf 118757188632596) (lf 1224988445433233416)) (node (lf 11611234445) (lf 107215269249088) (lf 11611234445) (lf 11611234445)) (node (lf 6241804309) (lf 6715398561528040243240) (lf 6241804309) (lf 6241804309)) (node (lf 8121147447) (lf 1004421475165995044) (lf 8121147447) (lf 8121147447))) (node (node (lf 48932092846089) (lf 92369915805712) (lf 9003001990056021557284) (lf 48932092846089)) (node (lf 7010591510958326464662) (lf 774704900767711248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 9150449846254446313516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 1099000916571226162) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 878297595318222876) (lf 134153975529546) (lf 270359)) (node (lf 2072769) (lf 7084252369413516525592) (lf 2072769) (lf 2072769)) (node (lf 7852564549) (lf 105560633098304) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 1098993770618060882) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 76974940848136) (lf 1335431)) (node (lf 1826967) (lf 878296496611885096) (lf 9002956961756329164850) (lf 1826967)) (node (lf 1441222253865320504) (lf 6862963498122637312024) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577798375) (lf 119853210615886) (lf 16577798375) (lf 16577798375))) (node (node (lf 756688309476966532) (lf 3350935) (lf 9002677717688710758412) (lf 756688309476966532)) (node (lf 57728185999399) (lf 878307492130979886) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832722117) (lf 774704904257503260) (lf 14832722117) (lf 14832722117)) (node (lf 62129856946281) (lf 1098983321835044876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 3260781) (lf 9002956945263654748180) (lf 14161436819)) (node (lf 1071961176664227982) (lf 119859854393422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254355) (lf 864783493874843688) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528306077753) (lf 882798991828877354) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969714099905612644488) (lf 119859854393360) (lf 101166478721066) (lf 7969714099905612644488)) (node (lf 12416639145) (lf 94564442800144) (lf 12416639145) (lf 12416639145)) (node (lf 14832853149) (lf 837765194645454894) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 972885278027612228) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 7231862342004387381256) (lf 2483200005)) (node (lf 105563922071704) (lf 92366493253667) (lf 8707908139066776682552) (lf 105563922071704)) (node (lf 1876165) (lf 7084369463003828371480) (lf 1876165) (lf 1876165)) (node (lf 13282196222757368004648) (lf 666607518017028104) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624500363) (lf 3260743) (lf 8707664920497642422284) (lf 13624500363)) (node (lf 1044928033423917192) (lf 1135014320159031342) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322920488879339946054) (lf 837755299040804892) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846332147) (lf 945860935041040404) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 3449251) (lf 111061680865316) (lf 702645114753925252)) (node (lf 1466517) (lf 119857706958938) (lf 1466517) (lf 1466517)) (node (lf 9076798002144061472918) (lf 1134999473396514856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283577) (lf 13288333382) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 783715955561054232) (lf 107764085456946) (lf 14698111123)) (node (lf 136902151184553) (lf 864793387331960848) (lf 136902151184553) (lf 136902151184553)) (node (lf 876645) (lf 1135002771931267118) (lf 876645) (lf 876645)) (node (lf 974943) (lf 990900782491205702) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 118756383326216) (lf 2617319431)) (node (lf 11611218085) (lf 864785690750451747) (lf 9002983993249698086980) (lf 11611218085)) (node (lf 1908935) (lf 83569326800920) (lf 1908935) (lf 1908935)) (node (lf 16846266603) (lf 1004418174752014344) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973579) (lf 3408215) (lf 91269397528596) (lf 1140973579)) (node (lf 8633913991695816810658) (lf 963877535123947578) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 9298275991627431346204) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 14966620196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 3473791) (lf 8117450188125295378468) (lf 14429642887)) (node (lf 1499191) (lf 702645106632753168) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 7084387488397454164012) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615707) (lf 15570108511) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345243) (lf 83570400452632) (lf 118760409858116) (lf 14832345243)) (node (lf 1581243) (lf 1117010363385823248) (lf 1581243) (lf 1581243)) (node (lf 1990851) (lf 864793388271534138) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 1062960569982378058) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13745036271621) (lf 3162419) (lf 9002956938666584981512) (lf 13745036271621)) (node (lf 96218610196615) (lf 94565516730412) (lf 8560280157574954451026) (lf 96218610196615)) (node (lf 1663051) (lf 6420223628153316507676) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 12818939916) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 3490145) (lf 134150351650836) (lf 1204243)) (node (lf 130303739076749) (lf 981891934036115520) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241853509) (lf 9297942731852075089960) (lf 6241853509) (lf 6241853509)) (node (lf 7986667575) (lf 1062939679261450276) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252196339615170568) (lf 94562496643088) (lf 93469628776486) (lf 84628054252196339615170568)) (node (lf 9076653868811560468630) (lf 85769423388688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 94565516820524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 1004411580903374904) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 864776894858919964) (lf 134154512400466) (lf 221199)) (node (lf 1417373) (lf 702645112269930520) (lf 1417373) (lf 1417373)) (node (lf 16443580645) (lf 963875879816708160) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 1004423677678944344) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 1044956066809110620) (lf 90119)) (node (lf 86441664369572614215221262) (lf 981874339434151964) (lf 127558113624156) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 6715371531134182948888) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 981890279399964736) (lf 15906676901) (lf 15906676901))) (node (node (lf 9739988966106397196292) (lf 3359031) (lf 8707908112678497615880) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1116999921515298860) (lf 9003074076237361938520) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 756690505747988508) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 1004410478438940684) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 3228003) (lf 8560117993903508357140) (lf 3422773267)) (node (lf 11142328850567594852390) (lf 105560633008192) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852466197) (lf 819747498674798632) (lf 7852466197) (lf 7852466197)) (node (lf 16577880279) (lf 1004403883113906214) (lf 16577880279) (lf 16577880279))) (node (node (lf 119307280507029) (lf 107214597963792) (lf 129753513033766) (lf 119307280507029)) (node (lf 31339772715033) (lf 864783491727163408) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321755) (lf 9150548925446248644652) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419804) (lf 1062972119954849848) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335443) (lf 3293453) (lf 8707493781512778776584) (lf 1335443)) (node (lf 4362346525) (lf 878304193193394216) (lf 8560172056890246201400) (lf 4362346525)) (node (lf 1597507) (lf 774702705234247704) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 117655261151318) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 3506497) (lf 8707610877302113878028) (lf 5033287691)) (node (lf 57728185999369) (lf 981880387217866798) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941701) (lf 7084333436405832597532) (lf 1941701) (lf 1941701)) (node (lf 1657395039200723048) (lf 9932890132) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944596496389) (lf 3408241) (lf 9003056024455457079316) (lf 15944596496389)) (node (lf 11289920813158002606098) (lf 136352529055822) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038939215151174) (lf 92366493564968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 1062954526829281322) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 7516741648) (lf 120957688315946) (lf 1269787)) (node (lf 136902151184567) (lf 837765192095219728) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 7896071250339426730030) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 1044942878508122180) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 8707601867903835865096) (lf 11074084997)) (node (lf 417827) (lf 1116999921246863400) (lf 7969885260326791331908) (lf 417827)) (node (lf 12027664488512300269574) (lf 9297978751853001097240) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 14966390792) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 24740957921293) (lf 3244363) (lf 9002839847275296391180) (lf 24740957921293)) (node (lf 32438747504683) (lf 963870386754863158) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 864776897878818844) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1004421474092253204) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 3219847) (lf 129753378816036) (lf 5838675991)) (node (lf 1515685) (lf 1135026965952036954) (lf 1515685) (lf 1515685)) (node (lf 5973401625) (lf 783720899605282860) (lf 5973401625) (lf 5973401625)) (node (lf 141303956185273) (lf 14094426194) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237020685) (lf 864780748853870616) (lf 107764488110136) (lf 51129237020685)) (node (lf 32439015923739) (lf 981890277923356688) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 9150422830154240180278) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 1062972120894373958) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 7969795155348894924808) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 107213927071788) (lf 9003074065242245660740) (lf 8412490009117514285188)) (node (lf 1777861) (lf 9150548914451132366872) (lf 1777861) (lf 1777861)) (node (lf 15772246187) (lf 1044909887320743944) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3227993) (lf 6789167512429386874900) (lf 3154239495)) (node (lf 24741897609229) (lf 107214866874426) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 774711500119310376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114405) (lf 891817740586237988) (lf 16712114405) (lf 16712114405))) (node (node (lf 48929945346069) (lf 107214866432035) (lf 7969939285930133831716) (lf 48929945346069)) (node (lf 65424633159703) (lf 963853888912556048) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978123) (lf 9150422824656682041388) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 16375513183) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832378013) (lf 878294296783290396) (lf 118760544075846) (lf 14832378013)) (node (lf 1532061) (lf 138546787385360) (lf 1532061) (lf 1532061)) (node (lf 7315726437) (lf 102261024473146) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 990907379560972370) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 1098999268176199772) (lf 1106053)) (node (lf 1564833) (lf 89620667564060) (lf 134155988795496) (lf 1564833)) (node (lf 516143) (lf 7895963151853741735960) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1116998268757999680) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325703) (lf 3211577) (lf 81373255860236) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 819750800632234030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 6420241642551826022428) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 945860934504169484) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3178857) (lf 7969876226739257507860) (lf 10403094675)) (node (lf 96218744414351) (lf 1116998268757762112) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852302357) (lf 837761896110571560) (lf 7852302357) (lf 7852302357)) (node (lf 16577650871) (lf 1004421475300212774) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307817394325) (lf 105564055535632) (lf 8707691956389057855526) (lf 119307817394325)) (node (lf 66524816023593) (lf 1116985074618007568) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869853) (lf 1135001672419639340) (lf 6241869853) (lf 6241869853)) (node (lf 14020088513050675347548) (lf 909834889686761540) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 872488965) (lf 3440913) (lf 7969660047360073564168) (lf 872488965)) (node (lf 6509830169) (lf 878307491728326696) (lf 8707755016679445807160) (lf 6509830169)) (node (lf 680003) (lf 7084333434206809341976) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 1135026961187078234) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3195205) (lf 107761535320076) (lf 10403029131)) (node (lf 101716168335497) (lf 95665028186147) (lf 101716168335497) (lf 101716168335497)) (node (lf 1941645) (lf 783712104586002460) (lf 1941645) (lf 1941645)) (node (lf 7852679251) (lf 882786897200971796) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 3506545) (lf 7969741127546529169444) (lf 86321931657363)) (node (lf 16308953267) (lf 117658683703382) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 9150548923247225389096) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 12819300408) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959644179) (lf 138551552344080) (lf 7231952432688632627242) (lf 3959644179)) (node (lf 12953526441) (lf 1116988373152940048) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 9298023799943902789678) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1062972120760156228) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 8560036922513145774088) (lf 11074183301)) (node (lf 1466531) (lf 783720897659125804) (lf 7969939303522319876164) (lf 1466531)) (node (lf 14430036103) (lf 864774696573861912) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 1004410478170505224) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605188) (lf 3359055) (lf 9002956940865608237068) (lf 9887652997286160605188)) (node (lf 90068884478223274941366282) (lf 100066497790006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7718264915) (lf 963856088607408156) (lf 7718264915) (lf 7718264915)) (node (lf 8121131123) (lf 1062954525352886292) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893331) (lf 3441021) (lf 7231952429390097743908) (lf 10268893331)) (node (lf 16443187365) (lf 136352529055840) (lf 16443187365) (lf 16443187365)) (node (lf 8120967257) (lf 6863008545114027376684) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812229816) (lf 14496292952) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164982626875817996) (lf 963859940656201752) (lf 120958627840056) (lf 10478164982626875817996)) (node (lf 11585104751532957909018) (lf 1135012667535654928) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 9298023804341949300790) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 972888576562495562) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 9002839845076273135624) (lf 11208417415)) (node (lf 56628003282983) (lf 981891932693938220) (lf 9003002008747719229510) (lf 56628003282983)) (node (lf 14564237449) (lf 83570400690200) (lf 14564237449) (lf 14564237449)) (node (lf 68727060930661) (lf 1098983321566609416) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95667109314694) (lf 3391835) (lf 108861583835156) (lf 95667109314694)) (node (lf 11611234469) (lf 105558351282211) (lf 11611234469) (lf 11611234469)) (node (lf 5973368853) (lf 774711502401011752) (lf 5973368853) (lf 5973368853)) (node (lf 8121147507) (lf 1004418176631062564) (lf 8121147507) (lf 8121147507))) (node (node (lf 48932092846101) (lf 107212584452112) (lf 8560262117887677497380) (lf 48932092846101)) (node (lf 135802102669479) (lf 1116976278524854288) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 8043645201829859950636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 909832140035276850) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 878296495806578716) (lf 118760812511306) (lf 14832345229)) (node (lf 16980074653) (lf 6346382606463792283672) (lf 16980074653) (lf 16980074653)) (node (lf 7852630117) (lf 963875879145553984) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 1062964968028889170) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1099008066416705644) (lf 1597573)) (node (lf 1826971) (lf 774711497837576227) (lf 9002893911361545863218) (lf 1826971)) (node (lf 1564847) (lf 9297915701458217795608) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 9298276011418640646208) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268778629) (lf 3391803) (lf 7748299120674179547148) (lf 10268778629)) (node (lf 22542605918217) (lf 864786790262095907) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810635) (lf 774704903049543708) (lf 1810635) (lf 1810635)) (node (lf 16040943791) (lf 990896930777956364) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 3178861) (lf 9002893894868871446548) (lf 14161207443)) (node (lf 855780147877691534) (lf 1135012667535679552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262711091220) (lf 864783492666884136) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 66528440295481) (lf 12819185706) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 101715631349897) (lf 13086867472) (lf 8560262118987189125158) (lf 101715631349897)) (node (lf 11511308769138242404376) (lf 837764092583575568) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 68725987057693) (lf 819750796135940142) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599029) (lf 945863680263340100) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 6125057697579801018376) (lf 1409392645)) (node (lf 10805813401) (lf 92365419511843) (lf 9002956965054864048184) (lf 10805813401)) (node (lf 1728707) (lf 9150368770466037219352) (lf 1728707) (lf 1728707)) (node (lf 62129454227497) (lf 1135043453861691504) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624270987) (lf 3162439) (lf 127552744914956) (lf 13624270987)) (node (lf 128105521160329) (lf 1116988376039227438) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970471896088716) (lf 819740900531290140) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255332435) (lf 1004411578487455764) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537345173) (lf 3375481) (lf 101166076067876) (lf 10537345173)) (node (lf 1515699) (lf 1117010366271782998) (lf 1515699) (lf 1515699)) (node (lf 9076798002144061571270) (lf 1116985074618466344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 13154115652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361555) (lf 774708756306296856) (lf 9002839863767970807850) (lf 10537361555)) (node (lf 16711622825) (lf 100062001020944) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 1135002771931119662) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 1004418178912763974) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1105927) (lf 3522847) (lf 6789167505832317108232) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 837764092583575587) (lf 8117540277710028996676) (lf 88255274378863047984037892)) (node (lf 15637995717) (lf 864774698855563288) (lf 15637995717) (lf 15637995717)) (node (lf 8255266891) (lf 909832137216704520) (lf 8255266891) (lf 8255266891))) (node (node (lf 11611119757) (lf 3227987) (lf 7969732111551181389844) (lf 11611119757)) (node (lf 129204361732267) (lf 878307492936286266) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 85769423945756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131109) (lf 1099000914557960212) (lf 8121131109) (lf 8121131109))) (node (node (lf 12282159251) (lf 3383707) (lf 9002839860469435924516) (lf 12282159251)) (node (lf 2007189) (lf 138549404860528) (lf 2007189) (lf 2007189)) (node (lf 12691900407449987498008) (lf 819749697698054188) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2056315) (lf 14764728412) (lf 2056315) (lf 2056315))) (node (node (lf 10537361557) (lf 107212585041944) (lf 108864805060676) (lf 10537361557)) (node (lf 12550758555) (lf 136347495546896) (lf 12550758555) (lf 12550758555)) (node (lf 1990891) (lf 1116992771199860790) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 1004423676739420234) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13745036271623) (lf 3457327) (lf 8707745983091911983112) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 107213927219244) (lf 8117540285406610391122) (lf 88859811084653856798556166)) (node (lf 1908873) (lf 1134990677303492632) (lf 1908873) (lf 1908873)) (node (lf 13429788191944845590572) (lf 1004392886252634124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1224996691971784716) (lf 3408225) (lf 120956211920916) (lf 1224996691971784716)) (node (lf 15906218155) (lf 963875884313002048) (lf 15906218155) (lf 15906218155)) (node (lf 7852417093) (lf 7084333443002902364200) (lf 7852417093) (lf 7852417093)) (node (lf 7986896983) (lf 990882084351082532) (lf 7986896983) (lf 7986896983))) (node (node (lf 84626873552489231146975240) (lf 107213658325008) (lf 8707908128071660404772) (lf 84626873552489231146975240)) (node (lf 9076653869361651925158) (lf 783712100156669968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 9298023798844391161900) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250171) (lf 882810542673657912) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 878301993364799516) (lf 118761349382226) (lf 270351)) (node (lf 12953428125) (lf 702645109988229144) (lf 12953428125) (lf 12953428125)) (node (lf 7852564517) (lf 1116998268757852224) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 1099000918718709842) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 6789032397843495747592) (lf 1597575)) (node (lf 8191210140627507527822) (lf 783718705078321192) (lf 9003001997752602951730) (lf 8191210140627507527822)) (node (lf 11806492703664705568800) (lf 7084324427007554584600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 7516979278) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3375425) (lf 90169349013516) (lf 1138699)) (node (lf 57727112241161) (lf 95668451000366) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906463941) (lf 774704905331245084) (lf 15906463941) (lf 15906463941)) (node (lf 70926084186217) (lf 738671709124853780) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 8117540251321749930004) (lf 7748434236364146507923)) (node (lf 1466419) (lf 10939531342) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 864783494948585512) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 1004410480452206634) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7969822190145161576596) (lf 10939531280) (lf 107763548586026) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 94565516541968) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766813) (lf 837765195719196718) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 1004421477313478724) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 7305649318299359805448) (lf 4630683653)) (node (lf 1335331) (lf 92369916395560) (lf 9003056044246666379320) (lf 1335331)) (node (lf 1613957) (lf 7896026202248525037592) (lf 1613957) (lf 1613957)) (node (lf 16712016103) (lf 860277697908342792) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7231952416195958210572) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 878304194132918326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322848423038629232654) (lf 864776895597117468) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 945837291984273428) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 3473785) (lf 115459727441956) (lf 1237015)) (node (lf 2007219) (lf 119859854442586) (lf 2007219) (lf 2007219)) (node (lf 9076798001593970114710) (lf 9298275998224501112872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238745) (lf 14966898758) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111115) (lf 878297595049787416) (lf 115460666966066) (lf 14698111115)) (node (lf 136902151184537) (lf 102261024309264) (lf 136902151184537) (lf 136902151184537)) (node (lf 876647) (lf 1116988373153480750) (lf 876647) (lf 876647)) (node (lf 909407) (lf 990900776048754758) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 120955406614536) (lf 4764803079)) (node (lf 11342749829) (lf 864785697394393132) (lf 8560280149878373056580) (lf 11342749829)) (node (lf 1630345) (lf 83570400542744) (lf 1630345) (lf 1630345)) (node (lf 15906726091) (lf 972852292678778888) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973575) (lf 3424599) (lf 6789149498030877360148) (lf 1140973575)) (node (lf 8633859947400709554314) (lf 981891933633462330) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089990970954113218) (lf 6420241649148895789096) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114419) (lf 860288694903832612) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429905047) (lf 3506559) (lf 8560172045895129923620) (lf 14429905047)) (node (lf 31339772796967) (lf 756688302966505488) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 837764093925867564) (lf 16711884953) (lf 16711884953)) (node (lf 8389615675) (lf 15571083368) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 107212585173016) (lf 120959433146436) (lf 88521223348365)) (node (lf 12953542829) (lf 119853210615824) (lf 12953542829) (lf 12953542829)) (node (lf 1990819) (lf 7896071256936496496698) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 1098989372571549770) (lf 1958079) (lf 1958079)))) (node (node (node (lf 22541129293829) (lf 3195187) (lf 8560262102494514708488) (lf 22541129293829)) (node (lf 127005338443943) (lf 107213927350316) (lf 9003002015344788996178) (lf 127005338443943)) (node (lf 58829979639883) (lf 6715371533333206204444) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 9396019212) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3514795) (lf 7231925398996240449556) (lf 1543675923)) (node (lf 15906218125) (lf 105564055797824) (lf 15906218125) (lf 15906218125)) (node (lf 7852499033) (lf 6863008542915004121128) (lf 7852499033) (lf 7852499033)) (node (lf 16712130803) (lf 1062972118612672548) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107210760) (lf 107213926793232) (lf 101166210285606) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 774711497837576208) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1116987273641574444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 1004418177973239864) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778267) (lf 878307490923020316) (lf 120960775323736) (lf 778267)) (node (lf 2072749) (lf 9150287705672744402968) (lf 2072749) (lf 2072749)) (node (lf 15638241477) (lf 963875880890449984) (lf 15638241477) (lf 15638241477)) (node (lf 141304157634752) (lf 1062968266563772504) (lf 141304157634752) (lf 141304157634752)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 1062970471157170268) (lf 155655)) (node (lf 1319067) (lf 981891931620196380) (lf 129757136912476) (lf 1319067)) (node (lf 532543) (lf 6862945483724127797272) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 9150566950839874437184) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061023700435124228) (lf 3424567) (lf 9003056017858387312648) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 1135001672419213347) (lf 9003056064037875679324) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 756690506821730332) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 891817738975625228) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570256915) (lf 3260771) (lf 8707691946493453205524) (lf 5570256915)) (node (lf 11142328850567594852366) (lf 107215269527616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852499013) (lf 9150404808059149271080) (lf 7852499013) (lf 7852499013)) (node (lf 16577880247) (lf 1004410480183771174) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462601) (lf 102265520603152) (lf 134151559610406) (lf 101715094462601)) (node (lf 66524279136297) (lf 92364211552272) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 9298122878036193493036) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619436) (lf 891820491177246788) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597587) (lf 3326221) (lf 6051198663690790535176) (lf 1597587)) (node (lf 6509830173) (lf 864783491727163427) (lf 8707746009480191049784) (lf 6509830173)) (node (lf 565315) (lf 774702706307989528) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1117010363385905238) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885902347) (lf 3522881) (lf 93467883945996) (lf 2885902347)) (node (lf 101716168335525) (lf 981891932828155950) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613965) (lf 783712102304301084) (lf 1613965) (lf 1613965)) (node (lf 1657395039200706664) (lf 14966489108) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1946361877) (lf 3441009) (lf 9003074038853966594068) (lf 1946361877)) (node (lf 11289920815357025861650) (lf 138549404860494) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103366625961301253300994070) (lf 1134999473396236328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643491687329514818043960) (lf 1062972119015325738) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946378259) (lf 13087146000) (lf 127554758180906) (lf 1946378259)) (node (lf 101717107875993) (lf 864786790262095888) (lf 101717107875993) (lf 101717107875993)) (node (lf 778327) (lf 864786792409727022) (lf 778327) (lf 778327)) (node (lf 16980484317) (lf 1044942872669577284) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 9002749773083725561864) (lf 13221568645)) (node (lf 1351843) (lf 1135014319756378152) (lf 8117459212916736180292) (lf 1351843)) (node (lf 12027736546106338197510) (lf 7084387477402337886232) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241449) (lf 860285394489851912) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652990688889487364) (lf 3260747) (lf 7305793435686459179020) (lf 9887652990688889487364)) (node (lf 58827026571307) (lf 963877534855512118) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107619411) (lf 9150449837458353291292) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056519836713138) (lf 990873288258060308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 3375485) (lf 134151425392676) (lf 3691175955)) (node (lf 1515669) (lf 10939662432) (lf 1515669) (lf 1515669)) (node (lf 66526963769431) (lf 783720900679024684) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 14966997074) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10477894764999764770828) (lf 864774695835664408) (lf 108863999754296) (lf 10477894764999764770828)) (node (lf 67623924949035) (lf 105559559241744) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 864791190456238134) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1099000917913403462) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 7969822176946659196936) (lf 13355786375)) (node (lf 1368103) (lf 963864889196724268) (lf 8117513257211776352326) (lf 1368103)) (node (lf 1908933) (lf 9298122867041077215256) (lf 1908933) (lf 1908933)) (node (lf 9224444023324234301610) (lf 1062954524547579912) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301985295) (lf 3277145) (lf 97866467393556) (lf 5301985295)) (node (lf 59926403964965) (lf 1116999922454822970) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241853523) (lf 7895981175048344272936) (lf 6241853523) (lf 6241853523)) (node (lf 16980549861) (lf 891802892548751396) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301641) (lf 107215269134371) (lf 8117513238520078680100) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 981868287690473488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 9297996777246626889772) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 16376389748) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312397) (lf 774704900767768604) (lf 120959567364166) (lf 10537312397)) (node (lf 2072763) (lf 136347495825424) (lf 2072763) (lf 2072763)) (node (lf 7852597349) (lf 963872581281824826) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 990907373118521426) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1099000919389798492) (lf 1138821)) (node (lf 1826977) (lf 107212853608476) (lf 134156257230956) (lf 1826977)) (node (lf 1581247) (lf 756688306724732952) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 1135012667535917120) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778631) (lf 3277113) (lf 6789068428839538032652) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 878301994572759086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 6715389547731715719196) (lf 14698504331) (lf 14698504331)) (node (lf 7449960495) (lf 1004418175020449804) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 3211625) (lf 8117450179329202356244) (lf 12013707411)) (node (lf 131403384971431) (lf 1116999922857476160) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262711205956) (lf 837761897184313384) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2039929) (lf 1004423674323501094) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 105557613084688) (lf 9002839861568947552294) (lf 101715094446217)) (node (lf 66524816023577) (lf 1134999473395925008) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 1116987273641852972) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824900700) (lf 909834883244310596) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 8559955857719852957704) (lf 1409359877)) (node (lf 4362346513) (lf 107213658636328) (lf 9002902921859335503928) (lf 4362346513)) (node (lf 1614019) (lf 783709903281045528) (lf 1614019) (lf 1614019)) (node (lf 62129454243881) (lf 136347495825504) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 3227973) (lf 108861046964236) (lf 11476770955)) (node (lf 128104447402121) (lf 95668451278894) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611397) (lf 9150368772665060474908) (lf 15906611397) (lf 15906611397)) (node (lf 7852679219) (lf 1004410478975811604) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 3539313) (lf 8560036937906308562980) (lf 10268876947)) (node (lf 133603213631667) (lf 117660831187030) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748119) (lf 9298122875837170237480) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 14966784056) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107127827) (lf 756694357796782104) (lf 7969822195638356869162) (lf 6107127827)) (node (lf 12953526425) (lf 1135002771930857488) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695256) (lf 95663954706478) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056879) (lf 1098986074036666436) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 8707610875103090622472) (lf 13221666949)) (node (lf 1351717) (lf 819749693805658147) (lf 8117513256112264724548) (lf 1351717)) (node (lf 1035945575395639430) (lf 7896071238244798824472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 891817738707189768) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3457359) (lf 90169885884436) (lf 10537246859)) (node (lf 90068884532266470469812234) (lf 107214598438966) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6107586579) (lf 981870487116922908) (lf 6107586579) (lf 6107586579)) (node (lf 8389566579) (lf 1062930883168428052) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268893319) (lf 3506557) (lf 7969822192339821985828) (lf 10268893319)) (node (lf 16443187349) (lf 138549404860512) (lf 16443187349) (lf 16443187349)) (node (lf 6510288921) (lf 7084369473998944649260) (lf 6510288921) (lf 6510288921)) (node (lf 9187586568371679461560) (lf 14967046232) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478164980977407000588) (lf 963877532842246168) (lf 127555697705016) (lf 10478164980977407000588)) (node (lf 11585104751532957843482) (lf 117653516173328) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 100062001217590) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 1004421477716131914) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 7748515291257270468616) (lf 13355901063)) (node (lf 30239724199943) (lf 94564442800163) (lf 8117513259410799607882) (lf 30239724199943)) (node (lf 15637979273) (lf 1116976278525444120) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930605) (lf 1099000913752653832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 3490139) (lf 111060607123476) (lf 9346855575561)) (node (lf 95119232770189) (lf 105564055650368) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241804357) (lf 9150359772062875484200) (lf 6241804357) (lf 6241804357)) (node (lf 8121147495) (lf 972882533879054372) (lf 8121147495) (lf 8121147495))) (node (node (lf 31338296188937) (lf 89620666875920) (lf 8707836070477622345764) (lf 31338296188937)) (node (lf 100617327796375) (lf 1134990677302771728) (lf 100617327796375) (lf 100617327796375)) (node (lf 104575551798932480008470554) (lf 864785692898099244) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 990896933328093234) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117288054694580748428) (lf 783712100156727324) (lf 120959835799626) (lf 8117288054694580748428)) (node (lf 1581229) (lf 6420169582758764707864) (lf 1581229) (lf 1581229)) (node (lf 7315693637) (lf 981890277923471424) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 1062972121699680338) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 5460866824533992112136) (lf 1138823)) (node (lf 1237135) (lf 774711505823563816) (lf 7969939293626715226162) (lf 1237135)) (node (lf 1581121) (lf 6420241640352802766872) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 981902372551442510) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520453) (lf 3506491) (lf 7969660049559096819724) (lf 11342520453)) (node (lf 57727112241189) (lf 864786796906020910) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941707) (lf 7895981168451274506268) (lf 1941707) (lf 1941707)) (node (lf 16040911023) (lf 990868890211549196) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3195245) (lf 7969939277134040809492) (lf 12013756563)) (node (lf 1071961176664260774) (lf 1135014321366990912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 7896071247040891846696) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 14966669354) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 119309428007049) (lf 117660831105040) (lf 9002983976757023670310) (lf 119309428007049)) (node (lf 11511308765289750265880) (lf 864785690750451728) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389369885) (lf 7084387489496965791790) (lf 8389369885) (lf 8389369885)) (node (lf 16980599021) (lf 1004418178778546244) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 90169080578056) (lf 2483134469)) (node (lf 12953329821) (lf 92365419733032) (lf 8560262128882793775160) (lf 12953329821)) (node (lf 1613893) (lf 9297942723055982067736) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 107764958093380) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3211591) (lf 129751768203276) (lf 11476885643)) (node (lf 828755251310133384) (lf 1116999921649516590) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197556295) (lf 9150404801462079504412) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 909832138022010900) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 3408249) (lf 107763145932836) (lf 10268876933)) (node (lf 12416606373) (lf 1117010368419266646) (lf 12416606373) (lf 12416606373)) (node (lf 8191327264458147414166) (lf 1134999473396383784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283625) (lf 14966882372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 774702703288090648) (lf 7969885246033140170794) (lf 10537361547)) (node (lf 16711622809) (lf 100063074762768) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450662432) (lf 95665028595758) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007711) (lf 972886377539240006) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 101164197019656) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 837764093187670060) (lf 8560262135479863541828) (lf 10773348921001831055364)) (node (lf 13356277897) (lf 9150449835259330035736) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 909801897895477256) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907278172292) (lf 3424597) (lf 8117306064141126238228) (lf 774704907278172292)) (node (lf 129204361715851) (lf 102265520767034) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 1116978477548699676) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566565) (lf 1004393987374891044) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 3408255) (lf 7748515306650433257508) (lf 14429642899)) (node (lf 16443023509) (lf 138551552344176) (lf 16443023509) (lf 16443023509)) (node (lf 16711885015) (lf 9150404810258172526636) (lf 16711885015) (lf 16711885015)) (node (lf 8389615731) (lf 14967079004) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230805) (lf 83570400190488) (lf 111063828348996) (lf 121506572230805)) (node (lf 16845856939) (lf 117654187327504) (lf 16845856939) (lf 16845856939)) (node (lf 1925315) (lf 1135007169977778230) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 1044946171204460618) (lf 2023647) (lf 2023647)))) (node (node (node (lf 22541129293831) (lf 3506479) (lf 9002893888271801679880) (lf 22541129293831)) (node (lf 88859811120682653817520134) (lf 94565516541987) (lf 8560262143176444936274) (lf 88859811120682653817520134)) (node (lf 15638143113) (lf 9298275989428408090648) (lf 15638143113) (lf 15638143113)) (node (lf 13429788193594314358828) (lf 1004393985764278284) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1224996691971784712) (lf 3440993) (lf 127553281785876) (lf 1224996691971784712)) (node (lf 11611185293) (lf 963877535526600768) (lf 11611185293) (lf 11611185293)) (node (lf 5570600981) (lf 783718699374067752) (lf 5570600981) (lf 5570600981)) (node (lf 7986896951) (lf 1004423674189283364) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054144109948558278664) (lf 94560953065488) (lf 9003056033251550101540) (lf 84628054144109948558278664)) (node (lf 9076653869361651925142) (lf 864776894657298448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 981879282807193644) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 882806688410271800) (lf 16846119099) (lf 16846119099))) (node (node (lf 778273) (lf 878304192388087836) (lf 120960372670546) (lf 778273)) (node (lf 16980123821) (lf 8043483061248158040088) (lf 16980123821) (lf 16980123821)) (node (lf 6778560549) (lf 1135012667535769664) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 990910678095855704) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 7231754255613330292744) (lf 1204363)) (node (lf 1318945) (lf 878297596123529256) (lf 7748515317645549535288) (lf 1318945)) (node (lf 1441222253865320480) (lf 774702704026288152) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257831) (lf 136347495694414) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3408193) (lf 6789140486433576091660) (lf 1812045835)) (node (lf 31338833158153) (lf 107214061289518) (lf 31338833158153) (lf 31338833158153)) (node (lf 13624713357) (lf 9150359765465805717532) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242088) (lf 1004392886789505044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1220629) (lf 3342701) (lf 8560262109091584475156) (lf 1220629)) (node (lf 63225878470707) (lf 13087014990) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106488855) (lf 9150449844055423057960) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 909832139498405930) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7969822186296669536392) (lf 13087014928) (lf 108863060230186) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 1116987273641295888) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 9150422825756193669166) (lf 16980353181) (lf 16980353181)) (node (lf 17249050861) (lf 990899682979577924) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 7748371176069194350600) (lf 4630814725)) (node (lf 303139) (lf 92366493474856) (lf 9003074058645175894072) (lf 303139)) (node (lf 1630279) (lf 819738701508034584) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1004392885984198664) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 3342663) (lf 7969822179145682452492) (lf 1155085)) (node (lf 1044936279962468488) (lf 864791194952532022) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920488879339945998) (lf 7896071240443822080028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 1004418175557320724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 3506553) (lf 118758262374436) (lf 1677910035)) (node (lf 12013838485) (lf 119857707090010) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 6862972516317008347180) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 13557555274) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 878301993096364056) (lf 118759201898546) (lf 14698373275)) (node (lf 136901614182553) (lf 1135009369000722448) (lf 136901614182553) (lf 136901614182553)) (node (lf 942115) (lf 1135002771931398190) (lf 942115) (lf 942115)) (node (lf 909375) (lf 1004423676470984774) (lf 909375) (lf 909375)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 127552476479496) (lf 4765048839)) (node (lf 15369314469) (lf 864785690951942188) (lf 9003002007648207601732) (lf 15369314469)) (node (lf 15638143175) (lf 1116976278525296664) (lf 15638143175) (lf 15638143175)) (node (lf 15906726059) (lf 990896930509520904) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3473751) (lf 7231871355800711905300) (lf 3154255887)) (node (lf 8633913990596238000266) (lf 102265520914490) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 981902380672499858) (lf 6715389554328785485864) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549875) (lf 882810541331480612) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 8707745998485074772004) (lf 7896026202252887867526)) (node (lf 31339772796951) (lf 774702701744422928) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354006220952) (lf 7896044227642150830124) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255332443) (lf 15839256684) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805813397) (lf 1116982327987077144) (lf 127556503011396) (lf 10805813397)) (node (lf 12953542813) (lf 1135026961187029008) (lf 12953542813) (lf 12953542813)) (node (lf 1597603) (lf 864793389479493690) (lf 1597603) (lf 1597603)) (node (lf 9445859000902036996286) (lf 1099000918181838922) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 22541666164741) (lf 3277107) (lf 8707836055084459556872) (lf 22541666164741)) (node (lf 100616656707719) (lf 1116987273641295907) (lf 9003056058540317540434) (lf 100616656707719)) (node (lf 50033081278475) (lf 7084306414808068325404) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676909) (lf 860285394758287372) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 3539297) (lf 7748434233061047418900) (lf 1812111379)) (node (lf 1062944631225090188) (lf 107215269396544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241853461) (lf 7084369471799921393704) (lf 6241853461) (lf 6241853461)) (node (lf 16712130791) (lf 1099000915631702052) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054252200188107194376) (lf 95668450738192) (lf 107763280150566) (lf 84628054252200188107194376)) (node (lf 35737953558569) (lf 783718697226534928) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 1135001672419491884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019293) (lf 990896933730746424) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 188431) (lf 89620667285532) (lf 127557845188696) (lf 188431)) (node (lf 2072733) (lf 9297861658262689251352) (lf 2072733) (lf 2072733)) (node (lf 15638241445) (lf 9150548936441364922432) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 1098997069152944216) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p36062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d322efc5df26e94b4e2d692d2a5b3104c96c53b382f24ec647b883f927620fa18cc287051a188c18c537f82a64dfc0cd48e191fa2382443c93b110d1d4e0409056889f01943a943138fbe0c4c10e40eb80e2189c22740e981d603a401453af802a172413253ad8ba2007414553ab88261c0c0a88376a323168c3fa85b2a22f1fd42a78593024e4e2c98c93a2a1c3438427585050a02442a870d0e109f213d488650e1a22e143492644e1886a138286fd0df21c214348c850df89f213d486f53a98b264de29d3c15327014e96123861f2646003414653a3844a4e860d481caa73f1fb42d39399098e23ac4768955129623cc46d933b03e614a29cec7ed0a9a164c9c5939b844e23fc0e5884b9152212a9bcc23326f14e660d98765098e15c29cbc54d0a8637ea2dbc5a30b6d4e562a685431a514e4e2a8854d0a8631829c8c41302a20dca9c7c5a30fda4cec390938d91ee24e649d8938a717168c11385930b654e269c4938b18120e0c602538b871e0e2467f538987220e1c1c68c3aa70f4e1c4d8838f14594e1e1c8838d13914e1630f864a8c170194021809a80a3182c0285383a22a496c2769252a6d71f143e687a889c31b142704d079a0e4daa9c0c5ad0e12112c29d537f8b5a4a8c9ae87090a754df676a8ff509ee3ec29bdd1e321f613dc8fd44e182361382522ca45161e0e2c4f053798b461fd42d99303235115be0d584c70add4dde21986650bc10bee02582fb04c94dd62e8801d05194dce103821103314dc6022936f80ca026a438c65301421704166890b113621c2683d36f07160e04683536f9a3e0e146e5536d841e086c0cc536b9886304c1bf8c56a6d304442715367802a007404d5365a6b24d729b1c04302764d8600c809aa6bf16b42af535d80ca0a329adc5ab0b5a13729acc6250c461f7a192c24506494d5e11a8198a6ab10d408884e0a6a710d427053518c22017431d8089269f244c40dc8f110354b16124861f051121ce96288729027037c18446b38c2a1acc1b185c104ee204c485534d8cca02ec16f431b882a0c6a9a5c5e90c754d2618b93478d2e1a542f05345848602841675343889e11e285fcbe3018a335a84bcbfd16da0314614508fa12e05cc0b5908ea12f42fc0b49096a35f091c1538377051d4396874905702d6472a82ad05521ca05ac8d753418f9a1f0c3a8533f8fca1e2299ec1530a71420e1038211033522c647888b0a0f3081c10881a0906f23c441b4839913620e2028c05104c941ce83c908309ea41ca3bcc5cd0b9e1de2951c62725454cee2a685b2a6731a3420680df060d24964a4894b1249107e3f384070466107a99bc68d0cde1a8a99ac7e908394cce2d187f10b694cc621385ef08714cbe2f886530486028496d82cd10da215a996d30f0fee1f7a995c4310b5a113a3a2c17302d6440239ac7350e8a1f7a994c0a9059921ee4a1887aa64f4c9c2fa85f124c94c9e8af85ed22c1068e89b829522fd067e0cf82090345139608d84e486cf102c1b35325902e22b2991c5ff04c94a2e203928aa64300cc21c433180524aac1988376a63f012c132531d913a4c6e4aa88728393168c2da81c9263323d4422c94b10894c5e11c931582a60682989c6a526234b14466530f8ed21d9c2f04265848e0992145c24905154a8e12492a28847103c3fd83a508454c362078422a61717ec39f864aa61306ac2b953078d1a1a92982c5a304664a2c2da9303914a23ee47e88faa60301240858028a5ff054411c83a303414bf63b281b307994b9e2e092e70ce94bee2f58256a5f3185c02f8448a5ef021c97ac859102f251440b52f380ba0584044475380e211e23a7c7530f8a1d3a978c91910b54bbe11f82a304ad4bb61518254a5d71e0c33a52e9900222aa973c9151286240296dc23f006e4b6a972c0d703a6077410e52e3887219d4970c8af123324cc48c52df83b2035a96ec1e301ad4b6e1758258a5b31c340ae8376918323044a188aaa5af23044a18856a5ab06240c0821ca5a71c340ae8538a5a3089c10285b3109a2554479483590ba248441a52cf81964b364608943103d4b2e39687370fbd24fe42088fd127d4b06105820906361f541bc47438cbe178401182de8e6702bc06b46778e661d0c3ef46738cee16ec339410d8ca219d2085c10d02160872431c63b2582218a964c415063121ae0a8839d0331204e409886a917b23c445e52c78f821a944a992c592aa248a45ac9431181200640088b4a58722d4960c943121921b64a1886ca57f22dc46152bd8ca64af2487c15304392246409889090ff18442234805900a243a405c80b10fd22de40288b691ab231449988d490cb21944a2887ca57b245433a52bb901e21ba95cc675256f23044a18914a56b1f9435248c9928a219218ac4150629203e40788c8a567250c43152b181f24abe47c882f925620ba956c15702b600a2955c15902aa00a2954c14f029a00a2953c76b037215f2952c0df01ed4a8e038828ca543224c4aa8946a353101c20f50a7a14e0bac8d45133a13a45141749132a53f092418682d8a53b0bac85c529b8a9e153494cc54118c94a5e11a929582a20682949c249003a17441474255847e0952948c06900da0872947c3a702a2067a946c4e909f64462845d28d251e00b4018908aa51f4a348138037202d4a36017803500764062945c2330839) (ReplayFast.packedGroup 6 0xb6a487c5ad121d516e8d4878b28b324c444f412d826604b40145457819618ec410c805104151569f186a2a8a719a425a54518b6e4ec40be53c58fe24f149d5544f818a5112a26c31506361a5416f544b907e20b2a24c8611165511e95785b6a88b037c16280f52672510e98d8828a883085c0cc543f85aa199aa1ec41d108205f2a1dc0e7098150e62ca93f8a86f1ddc2c0543584720ee498653f9844e03149d593f911f207ec41780f4a8671bec0a5852aa8631d740d484090b2a1f9c11385a311e623d4449884512620f3c1e681cb039a1e2c3c493050142194c35781010ce22454436887b12020b3419286f90d22241aa17c15106ed4fc634593f0a85b46a49ff80f4a8571a34a039429a7d61a8aa13c1bf0afd50964258950a84706cc3b283cea8430b0c17f541f82a20de2a0ec0650515506e9e285b4a833187c1455417837215faa0ac68b097d504e0d5858f28231d6c2b9540f8be20bac96d940da5e219d29fcc22727f14fee9fd84bea7bf1d744ae868d058a248c98d889327be0c1aa05c92d0d4950260df87770afd1ebe09381ca8d4f1f5429d46a18d4e1ebc3505407844a50163f991a8a80703848d4940181ee4ffe41888a4a7fb1fd48d453fb88f612d29fcd3ab27ef4c640e653f591f621da9f9c7f523524c0c2da53f181c212fa9f7d3e30d494fb649486a4a7d7229c49753e9908a20f29f3d1cb27cb14048e253e3a7aa16da420c84111494f86831878320c14f7e0fd83cea7bb06ac3ad93db898e15c29ecc68b0d494f5e2da93d591f624b29e9c8cd10514f463498308a79f416c82c850120c54f3607b93cba6fe1a92423c82f108d4f263ad8570924b24943c553c7842e06829e2c78b278724c447a53c1a7564efe95780f6a77b0a748a153bb88724ee64588852a76f204447953b5846e4c329cfc06100c608729ccc80d10a54e3e2fc864aa71308e498652b1a5624eaa9c3c20512154e0e07a86a326ff20cc4975365802e026a9a4c5f927094cee07080f6a66f1f9c99ac5950b654cbe27a90eaa653406c83082e920a54c8649486a2a613226447f53058f1217b43c54313882a0c4a972c04925c921c61218870a35f46bc145433188260cc2968c5a325a14b8e21392e28633092418c52fb84924dfa975c6f1273d4b762a6938e8d67090435952c1882a4d22683c24926c9072611381c8948b43849c1456f8b4a15ba4afc7ed267525763f293368e87092c3a1495b8bda4baa4acc407260925562d2939892974e1c5224813881a204a4a4d3891a0d2516203933492870bac997493b884e4c82499c657265124ae2d2930891fb0834960487f885221fa478c23f25f523be02092dc864709141914251847e0942183c40d060d0b3e12182ce859b090c166448b8856122a454c22f254916d62d185b4888710a42214449885211221b4c40b06d109de120827684e709041394275848209d2184c40d06110c0e2068302890f10ac243430b881a0c2a182c40d0609095e11f825684a708fc1294259847e0962193c245064d1076203841c8837101c20d4419880e106221cc427087111162148444888f10a422344d5885a13522b9c5a50ae512fe2d484be8adb16942b6484f9152213a453c8a9114d2266454889890f322a443c4833915220ca102c8fd0409212647e884891a323f4468489b91fa23ba418c8fd1061210647e88408017226c005486191362182413c89b104d207644d881c9107226c441480d91e22032412c8f1104924a64958928919f24ac4674875925621d246bc93b11ad237649d88dc9263252c4a448ed929623b244ac94b1129241e4aa89069023255440848eb92aa23aa46cc95511b123364aa88cc91272554449488592aa2212490c9211261239e49088e6911f248444748c592662312411c933104522364a2888c9203250c48047ff92861ffa3e0c95b0f81255e4af87c092a7255c3e0490b92ba1f02484c9590f81241e4a987c08b83241c2e04905920a1702481c9030b81240648085c090ab242c2e0485392121702102c853040921464288204909f2154102484d909e0812408c84d0409002e408800a901b203400548099012002a403c8070015200e401800a8fff1ffc00543d188120f421e5c40907950f3620483cc879f10241e745758b4a15d22b8c5a50ae114962d385248a53169c29445278b4e149a295c5a70a5512f62d484bc898716a426144bb8b5212ea260c5a9098112162158484891310ac24444838856120a2d9c5a30b6516be2d185ae8b63168c2d8528d8a064a328c8c23323214e9615593a4a6e30aa49b8535d84924d7299ec5ad26794dde1259376a6d310d49b453ab84624cca945c7f52515139636284e4a5b717c496d52fd88124bf297cc42925f14a9e2ce92a6862f105418b42d984960b6216ec24b05b90b6e12582da8af316ac2bc4491886612421bac41306e90de6209837886f7104c1bd44dd886a13721ecc41107b10a36124828c85130924144428f84920a3a16fc24b05bd4a7e059929e89bf10d426f428784920a1a29ec5ad0a7914ee2d6853a8a7316b429c437388260dca1bbc41306ed0cce126833285c3092c17044e3886a138a29ac5ad0a6914de2d685368b0316ac2c0457d8b5615f22bdc5ab0af515fe2d5857e81d710c407553a787564eaa9bac559274d0bee30282faa6b710d49ad534d8496)) (q (ReplayFast.packedGroup 6 0xaac1578e3d0522562aae1c4131e02105496282ab1db138f601f80331c79567e1ac8f8d8bf61e94acf4f198142028c78c95c31f19578eac38254abc322f442955df854a00cc45988ad103a20140448389269557761c4838f1a9d5766aeb8e42ab5f003413242d98822104c20a82db2b5e0b627d2d5d91f4a17cc1a99012abb7206cae755d98bd23ccaaebc2a92ae95756aea85eb0bd23b7aaeacfa50bee3be246fc8871099233e46788deaba71044209810f0665574649f81789ddf55c443988129dcb56cc7729575052255f438f84731ddd572601f95c904ad573e02e8088aab700ec0b4829f2ab5573635e9354ab970ab4aba55c990b22014abe55c5ab8a095aae3c0a1018d393ead98413082a1834308828f00ca393a3e9c7d308221f74209841505c6571c2e68667051e005c16c55c78822105417182e705b63c52ae2c85f116224eaae1c411082a52ee33280bb05c151ce01888f09d6352ec31d4889a8e62222743ce871d6207147dd55c1851e173c19954798bd651e447855bf8a96154c5eb4bdb97b62db42a48be2ab7b4bd412a55bb8bce1c649a855b98b52039c10255b7916e200a5b0cb6107062d8aadac80d10bd56ce20984152b63189c038828eab5f173400b828eab5b17c412c92f10219545e05195170195568e2fb803f2b4556ae0b980889243028c49055a98c22110aad3c0a90cae1222ad2c0a301951e9e3d381ed0805568eac382589243217c41280ca8db3248436c55a187fa0ffc649559f8e7a567635e86e8ab371044209959982361b14199559784a2563406355959c220e246e4559388221054ac155919ae60e046ab545d88221054a2e558f8142032aac6c82310b5562eac38256ab1323c4ac3c85f2b0b22c421c5583815e0b62ac0c6112aff0174224557d8c224d2aabdc46d0ea155e60718308aaef1af49b4557588261054ab9c065050d55c634686a2aa8b152caa2556f88121d74483556d910a2272ab5c7f3285b08bca165569a8920952ab3c24b04920c5aab2c4db0a79558e3ae878aa98300a407494c0aac300ec128555f8d4a532e31594cb08f151fe073947ea9d708c407094eb0b6d5576018829f0bea556e04492f504ad5566116955782f220fc47b85b6aaab06fc3bb857ca9c71f9ca715553a7fe1072aa8c1a92a9f1d741e6554d8fce161c2da548f8462523aaa5c3bb2a795526162945eaa8f16540e65545828a1bc4294554390c22152aa0c29f228554fe1d8953d8ff64c32a9dd1450542482aa9cd057239e0a8c89a5537a55600a41958376a60302bc1259300a20f41ac0b59106a7ef4fdc2d9551d87125472a9ac389028654ce3798368aa6342d41759142aa5f42ac1759134a47754bc91d871d251154be38c871f247d4f6631b93d8aa5b44fc90082eb216154ae204875d0d16241aa94d13f054247faa93c15d0a7951461169450aa4b161c5ff55238eb6506aa90c22d02f9547e37887249aa3050c0a28d50aa3b050ca8c41158232045410e551ba85e054419d819caa331fb4116855328a1545e2c78488aa2b0ebc0cc5513837212342bf55118b22153c9bc550f8fe219bc3ad85870f1554361728ed8a7fb0b143b281b327fa542e1e79509912a227aa56d4ad0871541e32f82dcaa0b4c74183550384664ff2a80c22f26721fcc98d889d083953fe062909ca917241ca4554fd84461fc42c99482a9f7038411194f9a8ca53de95780f490a3214407a41658462168c07b8829105e204447c81650b6d53d602080d6a76f168c2a48145276e16daa79c05b04ed53c618a821706f553be33182dea78b4f140e553c38b224f0aa76c15506e553ae25f94e9919e23e2a73c15d0a754f0e99f93c3275553960a9853aa9c716cca70d3c30f11506e3f3941aa9bf03a418d54dd886a10cc2bd54db842e4b22a6cc2c52671535e0ff80f6a9ab123ca69c1bd0afd53463f282230cde03149c154cf909e234aa66c14b0df64e1aa65c07301ed4f4e9e980f6908f03dc42381caa9930e8498687c50f8e52e29e2c849112d4c8633787e727564f1447c87b52641531e15286a4a98b012439954878102521aa61c04901ad530616992c8a97f10244498811079a04f418e8376a97b06ac2b854bb900a240aa5bc279062e0c543ea94b6a8e3130425f861128e21222a5cc279063652de10b8378a96b06b41e654b3916610e2a58c2cf00b652be406886ea95b18eca55c805115952a603994a784ce18ac15f54a58a9e4642a51c1f10ae14e7e9cf809aa9434f0c2d9549f907e228420e5487844e153c0939487271552760a8819ca93708cc9f9542785ba0b643329426a933237447b549791da23d2a4ac08101ed524e8d481cd29232124452548f81c203d246cc0e12705202646c88f30b6d06de0a0813f064a202c40441b5836a06dc014548d828605f2428c82f10a1522e49186a2a91316dca43d3b102fd51ee34680df11a623344198879124651eaa42c68d01be23cc47c931b105e24a4a3dd33928f603d248fc827123d520ea3093aaa9031c143ef547f8d2612faa3ec693060d51ee17486a2a8f318eca3bc80510b151d6452947391f616daa38c80f10a551be3ff885704b151b60d481cca8d71fa48d45469844650c4a32546781be03d2a32c59528c71f9c2da546191f224a441788f32636037c346930710260a7407b545f83521d741e7545d8cbe) (q (ReplayFast.packedGroup 6 0x3a2e1a48f62864704141338413081e0df41ae82b9064633fc63e8d05078a08943f994929d0f3c5417995929d0317dc01f82589cf317dc739c03f087139c632986749cbf229c4a04883864e220c42a4e598fde1c944a088a7083939563f7841c9c931714720c5d50dd138de0b48c04880b101476c83411ec63ccc19f850d1d451016acd824f080a178caea85f70bea17c47c98faf1f520d0c35f8eab09e613b47cf8f990f423902202cf331c6e10147518f591c921434acd8e549c7300fc71c82569cab140c27b8fe10e7a3fca724d59b09ee14242868ff31fca17ec35f87a50dd138e671c81049c8f00fcac54e418e7a1ba271ec2b50826103c0cb8747078138de71b8f329c730a4c7964e378686566c7b184f51e891016799803f020a0a5cac441059c7a57c42f58e37080a00c408288f110be22c47398f328ac70bac12a41059c7a10140188e37020a57c42f584a5094e124c25185631ee239fc7b68f6f05d61944051825510ae217c42d88b5104a246474045639c6e128c24984a7094a38f420280312be208fc78095b30822104c20a959b11e2215c42f88b5104a3904ae9833301f6007c00c828f0b9a0b8471c856305d6391c21580a3101a032c02e8e869c8f38f471b84a5094e124c251959b080a00c4af88f0111e2215c45a841108263904199801f082a006414785cd05c238e42b182eb2ba6217c4128f1f1fa23dd475b4e419c7a10140188e372be23c04478885b1232215c45a959b0946124c25384a50822104c20a85cf0d52175435f828f002e0b8471c856305d6390478f8fd11fba194c4ad45639fd63f648038f250146195c2b14e419c7a0bac42d891910be209442b88b5080a00c4af885eb047e3c04ad9842b0ca2028c24486751202032c2c786111f7538e674c8e8d1d163a5473c86510152158a202cf010826105478c84051c72574c2e7828f00ca3b7a71cce3d006e00ec01f8eab094e39c2202cf011e32566c7238e372be238f44788857116a39242538493094610147208e391dca3d4c79f8f451cf602842b14e399cb238e472a8e5f1ccf028c2b1c5630911390632986511dca3952202ce371c92128c25384a5080a38f4af888f110be20947238e411cce3a648038f75838a563a724ce3d1c6e57c472488f09e3304147944e67820a3c0420984151ee2399c76680652ba6173c1474e47820a3c042088413082a17342ea828f003201941998e469dcb1044209841500ca3c5414782e10b9e007c1994e41820a3c042088413082a3dc47928e6705c2019400f95c08fa74bc43384105820a129c3e98e37abe238f478082910546575a3e9d5f10fa63b9471e85eb04aa215c42f885b116a209448c8e370fa604147728e3d2be217ac73d849309463cfc7208f529d031224727c0cb0b1e0432720c10d0ca2545a71bcf5f094a04123e9c105080b10dc71e8f01080a1f4c7d241059c82041473d84059e020b8c16c8e3d05ca3c52082ce411dca38f4af885eb047e3c04ad984051c9e01cc151825510ae217c42c8801103622c44028e731c6e3e1c74095f308521844ae78f190892021c31d8229028a1ffc07781050212213c47195449c9f3b9471e95f10bd609647728e499c7a57c42f5885f116210e442c88051e0257c47278e3d0bd63924aba95cb05223dd42398f990e3e18ea720cf331c823b9471e95f10bd6570c15195691ce5570e7208ee51c7a57c42f58f012b86095414895d7aaea390aae1ce3d2be217acac34e419dca3c047998e412aea0a4471e95f10bd65622720cee51e663c0417182d91c7a57c42f584392b86390417384ad1ccd570e45988611dca38f4af88f39854623c2772ce3d007e00dc7728fa51e723cca7d2cf0105c60b6471e8e7905ce57aa79cce3d007e3c043e9c4b3093e1f4caf54ee59e0257c471e80311c9e00dc01f85eb1dbe55d4ae5829104a621644028e7b1f4a57e47994edf9c7a00c401b803f1c92129c71c4edd8146121a739ce3d006210e271ecf011dca575c76e8e3d1ce600e42348ede9dcb3b7471e8e43005a39ea71ecedd1c7a3b9401995d91e0138f6ae18edd1c7a3ce2ae1cf012bae3b627d2cf3309663d7a79cc4a71dbd3b767d28edd2b8657b476c8f591ebe3c0415395d7052257ec489881b1e723ccc7218f2d00ba02240b995f69e733c04ad98f38abf73c0415382912b663ccc79c86112bf3179431d8f2d0e3e57de2328f4aabeb184431c491f8196247c08655ed9dba57b2af9ce4900ba3e1a7d2cfa51db157be43788252b1d3e9678095752b863e92af6c4a51e653e9610682190f96104c3ec840f06a60d441a281990e963be64a48f2c9dcb129c7994edd886e570c7808fa52bae575477c8439115a2014aeb95cb1dca3b727d2ce432bde3b64af88fa5054a3cb41a58ea29f4b3b64af795f11e0210dcae18fa5127622b440295b31e723a8cabe95ed0e360d5c7b155ed886e570c7d2893b11662074ae781612bd957c6ae18f58abdf570c76c95ef1c863d6415283451e5957be7218f01086e570c76c8fa52b6624ec459881d2bde017479c55ef9e0256cc79c8ed9011205840b495ed9e0210dcae18fa5127622b44028413081e3cb415383c10e1e55f47ac55eb9e020b8c16c8f331ebe3c5425982e51cf557a635e9352abcf1e0cad655c388ce570aaf2c3811725570e79995c30bee104c7808415258a) (ReplayFast.packedGroup 6 0x3ed47298f431d413d1e15082569e8713dc2368fbe9e130aa49ae4ed79ca63a8476b8f090f921f5c315935f0e963cae3088f6f1f6a13dc793c4651f7d3c26309860d0b5a16ac075932b08a600647df84f709be3c2a76bc21b0fae0ddc30886130c1a4db42308f0901324d72729c6130c223c14315811f1cd63b5c15088191cee3c9c01f80311f7e114c2368e529e4f16e412b885f11623c9c2538fbe9e4f16e421c4f058b5a3dec0758f049e470a8ca394e778b5a39da76bc5ad1dad3c863a094929e2f17ac7234efd89463a1277bc231256139ae1a88ea6920b042435b88829033206424b8ea71cd6206448284951dee3bf42498ee29dfb3dc42778eec920b3bf440c849512093c46a55934a920b124c7f989051e463c747b884ef1e4124162498f371eba124c7b88f171e4e1794788890506ae3fd435b833f1ee53c9ea8b8f5c920b00e4213865305d2090c48292e71046165cac74f179e2e141c27a8fe89e2f194c17482430bca3e5c7df8fa3085a1e0c35692e69e230d5c8074efd903239ac7688efd1ee23fbc788849b20160d5c27890149e233b4477e8fad1ee23fbc1ab84f5202939ae40c8f5d1e863c5c7688ff31e4e00dc2f58f111cd64bb442f88b112763caa788c5eb1fe63c9c01b8f1104aa217c45884391e57124c7d64f1185220a8414b8f851e22063c3054f179d4e3c5c40c8ff31e863c9c7ae8f47047e17ac01b85ad085a3cac79e80eb1e06184c14b825510ae217c24995851ec13cae21686530c22124c24a8f371eae4b8c21c878311563d9c48083430d6e3caa7b0c65312021adc3568f6b06863ec278bc8191fe63c5a793c2eb05ca3c9a7a1c8191fe63d0c1728f169e8700dc7ae85eb1ec222cc21c8f429ec33d74430945a9e87206424e8f3690332064a8284a9006e3d742f58f431ec20bac96d86510146533aa92c4a31f59545e309861106ae398aa82cea706a23b6a423c223108d533e2d5885f10b6209448c80cb0cea52ce0e093ed8ef61682976c5eb25d946462f582549fcb07ac2d58fe49dd3197c16f4ed78c26184476b80eb1dd13ad611987f5083a4c0c8c844d38ffe134c480481990323a9a750c5ad0c26184475080eb1d69206640c8f5727da11947b894b309ce13f47fa54b3a00213c47f1549383264d7a9f6d3ed1e8f3dc47a353eda7da3d5aa3ed4cf097d3f5607082311f8f511c07b4fbf8b5a184c3088f0701d63e2a7dcc5670aca4e1a787c0eb08f13c362d68f0d01d63ee2731c5ad1e2603ac7e34e4f8b5a184c3088f0f01d63efa40cc0bf1eba3dbc75388191c9e10ac0518fd51fd23e8c2f48039096a51f42748ffb08e6398c21c88ab116622d443094b30912133426789010ffe1844a498fbea967180432683571dee0a8c12a82e30f461a0aa49c5ad01d63c3c22e805b1cc551f611f83571ded3f567ea93ed89de3cda7eacf6f1e8d3f3e01c80cb104e52ca7e5c65f0d05393e7b78fcb1faa13bc7c848199ede3d74252846508d2114440c8fcb1f9e139c7ea48199ede3d5c40c84e71e9d20667f78fe31cb63ed42f2802d00ba18449f68e4f117220642244e4f918a393a40cc819122202242a5863a9c9f208c72753ed85464fb2a2dc5eb006e0962727c9190146194473384891c9e0bac9f6c3571dd9393e0518e4ea59f1e8c17a8682a03f1c8449c8908a027231475d500da71a1ca2803c5c505bd400e96784889fff115c0cd834f03413fde2f792e29fe716ac7f5c0bb0cca12427f2c7a50b413f861a4819c9fbb005c06b4c6ba8b21e1a46cc5ad0b562362634c37706f20cb414085e097ef2fdc7ee8c690b2a31aa7eec5890b1e31c27ecc0e728f93f461138fbb9f2616d27d7c0e70d2654127d4c1030d5a4e627d2c7f30d1608bc7cfcf7f08393e663f893ab1f274f5435248079046201a7c3c7f308353dfe9f688a29eeb56f404546399166207431c95ce922756144894f718b5a16ac7444f6f8d7a4d6a744c11109bd236621a84e48c7322b440288b3103a22ac40086111d6e017431c80870d1608a446c4e779d1203ac73b4f6d8fd21d6ca2d4f2584720ef49864f1f8492091c15c4f198b461644369895f271a1c925fbcbf72a4a2fe2780c3a706f13b96a5586389dbf1c7c14d863a97b756fc5ed427580be09d2769c76b0af13b36a3b82549d9305842af41078146031a04fc42d020e027c3ff4ec18372160275dc0a3090d3ade308805d088d121e32884869d57194c17493449d53184ca794e998c2218ea746c70d2a4d3a1e05186512572121a736c0370062407a71cc5f71c711e9e17e8411081e1e9a191c3231e6538f62fa86af04ae0c9443d885686473b6420283231cf50f16a35881111390c8e79485f7007e04147438323078a142428384ef09f63b247698ebb1d8217ec35e873d0dd20d243bd87a31d523b3414982e70ca61286a068256878b3a1c19181050822104c2078ea309ee140c28684a1201a400c7f28ff70bf61af439e86e907fa0d241ff87a31efe401c1ae82e71a9a353c6478d57078a08943f794928943143428181011d0e17dc01f8427020a0904746825710ae3a648098fff06b238f4736805b0ffe02a42508fdc9d33140c27b83491eb23d14acf8f4a9d1b04141498e8c86473a8c08085090a1a0c8c0f68f528647041414b85f7007e095c42b887b06453a561129492864718ac1918e8d9e5a)))) (q (q (ReplayFast.packedGroup 6 0x5ee0bf81f302f557260d4939cab8707e40e555c1910e3d9aadfc5951fbe4c640e855b99c5e31cc2a48e2aab670e1c6e44d059a3a0e0c68255858fde5612ad0c39118a9567e036828cab17304468e83811a0956261ed82deab0b08aca1e52df815a4b7aabacc110a9e34caab6c5990f5155a6a938c730a9e38baab2cc570a9e3832aa3c1bf07b14c96038828a81174c9404554cf80da533aa56c7ef045652b2aa0c41d1cbe1ca2a93c5510a9a31b2a91c6f31e310f5610983d50629546e3798143270d545e032806306f554563f6822d0aa616da7eec00d1fb9544e6128547184154162a9854b1b01539e6148d8b0a923612437c81b10dd22f643488bd25f1533e1b5828ca98300cc7fb5473846651caa56d5352ada1072a55c38318315136017903a87ab0f5405b944ca94b0f5416f5475845651d2a44c3890722337aa3ac55328e71fd4a3a928aa8d700e4309942aa01b007c06b4f01a01a16da433c2791e01208e4118866819b1bcc39440c9819a000c06440878066021ca32d3251275516e9c685b6864f1abc08083269dcb3b9421c46a982021aa249ac9350e49020e0188082920b10b4482542b8bd252b29f9d56729814f761169488a76f08b49db487185d221c2198c5db06613e163828f849d9316147645393807210e278cc7e31e314df62c395229ddf1a34777536d8bd257229add53124154d2e1139546a6570e74a8d52f38fe650aa975c54725d5341eaba8d069c4f4e4c7134f2784623c9a2efc5470bbd158e01b8562a5df00ec12b52ed8bde0432971c3f32b414ac620695b8a54f08e4a8a529b845e519a94cc23127e540562c693dc8adf16342b7495f8b46257a7d1c2e91f4509fe0ac827ea01f00c49764ea9853a3aa2780c1511e0139b601f8e6ca0171c14ab24ffb8b36544a7f4c22528d53f7e11394649267090c49942b3808a0aca735c11f1cd53efe2d592a69f6b17a449d4fa38142194c1664f858bba176c9568029089a14ea7bec58529493d1e2f4803f1e8d3dee38694e69ee7186430d87de9e33153478c4f678de60d9a7b0c0af01564b227a1c5b529d21302159c2b3264515f63b7857c9e7b084410481ee8afb06e426b859b0af93cde2cd84e29e571f743ea85ad02b614ec035c06b043909fe13f837896970a94aa04083852a56f404149cf820a0a5472149cd939a273c2f048098a8e202259acb350a922d2a5f1cdb901be2f8a713d29b18de4a6c2a28e269e4f037ca7b93aa92b31fd44ac4f258cde1f943514f2181c21a2c2604f178d7e1ba2789c0af05bd3c2e3fb87489e131fec7924f078d163e62782c3b703393c0e27685050a063ec47b78f969d9315044aa94970b613a8611381ca9cdf08c4aa64e5b844e0732726c383070231ba404c7ed2a3d1aa635783248bbf1fb411688092a8913960f380af05e6530a153c2a709030d5475342a789023dbc153803b0bd63c1475085ad09ca177c7cb8e4d09e613b415192ef1f463e7442f8f2710361d0476495ce8bbf3dbc01d85eb0b5a140c27b8fe31cb63c8415192ef0e82217c2af881b25e513962408f6f054e00ec2f584e50a0613dc7f184911efa0a84ac544e589023dbc7828f9709da11cc7ce44918b5a1d040cb855e89033c1479b82a7007617ac782811f1d4223642d685ab0a1a140c9be8f13200210d427284df26b63dcc07d801f0032173c35485d509223f7c2ef832506b60a3414895c90e1e157c24080991cdd12062f5823f08520174977885710021ffc48084811d6d177eac28880854f3c143158f170bbe0a9c7718e538a1a3bfa153c11f0b5a16ac7818f070a1a140c9be8f132002137c9ad82a71ca53c1e2d685ab1e0e3ec47cb82a70a0a137c9ad8f9d1ca700642e78e529e07047c10d85ad0fae16ac7848f071f623e5c282843509ca137c9ad8f9d06ee00642e78f0305520a32784c11f043616b43eb85ab0a1a140c9be8f13200210d4272935b1e060ddc2e78f088bbf3c5c782811f1d421f6c10d82150fae3dbc7cb8eed1e1617a401e8503048e18247f1834d1e42011403282a90bbd3c867be811f1cb64db47904f179e0a047c75084f709e613e42768ee31e0e3ec47d18f9d1e2e0d34793cf270bca12a47d64f279c9a00bc08f936d1ef23c869af82a502d21c3c9a84f178c12091c26287db043608543eb804500ca0aa41a685df868209941bb811d0bbe53041434f05894611947828f6f1e2e403c2828ffa9e2f142c27f90009e0b3c14786c4ff09e63f8a782cfe909da3fea781c7c90b5a1f5c9b6874b0abd3b5e7b784ff09e611947f14ea18b5a3cf40758f029cc7079ca614e4f85423c5a46cc6110c26393c78688d91e4d394e146839d073e157a46cc6110c26236428684f71cc63dbc7a148d98c22184c7278f0d11b23a9c7b88f211e8613d47314e4f8c22184c7298e631ede393c7a184e91f7d394e308861309d614147508f429c9f1844309862b1ede3d0c27684e71032393c2588e7691b31844309862b11b23c3472988191cee3b5c7a184e709d2393c2588fbe9daf394c750cf711d4d394e10d820f11b2047c0ce86110c263c34782816d0fae18ac3e487510e3e31bc2d6929891b3184c3088ed711b23a847298f4309ee3efc2298f2a9e8716b478580eb1f693a867508e539ca63a9a750c7c90fae18ac3a58ea10b5a047c9b6855e9d433b5c46c861108c2) (ReplayFast.packedGroup 6 0x412e82582a105264132825d04b20d144ae89582a505320a7c8975151853244a2895d18b22560a748a8518b85460a548c556e98bde17a48ba56e78bd617c42fb9260adcb483c28690f8a0970a5c82556e38c265b8614b9478adbf5b7c28684f724695b7e91484f9243d5b7617390e2adb7468c1739200adb3480c28690f2adaf478c8ed850521d55b560249668ad9f4ef482f96cf206d4ef6b6a93bd22515b56151829523055b4e82f82a1206d5b469bd84f90a1a4762b67c2a3052e4122829d061206e0b9c82956cda0b6460414a913e8107016c04156cb9a0a34e27ddc7f11f755b263718f0aad8f17c42f2916cacaf0c3cb2b56c5a1aa05a48a756c3a21a05a4910540da5520682045c93b0066022a362c2eb2819046e362811aab2f02841729596ad8300ec81556bf8be2095ab5ec5ef264d3ce60198fb528923ce2b5ad143234e0b9c9055695a33a0b9c89b519fa2720b9c8cf565fad2a597aac8d59118395a3e3f88f929cb7089c72d4f7f8fe63dfca035665848e097401454abab2252ac6144bf197e25a3aab2d5650aa25ad2b2fd6652cbd5a2e08a84de97e30e3c5f84e4d9c9a5a2c1c78c3e91c747948ff91db26da44fa44cc89911c55aee0d585891d415ae63f9841cacab1bc4b2a56b7a3b6572c89f56b58a9a314ab59c7f30d454cbe99790f0a7ab4f5435056b1a39647fc38d9202ad5f043c09d56ad8fe25152b55c03728f15aa611996a78fea16dcb52d3032a05071e42481c68d3f1fcc34f56a38f8e1f54b50c6e30e955a7e371874cad3b4faca02569bacd21b1a634c39b2c7a31a2b4cc6f10a495a5e218842f08f15a56b32822b044a2fe2b49c75d03525092b48c75b0356163c2b85425a84a1e2ab47ccb707022ff2b46c1110d8d5a2e7268dd49b8b312c1c08dc4a8b71fb42a3945b10115a2604c82bead0f084410b80bd25515a16a2f889711f63f7ab41d4311fbd5a06369854d0b22538aa8fc05f04ed033631580cc927f051449f951e8f5f165c3d753358fc6154c99a567f8a96047c0bc567da7021782b35c7ef2cd559ee72f951eacf3161c6605677846616dab2dc0992cb559d649887849e031fb437885471e01046e08d84e2ace704d49ab5671823e0d62aa0c6f307065502ae5c5f72b952d86b388b61071e0e245d8567197962db41c08bb8acdf1f9c7a155bdab7a02225d9c6f117652f6e0b08bda97e32fcc1c18bf09cb706a472d566d988e0e0c61c566b8fc6383aa50c595294159a6088813aab7356e4b35966918d959ae2a9854b1c4959a62a38c62accf1fb43f78e0aaa831fbcaa055fd98820e0c62a5595abfa5652b32c233044e08b45f9427f84fe54dab31c66105c1598666485891c111eb6aee87acacbf314c1108cc2acbb092c12382feacb7096c1d982c0ab7f089cadf56558de637423eec5ef010d1f6e3ee87cf0fb61f1cb2a5659815a02ac10e56578cc20b72a9ad3d52a6953962ac94e4acab4d641475643a552590c01456398de258e2b29c01f0275594610983d8a6130e24984564f8c565822b26c38f0aa25742b03c58903564b42ae0c5952c0e4d2a984c7e30442154409386d32b810f2e11381a92bc64c241e5564b80961ccab24c30f11f9591e9d981f9024e4e72a54c389295153c61258249049a53c2b22c8d11149590e0978198ac5b0e74b1644d789ae1b1ab0bc2310b6d570e11095c308395746093822b0b2e2514ae1c8a1114a20fc42495c2ab83050c37995d082b30ddc1ba815905152136ae0884ca95308b4b0b938d0aa61fb4a5456198b2e5862395c72b1852153c6c55641845a3c62b1fc6590d0558f6124824d06e91c9e9c68726ac7708842d988f711ea20fc42295c3ab8605e2b1cd56f0eba251c3c449538b4e40543ad88ed12a5186630c864aac6f165cb1ad55103524f1234cc5cf0baa1a62b19c7e30da61c929d8c593024e16c49d88176ac630e046ac432d873609e41968374abbb10d42188534ab235774ac854c98742532413c88fcabd70eb498654a9abd65474a5480cc936b26d44dc85e094eb29c453a85e0ac5f0e0c066562d865a50ba9d9c54f045a049c9d9938aaaaf153c0a285df2a3e13e4aab562b8eca06cc2b847ada55a14ea395c5510a9a3092393c72b0f5a1c9ab14c3db19c1589e0dc84e2ac4b06e40f756238eba58863698788ac3f089c5bb561d8b3215fa72dce5b0b6157ee29d95fb0a69586e05982dcac331e24a12d42503955286a509562a8eb0e3ca3a54178372166c2bf459d8b3a505a403c807019524de49b8724a7d34fa40ba55d1aba21c92b0bc5532c2b1fb42db561386524b62b08c15d06f5583e1d79388ac1b052c294560b8f8e1f541d8874aac1301cc15d539ba73616d2b03d3190b65396e98c8e5aac0b15246965603917a09d2b00c7e70b2216caaffc4c70a5157f61c783811bb157ee0ab84e2abf309e41cd82b8abef050ca284f6782863d9a401c817100557ce2bf857903764d4aaf8c7ed2bd557b6378852a926f24c449b55eb845a2222af1c7f10b6d54d63f885ae911354d42a98888abb31844a3c4f7580623dd249fc93f02f9575e6a0838f182d4bde018900f00ba4bdaaeac15d06f1574e01f8256ab9700fcaf142758c2e09d2a82d50529cd4fee47d88d10b5e16dc2c181f527f556361128944a5af563412a41d1a5ae12220e7c3d306b105fe0e781f103a1)) (q (ReplayFast.packedGroup 6 0x5eae34697a98fe23e4cb9857a78fe25214b98544f8446513a880d6df22015e9608d8e8caebb131caa2549f82f608aca4f559182125d72322c5eb04a518fe31f86450bc152aea559590a51317bc2f485f32511440e2f49102af4717a42f99282ab430e34ad057a198e60e2c70845c58b9a1714325579f8ba21724325579d8ba6172c325579b9ef64c94a8957998e060ddabcbc32b06e55e5604c819e8fa717c43e98562af270adc23a82b8a957105ca555791845608bc5b457718dc65dc2bc7c26922f90c96309835d053618ec48692b310f609dc0038324af1b013499142f185e21812bc5c24301421ffa884c24122115d0628c958088371fa43379741083551de2f582a3201e51dc74c57898b2a089ca715787ae624c0cb5c4f7d8b0a3df4a4b8954af0b162c4aa54bd8b1a52f2bc1c209261923b6380853491b723b446d5781882a1a5c3ef4fe186aa3f829fbc22727ed5dfe19e92d8a67b1af499e41bd8b3253520ddc1bd03755df60a9977b846a066abbcc78928b239527f6cfed09ee3eaabbbc5cb0bba1ba2bbac5fb0dd1197621986010cb906ee0dd8028aee70edc0cf57718fee0edc3a6576fa9221072a1bc1bf286d1dce2cc85788edf1dbc3b985e0aedb155c70f40258026009409d5653801e594a025c04b01ad000e2d485a500053f264608fc8aed7141c7fc48e990c223a232ec65d0bc1230601c9763118210e2245c5a90b4a02a432b848aaed316a42d285a31c355d9e00c813a9c3316a42d385a31c31000e45c8801118a22ac242800308715d8e2d485a52ec55d962d485a50ca2120aad4c5a90b4e56a2977c2a125dd5d8e0518484acfb0444014443b885e10ecb3e576190025602bafc05d0889029e43680a7059e06b43ff575d8d6e0c92badc6510911577e309805b1156577c95994f2aeb31a2c2c98fd0aeaf156cb935755abc65264295484d8b2a4a6207fc0ff01fa0404426575388261c0c3ef5291a5220a3aa77c7090a754f161eb94ee8d8706a49e2945e8d831b0c36087deaea31c143ef86c30a79455e2789156a2cf13d48b350d78a0e143486b574f8c3e0a32950d2a1079d5d363f1875d28be4a843c4574b8d761ae43ef567b845e1fbcb3d841cae93088c06281ccae8f1d6c2c58784a7a3039c9e85745914a23ecb0b57438dfe1bf42f057418f6a1e1a420c38b10815cfe32483b504b60b02b9ec7fb07624ed2b9dc68b0d45554e1179552ae7308bc07087f30d164f32b9bc107259a3aeab9ac22f0102554eaa980f690830204a908841251557b60a2854b2bd95cce42096b8a61f18f498757318fe2585a987c643261d5cbe3fb87a8ae5b1facb0b88f711f224e449487212e571ee4352572984d20da2b93c7010a755c96901920909f6478aa24d44929cf539c150829b2251420e84181eeae4747348e8878323a549fe277850724fd5c86ab3802901d2019418d571f845e5bcab8ec433085e12d2918c4eb24614a5e1d39296ae3708bc8d45719aaa603d2b82c151033120d601d8257106a04aa720c6011c821a0ab6cc6bd09b95b5eb8296d92dad5c5eb7f91dd2412143487a57158a124762b89c5c30b9a1a0aa24d1cf289244d2b88d1dd23ee13dc87a570f8cb61a0aa14c3b7283d0a9e1538f5c88371fcca14841aab6b56d41284fd18fe23f42310c4310c415c361c5837f187d5c2e3f887e71c255c262c98585198133462c9858519a15c1e85a96e985ca469a9c9c5e927255b562f79392a7fb08cc9fe52eb8b0a4baab5ec5f72dd15a3e0f496d4acd719a4b5e56678fda59aab16c7eb2ccd0cb6383832c9ecf0e247b3543b8d2650ea2b1c5f10ac55756383962c8b3b1dac2ce55138e1a5752992c6272649402e0ab900a9ff71dcc7fd4fb98b4a3ee2269c42d09a551f62d4947c9107091444141b7828606da9a1d69726855416b4795e2a9cf460c1499142a31348dc8a782972311512614b917ca25b5124150829b225951268b68293232944cea7395052a25188631085e0a13f47448e290ab226a17bc84f944925b5427e21c8e790072427a59ad6b10e3a1c7c9064b2d808a18124efcb2d166a277a596d13313a6152c59651338aa6151c4e650a7a2665bdc85382e5216d5c16b6b97038a02140c87d4a678a82153c61049b58bc226d453a854914cd5b460c3821c9a5334d4694854b181d446e52290e10a0613a488d537ba27e47fc14b91809c8f17dc72350c989f24322997d6d1265e4deab80d0b5052e428a302c60504c95bfeb7f90fb0a0e43aab7fc50b0a12478ab7ec38d18dd5bc6b78837f071a3752b7dc54118c55be66e3838518a54f5e3f893d70d455816b028c130a8e3032b02c5532c095baeb7596b8ab87151469451538fe6454a9f7d057239e0a748be51b384664fba8c6c38b06fe4de461f5153824e570a898cce319de0e0c66f506b99c630041c78ceea09f413c8a991312089413e83591310526413a835d06b052a4632898c29f053244c2861d15321860b948d956f7a2660b9c85356f5a41641841519144ade75baca0256f19c1a0e1c6e356ef9a36340c1c18d34addb08cc1138c7eadd74facb59518f8a0a13f42759118a0f7141c277907aa317427486781c5228144be14f8295231d442602f9398a20717cc8bb5101a202442427a9102a0d30e341c38d4ea09b0a7c824504b8bd64a2281ad12b2096410c81a829b2071) (q (ReplayFast.packedGroup 6 0x299454585a901c229f4a648a53081629d47ef88f311fe29b4be18811137204f40a5943514d21f1429e4a6d886610d40d581a914da50dc52c4a7d8df242dc54585830bb617242eb85d114ea286c53280e1044610bc2188fdf11f220bc07b8081137229f47838637299615745425815828a1524a2850b78df203140e08023002a035c11185830b92175c3419815216e19bc59480e101ea20bc47c93ab16a160560628b2316ae53ec5a4581387e6132ac07c431086a050c0a2950f95963a3459746f9933e1be44d3497d868a429a37cc3f112e2089c2c187f10b6a23cc47a88eb108a24c437c89a907de25f4c098989086a10cca1b899b2a1e603ac09c7f1044e160c21a81a9039660444d685991336049c4aa896d2fba265ac08c66f2ac55f5e4c28e8d132d1be6beb898908121fc42c183f112e2089c4ca85b511ea24c442288fb11e61a2c2d48301084a604c4ba94c9130a1be437989ad121616643b2899aafaf1fc42c183f112e2089c4ca85b511f61a2c2d49811302625d4a6497d71309604e31b8fd0b02310d4219943713361d6cc07c3e1135960363f695150b5e25b42a39453132d601e26583f1300d602ec058b4d0fe22d4ac05c7eb0fda2d22861c66f218554f611b953cb00f132c0118015300e0fbc06b580993ea3a34501580787e65c742e485d707de1a0a769c433086a3b4ac02c68b2d5960062cb8591141551563ff8815011139be0a9853695e7155c516c7012bb9222621884350de61bc45608e8d15ed1aaebfc8afa89971aac5838af313220c047378aff0fe208c40398a2d0d16259c212842f0866222438786492d2e14fc2ab855d0b6e5154a758af7139223dc47988f90cd201d403d88d7119a20bc4948f21291e1a9422080bf0146179431d8f11096a24342c187ff0246132c288488995fe1fc4118868b12ce1094587888902c2514c57b86f10a8e16dca7588f711e623e446e88cd105e3c84a47805d014600b404488152c071ffc0a484cb0a51514e21884352503054c2ac853691132c3c57f87f104621a2c070842f086210d44e4951511e623e4466882f12523c8435294cb0abe145c746960311122b02737caf3160e26449408e6f162d4a06c0289908d572bcc583899130022c5c737829125022644c008b17160e2bcc0708301085e10c457f82310d562becaa68587300e23e4783882f29951aae118868b085e10cc35597f913fa53ec2ca80bf28a64f5a355c435086650dc56a875d04621f9434585a9084a160c2cd85b527ae3c1c4fe88f311ea19b431794fb2d0a55bc49888710d564cfac00d8010ee62beac00d801160e26441488af3085e10c4c02928115fe601c23c862b0b0a3c1ac03c55d161e161431b8f06b00b2c1c57980e130096006583899115e603840399801162e601657f877315f608c407b882f11f216149d54773886610d43b58772b007166cbfc580180e62c1c5798e6f9cde2bfabffcad50eb650dc57d4e6f81c208c407b882f11f24eac7378fdf0b062becbfc89fca50326444e48081145949d693a925509ea4a02bfec0d509695fee16297f6aff306e4a6e57f7a91e510c7ec57f586525e62bf9c3a50e060ddc1048422afe30eaca4e5625846a5892bf7d45f1bbd5fb61cf96129e0b054c2ad8f04afd71b943a757e98d82138abf3c3a327215eb6113858927355b9e2ca82272835196e33183d705c1196632c865b0fbd5af62a9814307125482b02c67f0cf61782363c7c30d8d45962bb85a0a2b345648b284f721a938962a78e24a50b1af4271515f8faa1f1c3a846e1adce5af48af85e522b91b6e36d86e10bc14a0e097819ca47b1fecbd65229990a32242a98bea9a5358146944d2d8a9a15046965127a43e13ac9145125864a484a88ad11509fa443a88fd11f22421404893511f8a0614349425105a47a447c892834d246e140c882511f8a02143488f5125a24a140c941523d86960d5c91e57e5807a10e226dc04504b6026a0abc4310896055c26d523da46e140491e44db8a72136c2f0465d8d7a1972bf1cb8507062e02bf0d7e106a60d4489157e1a2e20d5486a42cd80720284063881f104e21b445982cd0b7610e2befd2a325b203aabeec1530e02156c29c57db8ebe52f2ac3c1ab2b0d5f6611385890b6958561189614919f1bc42a581450d16038425f88cf0a515f5e20586f312155f560a8959e864b1abc19256118e1a5842788cf111f6957beaf78eaaafa7483c85c82e923555f4611c9704af6f48fcbdb90c4af9f0d341a092d89dbf184c76f57cd82e6573aad5c05b2b55134602e842d10021ffc2689580ab570a64ad557cb8c120992be4c28d2f8f4b1403492c8abb7576c42f57c58aba5e52a14c703285159f62c989589ecf0ca49d348df8286237c7b35587844e162499994970ae14bde15192f6a90300e42f7958725b54d2e2d694808df3224c2ca875d0352517cab79563260a4d2c37b86f910e107d6aca8c7281f3010cb3e40f381e607d407c572b8fd62284451893912525cac39457c38816050c427478589fe13f487d46d18da219b43c257c181c255aa9e9c0e127a63c822b9c5b5292e15caa85d4070352542abdfc7b307995ef614c829d0e515eee13397b2af735c4c9c753d5a7aa4eaabdbc2e923695ed61c6928aaf670e64a8957b185260a5482b504da09a45f2bd7c6e30e9d5eb61d287030ea1) (ReplayFast.packedGroup 6 0x10d490884eb242927f6217843506aa0cf487e84ed242121f643e913e91935b6c89f487da3460b948584865a27e0a4c8c0480b86fa4e44154894a8b8309cc043913f054211d48ff42c78bee574a158c37d063a099c1ae8a2305531c0c1ba4273856221f413982c70b82202a139c87d0562219404388fd05c60acc50797a3275e0aa4218843524ee49ac8ca861704e521f650791bf067e27f2158c08711fa0b8c9d782b12395202e04388fd05c64ebc15491808b8321942f4861304e70d7413942c7886a47d2139c24111fa0b8c9d782910046175c21284310d6e564443e880b119217045308273058e0c0416e91b690cb23f41718087275e0aa41588291056610bc2188435248a493492b92212326184402f8aff0682484c1ae959110ca09da57fc08711fa0b8c9d782a9085e464c15892210566495c92d85e70e3627f419f912491fb10bc8ed8aff086a23f48fa4aff95fe283e1ab843521e6283c891c4f723e9446e1a091be89ab169c2d284d4a1bf08fc01b80a328dd3e4e11f85f10ca2550c12c4f49916a399a750d24d09e6443258bcf09051d2c3e3f3960695ff283cad1913e941f10bc8ed49c98fce57022b4c2ab05190bc6bb088aa810f10bc00a8431086611e404382910ad2416c8ed91e523da01740198a0f227e4ebc17189c923960a648c093ad0602132c1c58085102a207443688b31266468c1789201153717bc49d49c9886a10bc1a6834b1391283e148829f239610d48fa842f23b6174498588fd89ea480a2b4c087052210c421784790c5610cc21a8f491e9a416c8fa91e501025e7c47e8b4913aa2c7ca298f090d162cbc14785211f4a1fcc2b492c706fa2cf43aa90790b0123f6043905b010210c421784790c5623f44ee8ac1139523f6218842f08f2021c148979f1e125aa414747ddad4a59da2b4c433086a101c8fa91ed0ad24b1a338c68b1649021e218842f08f22bfc324862b086a602c0438b49134e2d4cb0b823111ee23d449c88450ce258bc5678e8d16661bc47808721071e277494b928f141e047c2c993a30da62b941f38b568ce310c42178479134e1924c058b231692585c47c882f11e6233498d84cb156651fc217843520b6476c8fa948f1fb2195c3389201095213bc8fe46718bde0ba433892e11275021e218842f08f22bfc324980b0c56021c3ee84cb13022a7c54d8aaa8fbb10c457f91e520b6017421791db08f21924c05862b161e23f44ca899f0fba1a2c11996ac961f2c945a6868b236523f6043843115fe479482d805d085e476c23c862b161e2c7c47e83831f492c3e11780332f0e5cb41c785f3160f519404448fd963e2aac5658fa504f20df41c788fd252a2752043c43115fe479482d805d085e476c23c8649301618ac34686a5124e24e458789a9010e2c1c2f98720961f18ac34686a512464c6c21991ed086a47d47a68f490bb617242eb85d12f564ce45a68b0f14ea0b145709437167a15a496386eb0de257745974b0f885e476c17195cb04b644fa583c6eb0de257744cb4aff886210bc23c862b147225d45208ac1145d2bee3e687c30e992b563fb969e95831fc454dd7310d163e4a530c6172a3d27f621784351393438492d8991a24613dc93c496795a23a3459c492b817e222633496f6851f2bfc1478b1712563b4c57d8889017e132c5838a9b1322037c1188f2701ea162441489fd2636035499c8a61058a2b02495c889017e2c1c4c884cb1536160c7938afe91132bfc583899109962a6c4e485831e4e0a3c58b88890b322bea444c99109962c1c1188a9b0d1a160c9eb88890fe24eaca42828f1f32179474388f32636204c30993390ca623ac58b8967084a167c97389fd0ebe24aa560c3ed15a92726583828f162e3b4cb8e8afb0cd216144e44889932208c458387f109962a6c34680df051e2c5c4b384250b064f5c9d58f991e8623cc47c94850bca184498d88cd11d620bc99c941501ee028432b802d25ce19d42cf8599122a27f457d84d12fb51aae29f911a851f0a3c4fe8b0f0b362bec3558aff0fce264411885b511f220bc47988932636132c54d80df15823a842f685a3051e22242068425160e1a34337866b1e4e518499c80f7120e204c016805b0d664bf4af74b0f95822c3c355caff051e27f42c185870d553a8657f87e71112264411894e10b692c3e3348aff0fce132c54d971d017e264406f8af7846253dc2da4ac1960e2bfc560858313912b0657f828f13fa5fe457d85871393132c54d868d150a2642147c28f15fd222621984350eba5ffa147cac1051e2c3c3f1888909962a6c2068433086a168c1138595139216cc47988fb121655bcbff4ac189962b0454d49c98a8e154c57b945313912b063468b06851f2bfc2ca82270fce132c00e842f0ba210cc21a9497286e2b540d4875d15e62bdc2a085b329c623cc47a8893108a55443d78ea1063a272408f84f90a1a4e9c1db921f051e2b041ae90dea92f2bfc57d949715e62bdaa4bc595044e1f9c2a09015292e16ca9e6c229292929963f586f981c21a2c31b93cc8997132c1f984cb14ca601c37c8583299628045098a0f0d165a5c4f6c3ef13d95a5e792892d11f64eac50554cb87e2132a85bc36d05192a1611893d694fb08dcaa54a658996601cc098a6494db02fca364a698c925a5a532c3ef0df2088c2ed85c90bae17442188435216e))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc59e84cd140e15d41f9828e8aeb0b849d444cd8af20b843ee44b98c5a18cc97341f3b016102433882e1086210d42d28765036613348da9211120e242c414889d1246238444d8b1f132a2b2c7468b2f098e5514b4c94bd0aea14a44ea84b9141604f40f9899f07f20a3cb5c8b3706fa11ccb3949958b4a602c9088671236a242c470895705c225a4597899f232a514c4ea82292f8525a6263960c899b602c26687158eca1694204867125d6161476986f30e2a241c479980c8e2b1a2c4ca44cd83661d9420482311d9219c4170973111e623ac11885a50ef616142b98571099a28444b487150de6241c3458b188e2b0b84b9888f9125223cc1188425156e241c3518f990dde1944319871525ce5e1c97084cb14d12846170973111fe23cc1188431086a284455b89070dd614f409e884f01c243f255bc68b21f92846170973111e608c437989070d161a3454f84cb07065e1a4f0c68b0d262aca4d4c431086a1bc437989e092d74b0c74c4671a8022d342d1896b05c210945a9980b0ce2492c47988f926362334417892915ce241c5088ab7135208c499c957101be5eaca30865301ee1794307863b164a2434a1d880112022d0e37a958094232d3492588f330162d4c33888ff114e23e4494882f119a23dc46b8a11168625ac17084cb164a26a4269c2330b0a5ae4b59948f01c23c84a758f9901ee184423e847f0bca00b402e82a50c764d44788890d02d2134c2884ae794222d0c5a6858505c22b9c9bc828e95cf28445a1876515ce1d6c1f08b58a803101c20684cb156d492e5a68a1116861614c0582e10b5d284692598031421492e5a6877316b2164421a8433286e2b9c3ae856116a619c4c05896b05c210942178431044e4e2c0d488f311ea538ca5095c11126233442286d70d9e19bc335945f274223f405084f90a1a11c4928924b24862c9425c9470a77f1fe4a1a530b8812103454952fd91e625c497e930b10220384500530b83660f9c4fb52fd880e103426589f292cf10c421a86f112cd466e8cd913505ce4742970c2312f4d27362198435120e55bc3ad921a937f176c2e485d70ba210c421a86f10de6273474689bea58f466c89a82e521554a5e11893bea52b1f9cba2971aa4ef10cc21a89072ade1d6c5499437154d49ae1f7828ea36b10c421a86f10de6543a595c5a70b4a2caa8cac0e1163d442e06f80e1153d43f6218843515863a3458c4ed3886210d4beb4aff8352047c0e54aa3835e4f22404c7ed05c210c421a87251012259e379896693a32514737838f13a129a62188435151e3a345514a2d81ce2652501c431086a1bc4379980893c32cac7468ac892a759d447a42e192a614fc1708aff145a27824a9c53f21fa0b822bcc3f9051d0b8617091b52216280c5a89801169248442bc87e5040e254ca6e8b3c940746d417091952216282c501842f086a3b4c59e84c70b1a493c28086e324f915e629f82e114d246548da9211221610cc21a98010fca0edc4a98b3d29ba15e41088fe115f5254e8da82e1125e442c5058a03086210d426389530a3a499a8dac54114072cbc8858a0305c210bc21a8593236a49ac927850106aa49f2935d10b1406164c8da82e1085e13a4275835524bd46d6170842f086a49aa885ca6905c210bc21a97f922162cac5978585236a49ae946910f24af13b492751b5826a29a2885c13505c25fe421784350a824a3459e84c7221613fc9275195a36a46528d9c68b2de529a653491b3165d487e273910aa42b1fd43f48b50a36f44d4ae591c485c312ac1705127a24e1404274923493c3153c4f04a698bb617242eb85d12366153c4e649fd813229a2170c2e1085e10d41a989fca24b11d43a750fd945a2bfc8928b4c962f0efcbe249fd86a21aaa28fc75d0eb62b72170c51f05c243f44978b170b4e27f418e853f085e10c423c8073133e2c7c070921516a246dc3b9822323662cf42a181ab169a4e9c07b8acb1052052c408521581c224bc9088b170b4e27f418e85830fca4854505859b23662cf42a184c70eb62d349d38acb0df6241c48588291136528c07b521581c2088c90a84cb28023fa290ac2230fca038490885a70bb617242eb85d11556534407b8a75105220bc46688a328763fa428e828f2ade0f74570492f880e10342658aaa8a3f2c5c2a08b4885c318ac87e9215125e229c17087f32e36267a170d0fd0a3e12a4170828ea4372cf4a1b8ae085c3176c2e480230bae17441708a7505ba429a170c0230bae0bfc1ee82e0a42b4844909828f0d4a1f941f98b50a4271fcc352451fa1fa2c5c4cf84cb0fe6101c58f92110c56169c29f8433086a08bc7d280e10d4a5ce41be8475125a248c0b988d113aa3c84a0a90790a3a147c96388110eaa15ac2c08b3ca4231a2c58f50fd8a822c5a59bc42f0862557a58bc53f21fa2c5a4f0c54d13c12c5e59785830bb617242eb85d10a9e15344e68b3729362c5a8cad195166d46de2cf8a0aa36b15042a18b4ca36715042a289d4a32b1534597519383565eb2892c55113a943fe3468b22a1fb2bfc51690fd13c215344ea50fd8a7e28b42a8854f16993a568aa91b505ca4312737c75b0fd21e2257fc431086a39ba511d5092aa1283e0628e9493fb10d44fe84e90a06283c1aa833d21fd283e4fe850109d210bc21a86ab0676486a4fec42f086a27f4355833b085e) (ReplayFast.packedGroup 6 0x10d44cd943713110c2e33886d30fc60af438a85a9010a0b84219843515c224bc8da9437167a1d6c3c4894d128e24e44e696330d260df455584cb07060e3c1c68acb13aa28e4194827927210af640482bd09960b842c89378857b19c43f682e11012164428a88f7127215ac2ed85c90dd223d4498890911160df41c9872106160e341c78407082e23fc45388f3263623ec38a8085086610d440582bd04ce147ca1b8329100616a42178431086610d492f926d24fa49cc90e85e90c2212dc12289050caa242a28fd3d115250af633887ed05c21c843158233080e16a40428433086a223454989c10d26507c9c8890b0f9a147c04c858126e60cfc15e488d886610d4a1b832927222742405d3ad144a0ca4405488b86160b8440487598b223ad2185c2e10ce220242c8851511ea24c447b89390ad61fb418583932c650c2e14782e10ce220242c8851511ea24c447b89390ad61fb42ed85c90dd202141c9872106164eb43ac82a50536414423991968eb30f6c512430b8ce21fb42b588090b220b8428a88f512620e4c148830a87271ecc3c4430b886210d44848e8d06b60b842b585db0b921ba4217830b072605842af827324b6391c8b8430b8ce21fb417088090b22145447b89390ad61c8438a89e112120d6c47988cd263623ec2d485db0b921ba421984351116223495988b50eb250dc48192771216039ca3f943b0eb6569c530830a920710d42068ff1154e131c5344759810a19c4212896526162b9448586330c5a1d643ab890292130b8433888090b22145447c892911ee24e40428909157a1bccb19838309960a3c5498ae512ba0fbc52c490985c219c440485910a2a23dc49c894b0de62424b19494b886a10cca1b82e10ce220242c8851511ea24c42b587ed15921d6c3c448098ad619c41708435086602145759437168a161428a88f7127220241be88dd12ce176c2e486e9086224245688e8d1672131c93e92790a521684239855f027a59ca484c38311070f6c147456b85c219c43698435086602145759437168a161428a88f3119a23dc46e88ff12ce1b3436a87ed0e2a16a42128431135a2d5c11880e11e421a2ca0a847d0ad62b4474683291672131c22085290292220c90c880387ca16822b5c2e1081625a44838b390ad6514cbe189e28e2b19c438a86d316511c56042867105c210cc21a8b2915b22c7c3f194370b46164428a8b1b11ee23cc47a88fb0eb6237449c88eb12625d1c38a90fd0de2131c29481f927911c563f182e108161bcc390890b0d362c8a29ec4f524cd133637984cc8a2b1fb42d741f38de60e0c39241f1886210d456d8e8d157902160f980850ce2145450586d330021f8c3ae853d2d021e240f892a08a7b021433885151416284426589f3051e0b144f641f383e65fe448486710a2a1f8c3ae82e10da616443c4894b129d13361c4964083e7160c2cd880303e619c428a87e308120b8421884351212168c50884cb099a1bac37989a90a7a2a3c0d9813d02a626fc11685b311e6204456780df0e2913362c18a130b461f8c3ae84cc9427284426589e193c243fc54f4a118eba08ccb4049098a2a19c440181f30eba102459e8acb0b4a2d248da87e305c24844484893928a658cc1c489d4900707cc28a867105c2200c59791b5167a2b2c4cbc96911b65e124a5c8fb0b5d07ce21884351d1a2cac33885150fc61d742ed85c903e61ba420484330da6252c59791b5167a5e14263889b24e249a448584b7163d252e21884351d1a200e40185150eba19c4b408231132d200e28a867125d61d74b408231133514560f98b5103e6021450985150ce2259c20485a30fda252c5a2858525d62ce440188f3120e2ca43458b56929707cc04298031425200e4af822d28a6278a28ac433086a1d543b28ec116890216401808503e619c428a8b51044e0b843f685b311ea21140d481cd135a49ac0628a8a900719c40f9808516a2089c17087ed0a2a16cc47988ff114e200c3aa8433086a1d945a2858111ea211488b928b2746278c1be838d023e4dcc04c8a469007224c3f685a312ce06a4204890710062aec265928b07060f3c1be838d15a20b0ca5b8a4690071a4c59445158b262d42042c1c1300219c43f1875d0382176c2e481f30dd20f0c17086d30f125e244a389511126229caa8831d010a200c201841709961452401c0270382005409d83ef051e56341be894b04b60d62042c5db0b9207cc3748671010a1f8c3ae86d30f122544453880306fa0ebcac6828e900710bc369843505c21f8c3ae8789128e224caa8831d2f1207041e1910106b2200c20b838d0806096c51c480389960a3c1f785158bb617242eb85d11556552453a40858bb617240f986e903521d7433887e30da65d343c48947112655444a78849129a235c170811f2c321454289817f2746088c08484cb051e0ebc1a882e1010a064447e82e522e1021601c80a102c2090c21284311422565c823916300ba200c0424a1185224eb4bcf9034932b169cb1c41f38ee607ca3eec42f08661a04bfe4579871e08acb5c457585c2585c47988ff2636229cb8d84cb154e0b147ec41f38ce210c421a980b03e62d245a092eb0b0a2ccc7468acf0aea15e42658ab30d262c8a2bcc2e107063ad22bac431086a4bac5998e8d159e1bcc3b285a30b0a133620482e1120e23cc2d741f3b016)) (q (ReplayFast.packedGroup 6 0x4ecc4f2408784e6009c26593ad02f6021c21282e3275e11c4895442584e6009c26593ad051e0ad400a84330cad05ee013828f07620212013c5c1002b0ad400e8023010a109400a83b1073e0a3c565822b2e66143a00ac425010a10cc59785a7003a484449782b505c6008c17085c90bae10bc2188435002a1b8c3418b510fca19bc919922d244e148427b89cd107605ea00ac425010a0ad40b0801d00460b84013842f002a10d488096df02765cf414787f3293d10961398a39056a02044cf42b5856a27542898086856b021c042855d12da007417082310ad509ce2cf8084810f19c414882e104e6021c01191cb056a1092338c08505c2021c01191cb076e4d9a32bc01d0046021417087f12bee514409e8145158e0e9415e401d810a00742cfc64905220ed401180850e1e10bc2188435239e47148e391c926da13dc27a913521d20d5c8e9450f80460b84a46401d934e007428785d1051a29042cf9367010a157423a82e104e64dea2cfc657010a0b84043855d086629042cf802316662d244ee86fb02962104a9084cb10762acc44297288caf143c567459f810a0b8403980870aba167a2e0c02305c251ca2cfca4113ba02044d3450f810a0e7c287457585e64f12287cb490aea143c4ee822b00460b843fa89a72c2e4c0c20e4575810a0a3c3fd84cb0aea4eb4bc182bc8aeb0214147859f0aea5fca2cfc649010915d614780850aea1fec381874b06820b022bac085051e1fec2ba870308ee1d2c19e97f28aeb008c17091ca8a271574042450f810a0eac01182e10aba472a269c6fb12d1008e2698085004615744fe402380460b844ea896d0462143c4ee8513137215ae97089bd2d4e132a289d73f0109143e01189d500e6008c4b6823105c2272c4ee87f10789134e04282e109a6157404380730a1e25d451c8a4104621fc41e28a2e8a1f134c17080850aba1702269c02305c226c44ea896d13ba5cc411887f111f224a44e583c50d16531a219caf301090c2e3fb96a08563192415f40238562008c18583ef051e0e2c1f7828f010a0b8417188fd0aae5cfc5128a311472445c7be89e5300628ca1e2c0e11f8d0ac6170802305c611cc47e4023810a058401193670c920f141588473084b021438782e1085e10c447142b185c211cc139402386160df404282e10bb617242eb85d1010e0ac432482bf0582109494984b7051e08ac01196a714e9008e11580230bae0b7c26984331311134e01185d705be0b84114843315262b849708ae4896f0ce4bf9443385c210bc21a96a715560b148d0919d09ea0d4c8d54425810a0b8404382b10aae0c2c01185d705be0df421a84cb296e0e041158985157a2b2c5298ac3158e445c3fa92951d9227d45688fbf0ae90ac60428557078a0c2c01185d705be0b8421a8a2512ea286c5188a390562132c9d48f7d252a27945198fbf148d0ac65128085085e10d49d68a1f058a45ec8d0919d056213d427b919923560d0c87143c582c20df40428023002a0a441c5838526ce4ebc265828f275a1fec9868209046e0af406b898513ea294ca7f83c3af6241321c9c8a92886204a185c433086a50dc441838106162b245618acf130a258c042870f05c21fcc3458acb2c2e23dc47988f911fe235c466882f1252229c269430b86fa220c1c983c5010a5fd409e83e7080e0f0c4cf830b07ca25c21e2c0850726220c1c5837d078a5fd419483e7027a0aa413c8a4714721fa421a8433286e28cc20382e12c0e0f944f243c5884a0e4c441837d010a0ca415482672fea04f41f3822b080e10d4219943705c248541e2961711e64c6c9e88aa72c0e0f944f943c5810a0f9cbfa813d086a10cca1b84311d1a2cac59e8b51078a0f9450544258726220c1be8424878b101c0d583c4884b02141f38b292fea04f42038b1f086a10cca1b8b1b05c22c3c1f28a008727220c1c5838106fa02141c9842501c22b0c517827906520aa2212c88307022614441838b07260df40428329055209e44ba4393a21628b44c0430b85c226b45878392857b1c0c1bc41f18fce16ca042c671061602140f8838f084907c621a8433010a50dc0f8830b0a2608b433887ed0b46058415e82e1004e10bc00a84310a1e04ec5018a07096e257c47b89390e4a43842af8e8d13ea050c97e450f8ad602160f882bd010a0ffc4fb41f18ce2144c3f6830b057a0214170850f27161dcc47b8add11ba167c9d983892eba07c22cfc30b010a050c0a281f08a1f19c428987ed061610941c79646884b0af41f0828e86170af43b980850ce20b8401185d7085e10c421984350616167c3ee869312ca2b8456e89891382143c16f87ed0b0a08c4a29926f24ce493c8dc895f15b6195c47b88f30de22374475852903f215c43af84250a1a04d488c4693861615ae1f682bc86170af43b9830b096f12dc2c28593140d12de505858d16790c2e338830b096e144e15e808507ce2b8225bc2e10fda257c9c5823112e10c2e25b830b0a1f0af43b9808515ba2704263945315b512de47a884511e623ac47b88dd057a1dcc042867105c20c2c4b28ae113ee2b744e087ed297a514c3d9875f0ec62b6c2928425096e1434b5d44259272235c33882e1084a1c84289850f0c2217a401e93ba8a3f00cc58344b7886a10bc8ec430b87ce0af615e8b51057a021421984350616162c90d43938866) (q (ReplayFast.packedGroup 6 0x1d8e1af898d07de008400984bf87e2035a1afc7f5046603340df82490496559c18a87d50d0a1f3c06c8213042e53c4a8188a5114620c4494835f285a03dc05f8073097e2c8451e8acd06fe1d8a25fc2470492092c35296f30c5619a4b7b96cf2cba285a1afc1bf2ace1f54a78824b04920c5410980d90f9e1a144c9835f1345033606682330ee61fc40df82470492092cab383150d0a036425f942d2a065bcc05f88a5114619a4853883112525974531933b2c9e1a9225fc1bf2ace1f3c1258249062a084c3ea94f101b21a14066877313260d7e4c1824d04960f644c38233097e26ac1af896f0f0e1e2c4bc866f2de51e2e06a965c8f0f19a4254849726fa15fc4cc44bfa936540c45288d1097e11ec2c2961d133103363b987f1037e559c3ea94f10f0e2afc3c581bf2ace1f54a7880cd157d1e1e3c381be8ee706fc124824b1346559c18a87c704161dccaf58b028ee706fc3b98b2086bf1d74119840b0b4606a47ef859511e62564449881106be0f323c7c2470b9600842ec824b00260fc41f783f301ae285c3c6c683214d1e2e1248247056e3c7c04c8073138a54743248b0a819b091c124837d07660ed44e280cd16151e1eab3824b04920c5410587c72bd503362a9951d2a2a01cc47b82bb127203323b9c0e10462091c124824b2ace0c543ea86850f9e084c10b94f1159a1d8c1be8381056e02644ec47638fea101c945895928e622942c1853f11a2130425f843f08f614ec2bf8b31167e1bec0a58fb8878f0934124824b2ace0c543e7965115c50d8e1e3836106c64e1a397c54d2c011c9607095528e2b0ef4bce46ab8b224f5a34fc59529351a4e34f93eb1f0d19c63388b3b0b1a2822338c5930b0a281232bc22b07160072314c22f2365176e1c597348b3f236c4aa41cd8df6265a0dfc59f13e206fc52581cd152e2abc4bf8a9d018a5f022cfc3ff0b3d174634596b28b3f18a455c85db039a2a5c2cf8aa50b362aa4a8889bb0b9304d4b12459f9572174455c81cd152e17240df8a4b0b3e3db2314c1bf1496073454b89f115721fa42018027154a06ac2c78a0f12fd185e123824b214d176e0df80130042035c1ff81cd152e25fc05f8ab90fd25c6c45288311552523c54e45c9839a172454b45d18b0e2aa22e0c6692cb906fe1fe8ab907f627c42e081cd152e08944a288a7037d17061fd89f115721704126824706fa0d641f18a910352047c0e68a97044a165c0e5884b037f06fc55445c18b820fec4f845c9845e25fa2e0c3fd15721b240e68a970b922a942e885c08b93073454b8aaf07fa2ae436487f3004e2a443ae85c90f1217464a888a71fd117062c78e6e839b07341f78a4a839b18a44dd85c1156a0fcc1f88ab913e208840e688f5266a2aa20e6c5c1156a0fcc55c87e307b62a443ae83f113e2073450e83ad0cae2a3431489bb0712174412388951262517c3c382e7226917064bf8249155e0b8c32b8a8d049a172c01085d9002617041f9973d15721a0c4f880d70cde0314852835d2175170612381cd143a2abc1dd82e30b9600842ec824b00260fccb9e8ab90d06035c86141cd8c5226ec32b8a8d028617441ed8a9104920e140e685db07e65cf455c89f10ce21a4c30b912f023e17242e046938cae2a3431489bb070a19c4b9e89f107e62ae40a183db152209241aa81270b2e437414a85c08ce35cf44f8862913761744123915506aa049c86845db876207360e683490bb5073631489bb07e60fc455c81cd13e1195e1cc824d04920dd41b987c52f0518a612682490c525f9c54646299e120fbc55a83af155e1fac2e883db15220fcc55c875d149619bc3c389471126172c2ec868307e247441ed8a91049227c4aa8835d2309176e123824905225e74a244175845202040ba45d18ba227c4b9e8ab50da60fe455c45d18ba20fcc55c4367af7e0d9a2e8c3db152217442ed89bb044218a408f83ef149617249d08849129e175c55746298d920ec430bc24d048e0d622edcf090ba1175e3f298108ba31b4c55a41cd839a17262ca8aa8839b088455a87e307b62a443ae81a9049a091c0e68a1d075a0d641f7811f149650942cfc66f155d07361108ab50fc60f6c548824d048e09241c883ef149607342cf8a8d2c220e645508359028a59fa2cfc3db15222ad43f1822107de292c0e6859f0b9107363ae81a9107620f444988451262517c0e682e90f151726b5e8aa88b8308849f493a08b3f02044bf41bf844e165447f9462804f06fc013456b845a153c2db45218f1e1eac3c64513844255442ca88972c6a23ec0b681f08a1f08cc345801c89971cbc39c87de886b44fc276913c8867184c2f582970c7510c62fb85e9228510be879878521e910963ea87c70e910b8637f8628856b438452286ab13210a3e30b910884e71404275924e82f713f427d84e724a5021e2c685970b2638b2042c227044a088c5e34027849a092c3bb83d8804705a40b6905a803b1fcc7cf4015802a009c2e0828e802b267c013828f05c2005447e80850aba2754115980f003a17442eb85c90bb629d401196b9114220fc0be807301025cfc51c4027802a176c2e485d70ba2009c1f78a74804f0b8400a88fd010a157401383ef1371009e00e87f105c2008c01381270b2658ea013c0852e7a27b400ac01d0046021413982b5002a1fc42198027051e021c518973d028a) (ReplayFast.packedGroup 6 0x6c5a78a0907ea0f7c4d78a708803009c20083f9141110064ce89a3004e006c06f868d048e092c57e8a092e3e55ac2008669017e429c53840cd80360fd41ef89b112f1009e4ce80271346088c44480cd018a26b2066c0cd14e122264d18027019a2224111801b01be249407a882926364ce41f98a5d058a2b4a492c0c514e1222600d80df0fe6266c53840cd87de2bf44d1801b01be1a34b8f80cd2ad5009e1f18a711346009c010801b01be0314ab583e707b62c4a010c1c10036091c010824b002626ac1f583e101ae25e44c6888925e5009e01389a313320f8c49249998036268c34680df29a20f8c53849258fca006c4cc89790eb6163c337892512b926ee422974887db006c1f684010b3a261c4bc93fd1331268e4d18a0d13760fc458149bb968e2c844dd8b55137b1644a4d49bb80360fe41f6840116062b8c53c9503058a3eba4d1c9a3168e2c844dd8b55137a2c0c4dfc593293526f600d83f707c229e457180c52ff526eea7d8595018a526c53c83ef160526e63698127206526d615d8a1693634f7c4c349afa7be2b7a4d6c01b28ce51144188ae9125a25724d4c8db0335269e2fc868280df299c61285451b0101ae037806a933f190c31e85e093370314a164997836a07ba332c0bb0cca0b720bec1ff02f926461ce949c931308c4b40498584624f024c1d5e1088d26063ea87c70e9525fe11f95b4917b22f453046db8c3e09242fd873725965d2c33185e08b3f167c2694015802a1b6a4bac0152c0925ce00a94de81f3005407c463f802a18fa3b7c0150edd06ee00a81ba92e30054b9041b5802a06d24b6c015261d25a600a974292cf0054a064965802a5a1a4b1c01518d1252e00a966484ff005413f4947802a590a497c01527e524ae00a9536825b00540964909802a4c02482c015268d240e00a92c091fb005499648e3802a4aaa46dc0152551225600a92ac8053005401445e1802a1782290d4590a410d9e450889d110e224c1b3488d911a091c12496cf2892451c46d913708da4dec282889491b722341239147049251242868895868e433a446c24704920d24a24488ba34e0a5c8bd488587de2632439c873260d220e3808f050ab60d543a648518c6e5caa425c3c112924b1a30bc2270c2d210611389c88bb3153c2ec483d845e107241dc7e92e3509ce27e827290171a3490948098532577a401c2332f0d0cc62ee83308fbb1fd4b3b47af939e3b623c7c76b2c391e362fb910287470e8cbe8478b8bd64bba3c3c2332f211d5611796b882ab0554bcb47158fea5c2a2bac0af0ae903a600a8301003603a237cc40b2a351ace11695568ce3089c9cd46178fce52822ecc221276106de12281b68ba70df459a45cb882e2fc22e0c2210f5d148e3f4962289870e3cac243318e0e0cc225fc22126690f561c094ac879b0f0c8949135053240da1e3c7012d910f16346801c86c3540c98e8308837f0f340df83ce86bf16a4466956f1022148c26141bf85961aca00dc01b037e2bf4010801306c20d7c25f43618036092c0df8afd048e172c2ec835f14e2429c1f9868286bf006c0df83ef15f906fe0df801b163a091c125835f2ace26743428b47045e5f0449596f286bf006c58e8a71133a08bc5a3868b2f825bcc066c0bf0b81006e066801b12e608c41af86172d4e28a200dc0cd06be0d8400d83c50c565aa41af898d15de2b0458143c5848e0924b6780cd06be0d8400d8247049201cc239912d28e626345778231078a1fc4581401b8036091c1248013078e026c2398475077a44b48c443c78ce211c482d8247227e092414a918086c30334bce836106be093412483c71452290ca39947506fa0e0c4d7939114410f1e12382492d9e0d841af8247049201cc239912d28e626345778b0b046258b41e2436186be033412382492f3a185c338847326f50aa62ee824d0b96176412485d32c220aa41ce839f13bd0aa612682492c2217742e585d90ba64e4415489de86bf03342d1824906be0f54118836115de28a40708b030fe21a2c1e387870e2a01cc22e86f926762c2c414882f28521dcc46688f9157e2bd4a0a93ab0816052c37d847b0b0620444838fb9034a1d542bf8af88f0f5e7422d87730a822bd23b9c1532ead1c56066835f06c228a4338c24704925b3a1e3c54f13890d8633883d50462168c1f781bf16420384ab383c70faa53c456683f1081229e412680210492004c06b8a0d018a06a442890a306c242a2338c1bf07aa08c4066824904961fc430b87730e2a02fc25584ad09321e343c7878b2ace0c543e780d9042603d42bf882f11f219c49d547158ee6185c1ea87f1037e08c4066871507ee1e3c3c347158ee6185c1ea87f1037e08c406682470492092c3c6878f07ea5974ab383150cd212a424b86850f9e036410993d70d4615fc4968831279a03dc5fb871527791e3e00a81bf14c614fc2ee85cb0bb209242e9824b062a085c3c7979d08b60ef4b9389b48f1f006c123824900265b3c9de809b0df20ef4540478d837e1e1e124824b2ace0c543e3820b26191dce2e585d905c60fcc34182470042092c00984bf214d1d8e3f8868b2796523a30bc0cd0f1d0f561af898d13460fbc4bc82470b96176412587630f1a0d7c4c683ef12f21d8c30b87f1037e264c34586690d4624b447d849707de09241fc879712de5f644cc83d52c39)))) (q (q (ReplayFast.packedGroup 6 0x243a38f5d1d4e23641518193135a4d7a3a3c74708d6524c757400992f2066c7978e45130e021c7ab8efd010e3d5ca9280310b5a4b6c175885f106e20944d881c10192032c004812b02c202042af870f0e8e3d7446c94789363021c7ab84a3010e3d5c2d593ed135f4b6c42d89190be2245ca078f1d0ca23fcc7c849ad8e1e51e24d5cee309ee3bb47b78e528f933ce47ae419b9e9e391479783470f9216b410d820f033526662e3864a8337066c71347c9933204743e48eff1ede0d3c77684ed1d4d1f263e487d713560d3c3a48467133926ae3e487d71d4e05ac781846712ba1d224ccc7c90fae1b243a484671331268e7768f711d3d267678189991f623b542748f711fe92666781850109d63abc7b88f96932700c4a3c47138f9216b43eb8f6f0e2525767ae82a712ba3c8a4c6c4711eb904761a2821b041e263473581990b5a04724c6c3530fae0d143e4874b08e21d324c3c08709523d5a4bcc08709563d5a4b7c08709463d5a4b5c2eb2b95257697a895c92c31804419495d8062016c14a8088924b2da45b2854716d9247e9ca8d2d1a6924761ae83411ed5245e1738e708ad3187c2b448df8bf64e12419c65f259d1f467c88ff31e39120632085e0823b157c4194087810e04742798480823b021c7b7811d1f2e14243e848d39eba0a9c45ec8091f69222640c8e8e823b021c7b7811d0fa30d5475f411d9dae021e3e487d10b06021c44487a8810f04742d58087117a16142c58cd8917b16ac0438cd30b22333a444c8d311123dc445e850b1d4d22f676a85091179234e27884ef117b12947d848899fea141c2528f968def0164a2a421581c21a2c3379382823b1bdc4448f6f023a3c3476284e71d7d04762c18215041e1bdc0f780d30042033c10d8889067a3dbc08e802906920d4c4468f5d1d4e0a9c46c88bd0e1e234c2798eec91a700ecb7048bd8436083c9af808f0331223610d820f0e7a4d7c23b81989113160c10a820f0dee07bc753850b0a12129c7d84885811e00a237bc7c90b5a1f5c08f81e7068e04d41aa86f708e21d34419ce271e9d1c4e3a68e268def1f242d687d710321d2c713935f1d251b962c88bde8d570514aac44c38a9a4e2a1eac22b07aa55040a182670c565824261432d86925dfa0aad5f904f20cb412e825f02aa24144b946158df658322b3c6790cfa25a22b2c00f002e02dc04d81952da11476020939e88031b9436e85e087db15342a78c3487c30f842a6854f18250f8660785511a690d96ac082a512d50d8e09a819e86c30314a7c42c58ed655b211ec81f2b1d033688e928d221d02a611880f4804f1fc43524021803610344d1868d004e168c3f880a90042037c118823d019a5c7cab5950306c2229444e88a310624c6c49488a92672202c016805b0ca60ba42f28613053a19d448a891d122e21b4959881b104a20147558ea90112563c31d81a906c6237a11ec23101be1fc42d1868d11a62334a3d88791066248c99c830901ee03d4ab886a500b600b432985e5053a19d448a891d10da4acc40d88251d563aa4044958f03525f0a066c9a30152008416280270462006c3f885a30d1a4fc479080cd07c208f49eb96ad0aca159c1b2423d80360fb423e847f0856037c11e8585275626147938f0711e600b402e85e50c2223ac33a92e7122a1d7c05384d10ae10fb623f823101be1fc434693392fee21dc98d88fb1062248cbec80f72ae21a9401685e5123d0f8601380210462268c3f8801b290a16142da43658a7e10fc00d868d081a09341248eef0d46522c49686eb0a3a4ac409e836506f614ec56240cd8042268c05482c527e2009c00d80df0fe21a340668877125a4ce418495710d4a184c31585e52b4e0f8446192e105ce2014446854d0c750f8673892b72b4d0b1600d8b2715de0fdc1fc83e114c627fca278ad6819b08c400d80df106203d40668b2715de0fdc1fc8a63018a27fa066c23101be20c407a80f70fe223ecb9893f11e42028c2a080df0d1a0334491931b26720c24ad392bf25f1033634695710d4a5d6c95f9580804302a44d5802107e62632010c0a91356264c013801b13461a34a4d950304665bcc452889d1146234498d892928fe3f64405847b0bca0fb44b780210b12261cad382c5116a4af2054c9a3004e02a44de801b131a03344b78fdf11f224a44ae888512f102a64d1802700361a3411884010d5602a433786690036165479380bf01be2614039868d1f3218ac11887f11fbe518412382492cba26d2054c66f00361a3406f87f10c2a1c4ca05801b01be1a34118871310ee0c2499c866b0cda19bc3f885a3048e092431580a911a620cc07b80f500e60a7402d888905762582054c01b01be1a34389887706124ce4335866d0cde1fc42d1840d047a4fc4790842b0152017c492829d1112523c79388290b0e1dfc48394710dee1bd445e49258036037c2c889849113225c00d840d047a00b414e95ef2b1e1d7440f890b014e06fa389c66b0cde08c447d883111a2553407b80f5005a4fc405190028c2b27fc57783f514c5100600d89a30d1a009c06f87f10b461034426971f2ad6526cb54950306c219bc336877f114a2274451890710624c6c494861511524ce4405802d053a02843899456804f006c4d1868d133a037c200802715fa2d3cb8f956b0cd219bc05f965d14e1009e20080271346) (ReplayFast.packedGroup 6 0x2b468ef850d21ed2b36171945d15992b3e89f8e4723b52b3678a950d1cf52b2e8ce90ad05d24782564c5e90bca47824a3c247076609744a34ac7807a433a562d6531cc52b0e1ed8ee895831c1c1bb4a178e0e50ba505ca1714150ace1a282b28a3b01049b2851c957f02dca5248ef88b63dea28ec8ef0a390ace1598abd86a2067a55dc45b0a752ae6238819e956f4dccb82881693bf083410c81988ef3166c3bc477593be5ee20abcf8502ae402a3b8c7750ee2267a4efc9df271d2ad6686875d1a6d2ace024819e955f17fc98f4aab8fd61ca2554c7ed0fc638c2553c5f30bee59ac8bc48178c3e205a552c137128d20ce32f8fcb106625a43cf874c95430ca42014a9f861e0ada54ec7d50f8e1d3254bc61d29dd2a3e3e68a8e95271654b3c4a918cb21a0a547c6670e0d2a363bb95468a3b010496f851c95171fec4b7415f802e057a540c3d9080529e63fd87de94eb26c41434a718ffa13b2534d5f309b901a6034828c94cf0c0400d953f04160c5496486230d2a1004b054a63815e53d252ec5592ef929663fd8423074a59243ef4a5388021092525c703073e0c2a523c7f70fbd290e5218b5c948b0e74a174a4387022e02520c3811a1128f63a3828c94730174308939894671424286917294630ecc4fa4709a6961c242f0489991321852517c3552d35047608e854f0a8a37ea516c23113121ecc78c4a298b16380a4fbcdc713ee3832512c5850b223822372c5850dc928861168b62943f1644a0d4a1d8bce0d9638d836494374d3425a47c98f9240c40b6907e942f423c80b816d2045284e16b85e089af1dbc26b4a1189ee14348664a0f822a4d4a506d091213613d484a4a0ba11e4072504c1e50475281e11a81ee940b336c2c88cd69407140c28284ff24bd1c1e38587070bc124965ed8924940306ec2bf45318a6203aa4ffd11f24b127f633e85ac82bf007c0af47978f2e1e7c27649f78712314a4fac20b042e27240cc49f392d21d2a192c71b0649035e05680d693e3189485b45ad8b5a1a0a3e4c17302d2448231cc7cd0f861d2a0cac0330bd23ed430886391e221fac0ca406d815e530c057878b03ba01b43e445ad92d216b20cac5e91dc9061e0ca818711111596a8380b30ac927b61cd95b0836b06d410e4527821e00a2292c8f711e6237447585250a4e1ecc0fc857093cb1a2c7bf49e3a28e4a7490749e1972e2e4c1c18b9e87af10441f383d70ffa1f424efc7970fa107d6aca95fd03e927768cf91e893b345048d282e7240d2756a9791d0820f00dc96b81068fa7225429b4107806e041a0e8c2eb0ca21f4a05cc65103a102d605c80b50fad2746ae3978b103d273e3b7857e891f06ec24780bc939b082ca2049cb8826054410e49c9825e04dc07449c5873a59ca4e0c597054d26d6682838d2b6526c6036806904390c962f38324935f0114be549ad8e02156c3a649aba64a56c41d492d8934702dc10e499d8eba5e224c6d147130f4834151906292f30efc0cf427f873609fa4b7c7010aae1d424aec45d08e614ea48ec91d12ba05cc0b590d092bb40e40b69026923b5b14820406b8be2094a004c00900d52426004939e8a3b002428e46db80121b6a2b2c0090ac9132e00484ca8cb3002432c48fd80125fa233bc0090ced2366004978091a70024b45488d80125d42444c0092cb11b0600486c090330024ba5481780124a423efc0092ea51f5e00492d48fa300247b947c98012242208ac00902290c4e00483128f170024972474780124d6239ac0091a0d1c4e00487348b5b002447e45ab80124b2a085c009021513b600487de843b002410e449196965b4a153c7e32c41083e112976f2745066e11a8f3d033904766298541189d021e043854f2b85021e6068541181d0026107811d0012066c23a82a71fc613dc0438f57103212ac74942a7841e066c08e8f6f1ee240042868ec4843701941579418841f00240438f57095611d408e8437133a13a47818f6f111104764b7811d1f3a066e2398008823b26740438f5712de04742558e84823b047440c8475001104764b7811d1e063e7208ec96f041e047440c80350335083e05180a10fa1066e7b7896f1f2e040c00484611f160474153805f09223de47ae829b048210b43ff880d10ae21a43c58a61123a3b8a08ec47700133914004811d053e391c0cd8031010e3d5c2d5896f1f6217d412b885f104a12ac25484951d0a3eb47c882eb135e028ca5980ca8337002408e829f033625bc1078e471f39083e0438f5709560024107896f023e11c446988191d09083e0438f570946002408e829f1c8e066c08e800906fa3e74757888d02d225720cdc19b0a7e0474004817312ba0df410d820f0342021c7ab8f6f053e00c42d687d70b56389c56a85a11c8e1c4c2588455095e0fec03784ed2b565f3473b82eb1f8913b6004811d053e00c440b88592d7e3b442768fee8e273e5c2768eae8337021c7f28f56823b04740438f5703363bcc38989a309d2128c7714713823a066c779800906fa086c10781a10e2613b4776419b823a066c23289aa83371d1c08e8e9f1346066c7ae873d08d63bfc27a8ee28e8f2634004837d043616b4107819b0332157a0cdc11d1c7e002415288d90c56021c7ab811f103239d42588ee31e22234c38d8efe8013047476d819b1c8a002423887c880133914018819b1e5e)) (q (ReplayFast.packedGroup 6 0x43a427b91c8808f12940238a330dba0084145873b008e28cc36e80210f0a0a2c8af84db0c4e4dc43cb462789b6011c3c2915f14661b74154802105160b8c5fb83711096189c4ba82e10c1655ccbcd9353010e0a8437f462785160b8c425878506e22fdc023915f05522fc44b8804305ea4b2410b85652e4e44dc150808689b7011c51986dd00421e1414582e300ce136c5fb89750896189ca2480869467011c3c291248e635c9439891db0a0e47f2501d3e723a527f650195a321ae28cc86c478585160b8c25284730f0a0d341a78bf70952159487584ff23b91e1623987848f2f0b844ba4785894a342239dc63d12e91cc628084fd23b91bfe21a90ce8acb568c212c503219d0f663c2842f0a0a4822145c47505150b6656687968517129459680470e1e11cc22e842522be1d3c9a097eb0dc63f2cb898e6b09520a2ca2482d9213a44a4a35913685170194305828b26ba299c1ec92c8884b011c22e8473094a2cb401085650dc61fdcb6484251ca61f6437f87310cbe27f22b2c2a90042011c1cf845d08e61294596971326ba1cc432f945d0aca1004529897300865b5a398c70f05b23b64684873b0e6139be2e386829ca70e7c03289f10e6a4d74b6485c32e1d220644091de9c8b32147228c889c5b4954ad1916a958739bc63c4047808e0fbc56145d38ba65ac48e7871923a52b0e0238e2d15860fccb8997b9165a11cc252845d1ca61aa41f08e2729ce3dec9ae4ac397e22b0a737cceb19e2185c6704e6ba16a450cb74884a9ca74b1c1b84e4f9f0a4e044ba4e4d990e34ec69986171a1d391663e951d17d52d5e374959d16ad38c67188e3fa15a00d48754e31ab4600e484e4ac387de2b0a716c4a51a2311cc6884dcd871e34e2696c637239d258611081270b2e5a4a440d17f052e44da425d1df2b46450a023c47308ea011a354c87d17ed115e723913e850b0a142f04047894a011c17c8b2c86e34714ad19134808f011c22b8371239647fc8ed8e4f227d115e5f88949238a44d4ad18e4705c6212ca2489611dd2182c0e7437197e2008402383710086182c19d88e306e50dc602383712892544c6944371808e0dc41968e2686e30d641b7837112ba389a023c475008d0aa60089360808f115c17183c105f20cd4154867b0cfe008438395170136011c5fb42a988ae0f04154867f0cf60f04713815d0e0e257222bc457165a0f041ad8349066a0d1c89f9203237e43cc2fa803b02021aa471e888126f622c403284390136011c8ed44578782115c688c3491a130d1cb6b445788ae2ba2683c7e90e49341649992bb2b4d0b9689f91a32162250c90042d985b247548ef917f215a184414b96aa85b30b94ad1406d85b201b24c9c2a313251aae2a486aa82ab0e6c0aa4883876e220a5a3c7c5168d245e2f8891683e71fbc0f94973aace25ca481c02112052d565aa8f2c85270a4c7964d0385de592a554c7eb1551336e1139336938b05444e244c38fda130a66cc09701220084014474784ce1d1a66bc5a7299916fe21590de89a316fc26840a78486029a07fc40b01fd1ace3f686b299a71fac9ec46d18fd61b42635c235210524aeb1e892a95d743a48e2850d23a50f66109820b03de0f62445c72b17ed0b965758e472e020b944454c6987222f2a62fc50d23b92fc6007936494272fc4aea8a12986b44dc8f082eb2159306686790f905d642325fbd13f2b46476a591cb2320d5280e5fb8a0322293036357887097ef495492d850b22192fc61ce892a97bf0e74a0f4865a3b644fc43295ca96cb0ddcb1e88e295c72b8c5b24ac1958209241b94bdb871e31fa5c0c38d0716317a571cae307160e447064b659a3634d41c78c0e96b31f8cbbc4b578e0a14d24fbce4d13ed045e08b821c96ab041414c8e42852704141498ed896a7331c1c38cb296a3342c67e83831a212c4e5898c589483290460a4b4f961634dc6078d1b2ba232120bfd49102fd25163f48c6b12891f6eb3180170fb514e644a853892a71f9c4a985b4969b1dcc0a9855b08c60682384cc251b160e3c6b744ed8e1213b25a5c3c322692b761448add050d2d268a89036968f09243e687070e692d164d8828a9683433c14b90da90cb21948e54b3f8b2a364a59ec38b06fe306259dc22508392ce609a9772966f0e2ca394b35a8e6362a599c8dd0c2904c6098813900512cc60a2943c965f4c6c9e84b2b9656362c2a18d80965715342a08d84965304dc0978028964f41a46b9837f1aad2c968a792370546419a591cb231ae60e2c6144b23871a0e4460e4b2199c630041c08cde963f55542708a8c8e8f04143a34b1d88563e4a58dc211017a238a587c4e105691cc63988b0e96330d541914b139a420e146e64b0f8cb21002585cc0f1a360e046814b0384d24f4257ec5930b22322a57cc4912a71223644694ef0bc12bd69a9858095e746b485e82e522992bbe85c914705ca46aa0d1c1a320b12bae856913705ca46721bdcc8918fa0e0c63f433786f20cdc1bd43d988060ca41ec4a8186762a02574cf7b1c4d2b9e2e185cf0dd12ace559896695cb0e441c58cc685b7198c16d428f88520a3a571d6fd18a52b8669b96a91a41104673d8f5f05d63b621e9c41107a616ac389835895bf1c340ae8379066e584256ec5c32b5d2b6e8b682a520812b666848d21070634f256bc339068a0dda569d69523c1) (q (ReplayFast.packedGroup 6 0x43941aa83668dff340433785451c510d9e2338a0282971bfc56a87030836052cb8683f318a5052e56a87010dfe31843818c3f029631b437e87cd0dc61fdc4e9972f0b060ffc1f383f317f2597c6248c5303521fccb5c820f06ce047c18e8359058a014426e912693a71bfc4e98ad50dfa19e44cf4e31802209926e8c4b3258d2bce74a850115e5311627e92308dff106c56a87010e061bfc1c28a798a8a374237fcad50e0234043e686e30dfe5cbc2c183ff07ce0fcc08e87f314f205ac282906c94f31514154820f1bcd1bfe56a86fd21ca19e41ff8025133d148691785192469107e7078a791bad106e1f08e312aea106c3a786c90dc6021c52087010cde1d443fd854f18121644290841e883755d420d8e6f15a9106e3158e310836116c74286ff182a302c2c88f068dff05cc0438f7b148208c4a1c8c45125a20c499d8c812e7a1bfa718c41b1c621d3c04387010ea21fec1968b0a9c6318ac20d8c0f02e605c46998d231d0a5ce47188e8d1a3538c66998d2326764dfc622441b9d1e1d3c36486e3010e55d438087510ff6106c5208e310a9e302220dd575181e34dc68d822b08365ae2747c62b1d0a3a3c2a78c1118161d8c7d280c5181254f45f54e8f8c5634cc691868b01c23e9468d87fb276a3214a688e8d87e634da742cb890a9e2d7273bcfcb017939d614f907c9ce34e145a54d299a524e3a737c701010d39ae82d829f227d394e35f89049c8b19bc8274e3f93625062718d28b0837227c498841a9c5b4a8cacf97269c4b01348724dcd824e464a312d2d3254614d429b86252b3d34a630f8b4a988b19bc3504b21af360a1c992828902b653ba574c68d2d592a3e33791d094cf58b471749098202040c90b40cda51a033427f921e819b4a3492b80cc90cb20c499d479f9c5a4564ad18ea08eeb175473741e19c26161c70241d7808607840eb89088e93155c7bd45ad8a9e313219bcdc71c0637ec2cf8dde85df326c0d48d60855333342a28bf88137155cb9340678bf218f42d640658d1a1a2c653406383761602015c475005501062e285f90eea1e7c341402b88e611a403282a922be00ac020833701aa0bbc04d806705c2018c9a0874f2e4e0b8c01084ad09321d24681866708011d26a24874885530cdc01580410552035409d802b095611a403282ef14ce00ac020809b00ce018cb9382a91642021c44096d70dba4d4c946451d83c6076410e433788e600ac032833715a214723a4c08710c90cde03283370fb21f2c1a4874885df00ac020936e80cb11a403241178faa2a3a089c113022d019603283ef00ca103c19b406580ca00ac57482ef08263be2574c06500560f0420982efa6c601040e981dd12110196177847300ca2524492406585de00ac020809b00ca018c20983732a262ba41a0897095d311cc015804101360194a24833705c634a443243378a3a00aa177c02b0082026c1e0806300ca00845748c45066e0bec13182ef0faa12645474c4595d20b8c239802b0082026c03383c11ef62cf67138bf6964343cc8ed850923f92ba601583c108261472568c7d90f961d42529c6010cb21e443414a418a9e3052517d0eb09de43c2495c7f70e95244e2f4957d0072244a492d1cb238a206628190e88d331a6440c45778aee137a46cce3f007a00e48464433886617ac766431391b2533c18947958f2a294a446c7df147905d641f81748d4f1a9c44648ada3c2140c87c487f87160dfc62245658aca1092425ca4116251cd6b428d0a850b0b54142470b8e0624aa305cb3d16410a2e385941c805711cc234802a808f011c6088dcd1a39011ead097a0805711d4517828b008e00ac3fd923d0e9e4d043a8873506a61c0484f94e7010e2662015c02b0c151c961a886e186a65b5a305c45d145e011c8ff90b123ca476c4cc8ac90072184421c88ab115a4acc402804523fe472c9b8809b2302015414d863b04ee174c1ae911a80570a2c1f7802b26e21174517828b07e601cc4d785d31406389c7bd83f106a210942b28cef1a6a34e469e8b8d287239122b2c29b05791096568920c857b45fc86d850d230d00ae22e828b008e28bc84f884b0e3e0fbc37083f3005651246778d351a7234f45c6943907e23222015c71f00ca182c04d802b1ca610e445988611e8e1092145c45d08ea28bc1548565008a4dc404d80630e4a1d3c36e9727057a4d4c1ab828b187a476c89190f28e4b011404d806300aa4dc422e8475145e011c0398ae923a242ac8e591c5239e471c01c85ef08721844455880110fe112428b89251a5256e434e86370e4a315c2a48e0c95d3252419c83728acb117423a8a2f008e427c425899915d21d3c36e8e25008e28bc84f871f05c60fec9b18e310aca394e89b91d505425762712c9991096427c1548e25010e4d4c0379449054244f461a860b09ee433a712c99917e200843808f7b0f5a010c6888b210aca0a8489b4d11986a140c60c4ae988ba2ba44a44d0988022a7261ec11d010e5c341c5837f0a8230f259ecb3d1a9e0e1460e4aa195420d62680cd012df631b2680c5451c492cb61a282fe94cf0d34b6b4a538f9a1f0c3a44a33aa5a306428289e2945f11a46884999aa5a2fda425d35b109525c623996d68f2f0d24b6b47858b9e266239dc4ef24f11bfe6058d0107023452313c50d2389011e239804689b75abc517428ba38a) (ReplayFast.packedGroup 6 0x453c9108b251c8d08565ae8b8d071e2e120a5c61f2f91006600c83530295006600c821508360af481a805106a2159215ec0190296014419c81cf839e078e9518478839f4b64787414b8c3a006610a841b0032052c2fd938506a60f0a0a5c2150836052c0e78aaf0785073e0a580192f3a17141b7821508360f0c991800f2f1a01440e782bd2b1225220ecc3871881073e2ff833902e31c1c1ba414b883608541b7801902e24e142fe85ff0bc617140a5841707b60fc439b8f1306b62b4c829893b02e60a7c459914711221c741ca414b86de00640b893850bfa052c0f396d68297085400c841b029618ac0239565071a0e2c5c0975917f905c69c285fd0bfe147200cc693155e0dbc10a814b08362d541e182490c3e00641aa833d0dc61004385852120a65f7c14f8329228a3404337854118cd006620d82150d262abc1e18afb153a00643fd973d0fbe1cda00cca9d083608543498aaf0786187c1248b5500320d640b881e303b226c471f828d1ec20cac069802882e32a7457d8aaf0e86100c5508171039e5f1a3a1c61f148e38b461e4019955e0f0c30f804903ce006239bcfdd2e9d1a4e34980510e491c2e0b9816d20511a4e349824b042a106c5aa83c30c3e1c2c399c52108011c2e1b784670a390f0e1e18b488b571cdc36e870b0b561f4433084008e17092c331899e8d270dbc10a841b0e161ccc1a8932306a6003454e869305791cce1b790a68e170dbc02890a6857b4ca414c82bc8d274e94a0c870329b62b5a0acc15925891546830903705d6406a28ec9e30a0230d21e9d78d2dad0dbe20d846716aa01041b383338bf61cb439b86e31521085610a836f0c3a0854199836f80a20d4c5754333842a106c5aa8551066615d405783d7169643a4b2b86db07a60d648e99583253e13e48e49599148e29641b7851d15410f5e2e28f1307b6073c1eb86598bf6192a199c333233505c644681712e9d154619989d48a43198433185aa86670854199805112490cce2fc841b16aa010420f821506664b1a20fc24b10650cce259892486531d24716421588360854194833327de0cfc02885508667085430e4329842a106c17dc3290e9d0856bc68215083e0bec02481e70e66466a17dd78d042a107c4ea421586aa280c253978d13aa17e41a88355042a3f2c6e884ad15e5085625683e70c7a17e456a86fd0e860d44963411382260cca0b8c7fb1541052e20d814b0a42085417d8ae30e161a4c0b88c6f07e619641a9923a82e30e440b88e2f0cde0fcc71946938d2631b4637863707e61964842829f22e91c2e571870b067e1f2463783870f3a30fa3e4c391070a1e746ea470b934e1a4e1c881731c5e0fcc719866f210a0a8482242fb8a42052c20d869300a20bec6368c6f0c6e441491242fba1ca0d4434942158a42052c20d870b15c6085417d8c6f070e30fc2e997cf1c4d1816b89934285f7181402682fb0722282c1f890be842b1f2410a8c6d18de1c7431b893d0f46390210ac17302da085448e47c98f92269e6368c6f070e1c7431b8c3f127a0d0c3ce493da2ee0a7c84347c987220e146ea833b0f3b4b64713470b8a42106c3858c6d029634b4637470b8d26389430246ff810208a453246938a42187657c841a8aa3389c23c92d9254514860a5841b0b8a14842a89323155e17fc007804d0c964e1430d86930d920d041ba861d0dfe31bc1c38c3e8c3b18ac30e8c6d18de30fc3f586f30e4624f44948cd318b51a4e0a585510bfe192c30d938508361a4c37f8c6f070e30fc56f8e268dff0e441c28dd506720dd2349c55100a2280a30eca0b02e20ba482a82df07b60f5a2a8c5210296106c2a885fb270a413c30e86590d260e44717866f1c651a4e20d814b0aa217ec738465998da19bc638461d829615442fd864b0c3a186c3c2841b16aa389cafd876b0f3a1f422a8c5210296106c2a88c6d18de1964638866f0d261c74844829f22f11a4e290855118da19645478c708cb3052c20d865914060fcc57145518a42052c34984672ad2154433791d102e6422428090748aa315447194693829614842e283ff07ce0fcc571869302e2247417582e714163c4c82a4693aca60b7c8cd4659af3a1e142e28b550bfa115430c864b270a186c71395fb0ed613b43fc8ae3169514860a587852f724e3c30d861d092e389c9c095fb04221e3a20fcd2908350ca61ab8af8842b0a84817414b8296106c3a7835315f105c63e491068297107c0b88329029631c4636866f0836085423388ac842b31b4337821502724c8c830829f22890066b29813b00321c2c146441f8296106c5aa85f92e1e58fc2d5846706cf12a4398421597f21f945b480c50446085462d4329829605c46388c6d0cde106c5aa91d118e231b4337862b0bf25c3c3ba89a71f9658fc2d583290e02196462d87fb0d161a4c62943298bf23184194836722022c3c9a98e3106b10d9e02884b3095e0d6474a84e1231d0ca69aa912708aa12bc622852082e3052c20d8b550c8618f41b3838b02e205cc0b6838506521bfc20f902906ae0d0c96c8e2d1bae39146e9441f8e022bec54e874d083e1fec7058dc70cde4b6419d87c88dff0e141c586ff0f920d5457d8a9d13a50ca6b878775134e58fc2d5841f13a61c043a687fb1b8e4b64195832925a60c746ef963709c63fec66149d3823a1fec3ef8a7886cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34e45c694391a7902ee2e98d35171a347c64480678b264a62020c253072a067a00ac0bb008200640cf82bd20f2092c7848021002a019c11a81330342125c4b24067804200541aa8afb153a019c33c8a80802b17e432f8fcb12d21fdc3a68a530fa20052125c4ad017700640208f090176067cbc6862b00da092c8538ceb19da2df46728ce30fe208c4345969d0d49092e00c8021049608d40678ab2849701b400c80411e1202fc05d819f2f1a18ac1ba83c51192129c2558ad309f6276205dc46700320b6411a824b033e04cc4b380bb04a60e540f584b485b300640cf8253072a010416c806d1e120b949a68feb08ce1254aaa95cd0e610b96315978d08ce0dd41e1952d096a160c17243c387860dd66998c851a360dbe4f28d228653092c39942e585ca150469593f919050b965c58b872eb22dc216cc0410032116c3b942bd841a08640d040418032067c036836f00824d249c793750c36507c09a85f90c325ee4bc6862b095a0b646758cef19c6337c67396ed057901060208019033e5e34315806d06520dd485388ef19d633bc6738ced16fa151cbd582e486eb18ac05f88ef06ea33ac1e2cced16fa1d8c6724375af1a0dd2194c36f008200640cf978d0c56094c036816107a6115c0a99315152e087c10682350c963f742f185fb0bfa0c6419483150a3a33bc6718cdf19da33741c183c48a3b0584829919b15a65b2c1bd96ef011613ec9fc445786ea33ac6778ce319be339c1c1854723950dd648f88c880830dd4a2e804086eb00640cf978d04a601b41ca83d311de119c1ba8ceb19de339c2a3899886eb5e341ba43d386de00640cf978d00da0f4c9ba864b0bf617f420d8cef19c6337c1c191b688371474a9643d386de00640cf978d0c5601b41ba8ceb19de338c66f8ce716fa08bc15e439584960124057959311b61e2a1bac91f2a590dbe00c819f2f1a01b40b0823925fe4c5c0d0930d029e1fe4ba78785123e5dd4194d181227e480c8e5905b00b6557215ec3831e01094e10593c6839f5f8c5c6406d80da00640cf825315f2014419f81ce84a701b400c819f06a240d2036c019033e5e341eb801900da067cbc682bd08ce4e9c0cf834304a50af600c82bd00da190c12492c506de119c194436f953a1b744824329833e5e345aa814b0db6094e50193cf053e451c280913680db006415e861f2faa068411a806d1fba01c400b819f2f1a17149a4825305063dec16e90a71655094e15e806d0966187c32585fb04a600649a497d5034208d47ee819f2f1a14745938a0280db006415e861f2faa06841058249033e5d3ca0c806d274e190c1948e5315390ca6381861f04924b2409b8a1280db0af4a0c974f0032187cbea81a10416067c03692c90faa0ceca17406d857a187c32585fb096600649a4974f2faa0684105819f2f1a01b428e845b1ef62caa15ec019033e5e341e64253803208e40d0814f262e067c1298af900a2013413285c32685094e00c82390342053c97f819f2f1a5d3c1e6401980320ca41b7825306ea1d3c60083550045094e1b780190a4200641ba8cef003233b4675836f06522df4b9888f3119a0af423c805100323004129948919da2df4675836f2e6223cc46682bd1ef6339c37888f5108a224c1ed8ce1045a1fc42d18a1906520fc41f98c79158633c42ca96c728da2674a2f956f0d961a24346887084a700646768ceb06de0ca45be973111e62334129805108f20af621f8f2119c9094e00c8ceb19da0dbc5be973111ee24e4600906700ea0ca491b86330c5a453c129885710020af4228922b0d66112215ec36f06520af21bac32906de472c82d82a523fd0dbe1948019072a0dd43a7806f06de2be402897cf08f2182c95193ee872b0ca400c83750ff6115c3a84333a862336a194c61d06523d2c1ca8333083601441e9461d86520e5400c97b907e6148659191ca88af1c04037439588365e345578467065218ac00c80230729115682d82992301106e233832900322fda011d1cb004643ca1ebce6b23950f0e6768ce52eb231e21cacc25184e307c3f8868b0d4a4fec4964329803201bc1ba863d072a116c1944395872a5e3402883750032544c22d9727041254fc3058924872b0e5400c806e872b0dd431e801908b60ca41e6836e86eb0064395436f99d6153c600401980320f0c38791cb06de1d3cbf586e306ea3f2c22a905b239647fc15291db095a17a478883950d5218448c083412fbe47921bac3d720b647fc15291db1c8e44fc1ab86e086df00641e18f4b06ea0ccc20d836f08ab014422b436fa396476c22a978d06de43ca22ad20323b617cc82d80331cd6571489f441b86662a74125852086eb006482d91cb0836014422a837523c9106e00c841b2a5a5e34370441b8032106c8ed45ab849616aa290c65f00cd0f0e1e184a500320f5c1e144b38bfa4e1222bc4b310f90f5e02884a72a590f0e00c905b2396476c1e183d72692115a1ebd1db20b6472c1eb841b08af47fc1528e47227e0d4c1a896b121e6008c609441ba3962abc7358456878700647a583c3008200648c091db20b6472c45e91fe8787006482d91cb2302476c90085ef07ae0f0c1ca91fe87af1c94a9643c3955e23240578e6307ad0e56404893a86eb017489f96db240254b405785f11cc6556c879436f86a61434901432b964a2b6c1508e74857b) (ReplayFast.packedGroup 6 0xbe457c899387de19a4b2f8ae3127f2a0417c82e315e5247604789a891232474b93488d8e060b9243fc497160d152e3f1854a8f33379c2a28c488b032b9cace858087a306a41e844f5a3ee13d4904417b939605ea3b7c4672dad0b368d89223059a43020ddc1bb0b411476ac58b0b0a3a08c45748cf318060e0467a47638416085c4e4819c8e775c34b7c453d95fa2d3a139c88d04e614f234cc6490e9d02eeb2980bb0275198630086990dd109ce43f87990e7609cc4488e6d04ae264ca3b88570b7a49048638f49248514f63cc873b0ec651dc923853d24d9086e10d893e82ab00840aa4411959a1042188c6610621149e1cd876e849b0934293435f88120d7a0dfc7b3037d055e2e38156930710a44c1493f93be2ada2a5c54b127d2c962058cd696375bc4b774b138d0e1a244804abb8bf212024b1c95d15760b02383c70712c52c3ec028b98923b084410b891c960f1c1c1724ae3808e2b8cc0296a91a292bce252837085cb0b941bb491b9926326c64e880316e522363cc888d123609ca56fcc1d28e6309256dcd4f28e6354a188c3112c352b561d39704958709e4a89496385ca258a442c09511091e2e3e2878a81d3105407489c9270a113c18c4ac180562be2559caf9270a0f32557c2312c3d2a96235846d05811cee39d9072952f0e341c38bb08b7f11cc23882c0885f01742df41758fe610742ed88a103fe05d20adc5e10896056a1ecc3d9085e480c28591fc951f47dc87a84f924112a0625289ce8dcb09ec497458b8dca162a3e9c1110fa521fe43f878d22c2179c8ae4791876a1e4253cd0cf1c8e43aa0ddc1bb0b0114e6b2996690a71108621087fc891f451c8c3829520c5056e9c095fb0f5a085c0ad848e94cb3cccae58ed894b31ed49eb4a438a1a42b2514cd3d1a6a1654644458b97ca162c5ee4a05940a164c2cb8e32942714347b14a11a3b2478c27891dc941b5c442799714941700cc01e9026940744dc8ef82a320b127b6200836693cb568c8f149d393da4c924e7c34909520d1cb8b49cba6aa3a242e789ce9347572c8ea4903a28e572c8f148238a5a03aa3e7c9a3134d139e411958e862f139c8ec410f85c612a44fe40e9862e240c18a87d50f9e03a4087968c934f4504ae591dc9347450490282a320b9266e21f8f2093331a3448549679a3618a4691493d95521f9c3f88e348f3f1bcc72c40cd819a1e7a492c68d0d1633da48ec0bd112922f638c96e290ff1e342fa85eb24c51e6643f87991179246e151873a911b41cc43f82a30ec509ce93f888c82f705ec13948bda2ae4582448d5a30f31223692884f124c521fe8b9916722b51d8e943925d09ea49ea39dd07b20de13c483b417b82f61cec28387628e7705ec39d925a89db1f142764273a4ea09cc92f84e924f921f661d8c4718a2167c6274833977a2ed45ee859f17ad202631b86a08f9328a470747a1801a5d9a276c7cd0faa13b23cec23128c11e6628384ef22d11e461db802a8f171f343ea87d909d91dbe1ce802a8ec713c49264749871a2ff20bfcb811bea0e440bf4743a00e09922c0c76f0b010a3e35b828e8e6f00cc02d8b068e4b283450890c921950dee392837a8e67165c642472596a60e341bf8cb68dc31d744c446d9979a16545bb436184620d822becffb0afa1782360d1d1238a44d44b590aa8d6735bc6c583831aa51aa62c98eb48d4f02cc4d146938022403232fc651281d188606980cf11b506160c2861d9112530a10ac3891b8506860d08214839b337c6788ce119d20734673461b985658c46ba460597da0e0464745cb8b962d7a2fec5fd1849180e301838b070a370a301cc4706fe30e22fecd6f0702354a2e5d5e5172d1486675947319c514765218b84893b1b6448d4457a05a143484043d39c8e4272174d0f921c60ba484643c597122dc45c7861717050f0e5c2947317110e562e58cb317e60e246634375972e51cc5cd42e5842e2c6a16ccb97173e0e3c5af421f99c65aa467541c78d8213720d0c1a1071631a20d0cb63071a2db20bfcb811899042e82c829922fd02ee076810a80db2c9c8984041962621fc4254023a1ca1c2c01140198e8e2d1200ac019033e0054099804106c60062020c04100da33bc0d08ce319d600640cf811f18f2164c26188f511fe211445393a319c23fa41f38cf0808300640cf813502fe0684020801500da00640cf81c702a202ec30083430cf22b020e3c1a1002a01b405d802102fe06840208019057a01b43cc87910c021e8433c81c7123e472c8fe96ef0b260dea0e3c15309da1a9c3ea933d0c4105fe00c819f026a068400a806d0032067c08f82e51a6a32245c68d1f1a7a03142ca817f2a0506860108019047206840a7931700820054129819f20f20fcc55281c70c0a180c24e8e76838f12b4020c019033e04d400c8041033e0054099c3550e9d010600a806d0032067c02082e519dd01060998019033e0d4400a825300da047c83c82d906ea272c10f80411a6a347c6448b8d0fea540c4cd80c5114a07ec0e34041872a01049ad871f2a590e56464871f2d690dd61bd96ef06aa174c68f806717190b664ea8395233504ce00c819f002a01b498b8239261a1fe408f813319d633bc6768c7919ce0b645be413382660b961aa85d285b3151cb9888f5108a0b641f98cf085b3089c2ca824ba74258a2099cd351912)) (q (ReplayFast.packedGroup 6 0x18164ba956e82372dcc11886d32d0207cc3ae8c9307b6324207fcb730462578c47f88a70fe203fcb8d8c9281ff0fcc5b982312bc623cc47588ff114e03fc6478ca107b632443ae814717da1fec11c840b0fe2168c4418c970df6241c3458c9481ff051c5f680ff1e12139a07fc14717da4e9c07f8a470eda1dac6488c99023616144aa97dd192d139e6498b73107632820a3c0ff0ed2139c64f860507521c0c31f94b9028d18fe2a78c9a8c0b326c31f8161191e1d9c64986050a7a25623b3c76909ce327c3248c9b193a18fc65087e7045a168c3fd83bb12de325c2a486fb2bc623cc1ed8c912a5632520a3cc9b045a32745b995e311f224a441788f3263623fc2738769052218fc65087e713d6279c646868d028e5eaa273cc9b193a1da4a8a88ff114e15e464983ad09ce52a464744e799361da464e8b732a2a23fc4538579192623e441788f32636154c116835b299232343b3868d2672204c06f97ab00f63aa427380f48ed331e45b98081192a326c31f8ca10fce153c7ea463f9936058407f89e90a9e0fcc64987dd11fe229c59b8c79193a246c2bc8605193e18fc5234767a54a323220bc41725c518fe3b387690c7e292a4d3c38b0839208634c875180560052342c3a52f3503fe64d8685192a2dcc0708231134e03fc07a4685993e32743428c9f0f8e1f54410855d076e1d42342c685104320845f6468596e6157431586850faa326c7cc97710a79208664d89ed1042327a0a3c1472ae127b664d8c9d0aa62dccb9888f9192a20bc07f948e93971fc49f18cd281ff153411889a7267600b407087ed0b461a144f589e72c2a53ac47980a326362334260843f00ba272c5f694750102324c065881f25661ffc09f89ed071203fcaac49ed98f21a146478a612992277e4098c8c9397585447b88dd014600b43ea89eb13ce539464b86f10196580c40f49a781c21a143ea8829105e233447c84c12c2a545421f854717da539464b4821993a153c3878b73045a1fc434297312d5a23cc47c88cd105e24a435285e5134e32547ea94eb1e42523c03d80a31d32208406541478bca08b42d1840d01be204c99c80a901ee016c3098653005a028431d890d25661ffc05394f3028e213a4d3c8f9105e020499d8c9493271a6400a49758d1a32324b4c40f08262522167c653059d186654e861892cf288c7f44965ad3a202a49fc6d30e4e58021b6c03704a903b601895bc80c30184076428986da0a22481d09d20360a8c85a473598fe1cd4690487fadca4782363c7c50d8d198e33182dc9097326cb548c92902f2cd46b947fd89565c5a3e7c52f141d1d8e2f685e524191cce0a6928285170dcc145942e8d8b17c43628562851f476c8c091ed237e47948fa90f3240217bc3288101051d1a069c68aaa8cff028cbad467b99c633ac6738ce119d208cc7644661af4a4b6229ec53d0b26164465045f9954e4c9a2c5cd59070e364a29ecd8d0b2e326a28ec76b2be513762c9867089af4a2426b92630bda498226bc5e50bce4992218d53b23a110563e687c314a505ee3c3817a878b1e1c1e28229178d0f4e3798bb2878b1e1c0bd8c5286cf2f145e3858717990bf6549966085f310c489b85eb23bd0bd6b83914285c30f4c85642cd9ad6353c6b6859f1ab505ee1188a2082b7141c27791fa826f3d8c2838f52821f06a459240cdab463f3c84e40bd831e00aa043c681094a02f40438649004219fc33d89cf05c24d0424b82f90582025c04884a914020bf417a802112d21d3c17183550dba056c26e80cc817b043c1aa82f5010e0b840878a81094a0bf4010867f092e12a4166809920f2094c097813712ca02f4727817a859b12a433f867b021e0cec1fd82f905ea021c1708a812f260fbc1338105094a0bf41718669004208ec1b38e272ad2559496c84ed0a72258c0218211042e0b0455d8641102e135c18092c90d0a5c7c5b0858b05990d9e17c808705c21294148831585c65ada087c2e105f20b8c252810f0c0212a4ace80cc821f0be417084a5021d0b8604382f90b7e0a1e23289ce81d306a4b0c40878d02021c23a8087050e18f423380e9004219ec4f64287810e119c0748a8109520be42fc8ab30f0a0b8c1fd8bf706e2269c514871d2eea240a074c471010f1a0454080e9010e00ac2ae8095011e0bf417a802108ba19ec24b915f15a21d3c20082e112ca0cf47f0888d04160c62074c0e907de021c23984690056023c54082f5004219fc2548287082a1d8c9648315120a575418c42878ffa0be41718a650cc21cc2074c087005611cc54082f9289211a417a82e3004219ec33f84a9168e03a478b8ae7142e4d72074c02b012a023c4fe8189265603a414340878d02021a139cafd0e6634da043ca81010e09cc0cf8355094a0d9a139c3fb07c60fbc54082f915f20b8c334853f08ca0f1472684a912ce2bf43e7408787f609cc54082f915f20b8c010851d0a7a1b74252897508f2112c04396b68a7b2a0429e451d84e60d5419e860107c60fbc1fe8a8105f22be417e82f50cd2008429f846500a60f1433d893f10fe1472139ca8104e61d3c29ec2f915f20f844c9451dacbe14f45a7884b143e4a643ae8d0a84e70fbc4ef8a8105f22be42ab89810e1e14fc17e82f505c619a4010846508b212a449f867f092e09cc2708359139608441099799259214724efc53f1502) (q (ReplayFast.packedGroup 6 0x8647ac8e7b006e08347968105052e22f47a5429784ee04141338413081e064c33d83c08527041410c8f59026e39ec38784328433119c13b420d84ee0df414b8f59064a0c8c10c820d1d45086613b82971eb211bc721832505263d8c1be8105082611ac19f8f4b057a3ca438e817306ba310a106c277052e3d641498f63041a1c742358f4a841b0a5c7ac8325023e104c10c827708de08341be81991c8605a40828c4306ba0ce4794432585260a5c7ac837d04ee1f2c3ec846b0e990a4e14b8f5906fa09dc0828413064a1cf47a5840505261d842378e43057a05cc602835d067a3ca23b0c2971eb219241924405852e3d64192873d1e9609dc1be810504ce104c237834116aa390c15e8f2902e60d741588c04864b0a5c7ac835306fa09dc191c10504ce11ac23782b7057a25a214bc2971e520cf414b8f2906763a8cacd8404852f0c8c1aa829686470c940824297820a0d74751829706450c961928f6286473a8c082829b0c560df450942978c560df413b82190f96083420987d908da55ec7a5819d0e3e05b46214277820a3ccc19182971e5a0a6c3b08e7b04ee04dc751850d11e1284e1338219041a104c15f8e43033238da478c3531ec51d863b082971e5a0c8c0828a131ec623c4192833f1e51284e1a9876091e3284c75147619e6600e405f8323020a0a5c796829b1db210445299190852f3ccc19183450ec239ec0828ed9052e00fc4788a5390be22c49c94761817e2a9a202cf4509f23d8a1bbc56127d90c8e1918f591d463ccc28685091ec60ddc5298f8d1ea50c8e1a88761026e10445324277820a184c799840516323b64191803f11e204dc42b8e9b1cfe4acc1ae8276954f04dc1914a93820204aa0acc61f02b129d629695e88e2f1fcc59d469d8e360a9474c467388e23e6a24ec5e70d3a1c5c24e867294db030403a800a94c311c4b6b4a539e66140c7a54a1394263cca521ca4321710dae1b58a74948f545447b89390aa61fb4af886f32f7a5472514c68d06110bc682b91c5238e473c1788fb4944b173caea828c84ef38f40038276943f0ed43a749a78a0243aa3edd36b1e15055e2ea8156817317c405c4185826e06122c6c22b134d139e2c684e68cc7198ca13434d8b22287a08dc34d02350f1618787da82f705ec1e245dd84662aba29cc29115650b96b1e82e4804b009429c41578bba055a3e4ca250f91187609b861c8adb1d6c2c3856c944719a4a104a218b2a3f7c48d968511ea19a4161884514da0bfa50fc22d0a9e07c23e0c40b0fc61bcc3e04a118d4e0b72240c6470901265e148802a8d8b08d44cb468381ee4dfc01340f58462511c07a458f8c02021c34140b98146158c05c865105d60db42c786c493fb3b7c9a795aa93db0a9438f817326a127ae0b9829f01d91c4e33b87130029225602e95b72b010dde75184f71e89084e109820b03dd01a610b837700d11da60148009112a3cac3b449e9a6d2056a18bc9e9062e476a4f4c4ef09f647d2431c5ef0a3d1ebe9c285c502e11e9e5ed8c88826f04dc1a3835106aa129c3d385f91db23ccc71c885f116239ca09bc4a71e660d5409b476185221ebc05e82928cf711b415d460d8afe4da22e6c34f1e59170e8a090b305d6481a27ac29d10c63aa2190c761064252d220fc3b701990c662f29350851f0a3c284850323f90a3e87984fb21e903361fd8f090aba067c58b8235033a053c2348021012a236c04e8153042e27a4568874f22be5fc41f281c10e1e046c17c828f2ae64d7418c8f610b86173430684f5083e23642cd867b13d603348e291370542477a4f5cd112a5919ee33d935b285630d2147c9e90aba1d3c58b811b28920f9411a8021033a067c04a88db08ba11a4784809d029a054c4d78f3d11b212a4af4833d0b36125433d8d11051d27a62ae84751671279e21e805293bf5dec4d7c0210c4125d620584071a9d10ce01b829708651f3614685cf02251d1e3a3838b0722378a3a3cc4b071a311a29ac38517e5057e0af86a685131f343e287470511032e96d885f104a215c45a80370ca2028c244940f01961584a5944ed89da14d2467c20b042e067212bc5f500620a7c12b418d9d3257d475b9581119e573a0c2c18d030924ae2f582a300ba03b2198c70312550a16123826304c20b4c1988284830f061c5f8492188e2005248dc75d2dcd1f469fa93388f37234c11a855e8e4f54542a9872681eb03d405483c48f0f1e1c20e47938f361e4c37187d10c950a5602d829501d913d678984f491fb096c4a444f5957e07ba0adca1102b613d2441c6390f510db601b892106d9212e01b803120351db61488ac08ed314ec29b87c50f9a15fc47e47678086067231fc34703dd04e609c80528c0b0b0400a44e783564f6a0a3c2a500ba17a428f411b935e005207fcc9b028e2fb45b9823101fe14fc2a68541193e325c3b9843f192a038408d8ca10a7a59bc3458c9c8237051c5f687012ee103fe64e884b01fe046c0a393bf17d9046e08d8c8f1942051c5f68b730462578c47f88a711e64c6c3f885a3073a18fc64b870d2a26139c13380ff0c0a219c3dc89de81ff2dcc11880ff0ece327a31fc0ff193e1bc407f8c9f16e608c431f876798f2272c64a463f8236323c6508b730462578c47987f10b46212c302c3db29921814648411b994203fc64f8b730462578c47b89390235) (ReplayFast.packedGroup 6 0x5d8c46188b712ba114475945bd8b7a11a471d45bd894611a473084ff08ca3972245ce7d0916114422c845d141e3e6c2de8e4a8be7021c25a45bd84ae169c2d1834f06ae3ddc770871f02e63c8c47485548917095c2458f89094a3f0c249846708d23ecc7e08e512ec6232c43089d306ae3b9a26ac95d08ea392a245cf350926119c234836511722314bb18f4086cb56a44ae8e64850f0d5c12b41098d6e042426a4257850e095c1b28f650946119474b84fd1d210a1e253825786ca0a1c7b285bd091617cc7418fab1f42142c75683511dc222ec42b8257068e3dda45dc8b509321ef6bb28f8e8be7122c2de8f650a0e25a44cc83511dea17cc42b880112ba19ce22c8fbc8be7095c1a38f808917122c72585bd1f423d9427e84731f35122e2de8f650a0e26642398e60815f02c4057848a8b7b0d942558e7c89d719bc0628be086cb0a1c3de82e309d60d947d585bd1ffa11c42f990108b7b14047b24365850e3d942d3845108ce11942348fc320223ff473485e70e320d94a3b8f83068a3bea275c7bd05c63d942de845108ce11942348f4d09d613f433984a31fcd19ce2d484fd12b619cc45d8ebb118a23924adc5a91ca2399473095a9093622e48098e56917713f428285ed0b52169c2d1802d0ce63aec743973711861b4c45b855500ea1114759804f0bda16a42d385a31d763a1c45a86d30aaa058440f966903825692339c4a309263f4a2decf650b52169c2de847508b6256c3398e4b1f12017422288b9118a3aec45d8f8e92b716f422d84711eca256c2808fb692b700e499888ab10023d942de847508e225742808e5c8b7b3d942f687bd05c616a42d38a111f4e00e44d8933111823f0445588af1fae200448c84430b7a256c4e74a118be63cd245dc4fd092a3e823dec7bd1176119479a48bb8f7a0a1c7b288bb1ffa3eac228846708d23f0c8088e692b52179c38c8801121a3a6414882a300a23bea45dc7bd0b52169c45d8a0f1e6a119c2348fc11cca017422288b9118a3aec2498fd6941f114422d8fa691771ef445d89f188a23cd245dcf650f7a3d3445d8f891eca13f42518fbc91773d3438c85ed0b52169c2d195a90c2222fc45d88b91002218447388c5121a155475d863b0a0a13f40b0829113e211a47568fa103af075c9b149f1852218ac23c805125b63bac24d8ef493a70bac80747bd8be61ef24b9c973266117ce4d88f650be6230414389d31fb6141c24a900893a717cc4608039266222ac40095a91f6612542838fbc8f7b26c401c82870f7a11c42398fc12022399499892e912b91ef67b285f311821ef24d8cf650be6230422c89b0939f125480249b19eca1ef62808999092a3f32143cf65094a0a1c2f98669092e12a43de88c10a0e3f4a143c4ad0b52169c741828708ea116c7258f8900ba111445c88c5092e5d8c7c7448b9e36122c7c74287850e3e6c7b28fa70e3216a42d189cf0e9e387a143cf650b4e11c422c84731f4e3e2472585e706ca0a1c7bb49998a025daa4b9d2e92b5125a6283850d1d8d1ef63de85a903ee080c3d885a317a24e0c70e495d8b52169cbaf4567919a23ac26087b50ae10c2e2b3830a8c9717ec39e864a862727c4189491d801a005c48e48358eaa591479041b5826e20d2049c22f2e3102360108093011a06d24a2c15312ba4c523b3c153046a06d43b3931481f3116c1ae40b5816a03e2487c62b06b91f6e37187da91e319bc9eb471794524c7438b48d38e56539459544a18be2128245ec2b7002913ce54784f321e213c487d488981fe08941118b9691030ed418547d99e4600c4aed44f3951e13cc28591fa8faf43ec38d90f6830f0aec4e982c0806f00dc0c3436b806e0daa089c03702251f3601b87cc8ed300dc3b4415f806e057a05ac03701691a9e01b86a68f3700dc3cd4793806e1e4a276c03709d91f3e01b87ce817700dc05d41c7806e071a00cc0370031075e01b81d6865300dc19447cb806e2a4220ac03708291d8601b8a0e8e9b00dc51e4713806e26c2004c0370011132e01b84ca8cef00dc33b46e7806e234a372c03711111b6e01b890e8d7700dc3eb4115806e045235cc037235d087601b821c8b5711a4232801485bb0b741a982c085bb16ac32480370b565dd435c86bb1c9202bc17983531e260b7454f83db14e116ae01b85ab0dc90c3e01b830f0db51b963c297748cf716541138fdf263251b21d5cf09075517ae2ae819e87574e9c19d870302a22b5c19e83ab0aba0334bb88aa08b9b1a546844565806e1c4a27ac6df0dce1782257c64912dd06d601b8235036911be3728972886716544ac4413af1608f2208c38112890d76192846906ba0a44192802b2892065c9bd84110a062202208c32505220d74a2480bd168243da207c47303390d761ae8351068a0d4c2b28aea880b1564270435d88d20c96b67835d064a0a9414c918286bb5b3c824905f05360c961a293ee864756c496980ea857b0aac9c24297806e2842149c08d033109de64380c519d908662068998841b184c27a41378be217ac905410581be02a201bc20d1e5a0d141068f2d1d163b6401b8ea3007609dc08281371eb2184c10c8f452b363ca4357850b1ea612bc2588f5f08222c7424d8f3e843300dc27c8ea2826f04dc7a5846b04ed04de01b85051d4500de09b80371ec504de10685cc806f3b6409b84110526)))) (q (q (ReplayFast.packedGroup 6 0x3c2401583b1002a1fec12487d50c461a5420084710e9500e601c8033007e40622d4cd7d183e0e3c6b445a7845e08a460e4215acda0e3c10a45a59b8a378a2d1c73b161516760a295fe8af7151cb98455584720ef45a68a8a8a6f08c4c02452f980e0e0467e44efaa6a009a15ac761056913ae6c496a91ae1136647686bd2bf5135614790eb09fe476a265ccef19d630042a9852083ef07dca9644af884e10a49224003973e2e4c0018b9a893f306428485c2890b12ac60c448380625b020fbc2e303ee531446441f9aa5a5ada0b2c2310fda02042a983912a0a54649ee87bf03fe07e40b2408d811a59ca189d2af2e61006e180801b1209086624c866680330c4c00c40018002086223bc0010f811116000938688870004be144118002407a1b2c0010df10cae000956e850f0004a5f42058002081212bc00110210936000884e840f00044ab42038002242a0fec001120d07de0f3952c83e712bc03741dda2665ada0e9c1d3158e44da0e9c03f007643aa0bcc46708d20b02096c24d16c904360598ee882131aec01540b18e260a32057ca0d145e5c42014c4b5269a429a004d32f2dae14bc26f400587760b02001c7ed16be08b40a183890006548c5d083f9276603fa001c3890286154c1168b970006001441f893902f2142c0f94005972e154c47b87dc80070e242a98eb48003002400081f70006001400080031f8200a40578f391dcd000e05780030162116477840b1800602bc01480730162042422c832a8213391c4f840b193e21164001825701620d3c76140b1800610440fb40af815e14dc79a40af83ee000c057828708223b0a057c4ef000219cc000828708b21424759402980063d34000847308b23942004c45b0051000e0018503001100a60008f3a801300040fb80050a6e11747258a0f08ee000c0b585a70b46232c463886111ce155438f8f77068a3c8c770400383ee000c26c800303ee080c00481dd0052594c0c4818b06a211440578ee11c963ddc4658031053e21840fb84ad2d7e3eaa014c1f7040e012401084ef016200a40888109093e0d92058c20308a2080c12b81090d7a11349aa40098006080c0fb8443004202c408681d3001204b2086c003088600840fb80490a7e02c446d83510406095c30e82e309de11147708109093211dc25686bd26aa55dc0888f8f116a3eac3b489150be207f408644458a7e3ffc12b4109888a095a058c1f704ae02ac05880ad0db60d0cae68483096202bc7ca81091ed1120e2d485a50b4e15ec70b44438406110c228825703ee0124b3484459f2a0d0c7b4810908ed110e0f381f686cb15ecbb44203800207dc002c4a71f11000e27581f70956080a000c0011eb656a4002836503ee12ac24c8002882314242654005800214dc7d3859d2b51000629b800108ee230c45b84d4800307dc24c84ab06ca0004001c003000a3f32001c8b9118a16a42d280030b76120a002c4fb1fa500060fb84990b5216942d3895d088a110c00280010b7210e445588b5090a11d472b43658a6e0d942088e4b12ba167645c88c508ef07dc25684990f7a3eaa208c3650a6e07dc25684991f563e3cbb288c3116e56a423b8fa686cb0d9445c8801118a22ac2ce8e79082217ccbb285bc8be7095c76783571df516f673c82570b7a3bac1ab8eb88b7b12640fb459d8b521694bf285bb0bde120c20881f709323f6a29bc4a703ed13be25581f689ab56a426a8fa689b3129c75644cb89563fe21b2c47308e20d92208c4ad03ed080e28184fb1d8d07de2d285a30b52386c2758ea503ee10442548495040610dc73e8fed09ee17bc7e441f784ae10442cc84a9092a07dc27582031cfa16a42d186b717a20314ad184cb09b2140c1a98ef089b313ac1018e7d1d723b3c2f788c08997168c2d48e1904ae15642ab8c5b2b3a049c3048e9c882310440fb8e7d0b52168c66580c517a1104620885a90b460fbc6bc44118b52168c6bc81f709d639f42d485a30822125c6658e1d1be2132c26c8ecf038a402226cc5a90b4638840fb8ccb1cfa080c01c87b71fee194ca8583eb1bc9132e2d485a303ee332c12b86c90f6e1ec47f4889f1262165c3c44411840610dc2f941f78b4616a42d28e1b09d607dc24a84971c32080c12b84110a6e3b1c27784fb1d7a3b0c26c8a751d66132c2388eca8a6f168c2d485a51c36386410182570a12140c27b8fe71ff2136453a8fbd08e2132c802441189d6080c7678509201107de2d285a30b52386c0dc8e1909d6080c21b82570d921edc0fb859d1c42166c25a962503de19a462d8237065a37c42088dce83fb168c2d482570d921edc0fe81f70f6206e4b0c8cca89d70d5412b410991aa0422265ce7d040600e44b9448b882a58fc2658e40840739f424585371c3213ac75682570d921eec2d485a503ee080c3d885a31c3606e45e8859b2c4a07bc62d82371be25c6c452883101ee05ac0b48f9b1cb25db2275cead0b52168c66582570d921edc3d881c50b52168c7d087a51c421e244a888a709523eac2758fe91af20fbc6f84537891616f447285831e7a095c22884651c32181c29b972707fe5672472c48b09462392276c4ed11da3922472c5bd038239f412b8ec711ca0d4c77a48e5806a129424990091fa60bacbb188bba59a56922dece7d094616f435b81c51ea91ade2d485a3199516f62de84931d72) (ReplayFast.packedGroup 6 0x1bac3dc815d06f22b0c13382e4871336241c08d8f28ea35c4a8a88f326360e246aa8ac31a8e35ecbdd93d087031c046c482210702192420185bd070219241108d890e02155c20183c10029100e0b084030c9233b43218d71071625646768d71071605845ce808100560ffc82b8d910f961cfc9f044038c921f0c3e3802b0ac90e066c4854f07021fec27543819b12153c110896f06fa51ccb9e8d70844303fc2c78d91044235c42018d55070210cc6c444038c42363c2c782212fda100a310c58f1b2203fc1108d711fd2229447d84bf1b110b964098d468443362407f858f1b221654110834d024e23d442293a105c9163e07f84f91b12153c354911706fa0e046b196131aa913e61f98d7087830eec1d2801719d90cde53d8a7706660b961ed8d6284971fdc37189ac836b33ac2c181b52936338a0dac1b50b32092a15ac81329620c1a125c0ff19d633c47ef88f5108a23cc44988f711ba2df41138a1514320ad460082390496047c1ed8ce10eba50c4aa8968127860c7418b850509f24e9c7828cdf0c2a339a125c2270b06092a15ac0ff19e23f7c47a8845044e160c093824a836b2df42d080ff19d6160c67693ab11fe229c0da42658bb207fc4c241ef83fe17620dac227280a0fcc671419b8b2a0ccc062946c8317290c8464183919a266a069c18b03061872046c0d31a3602640698d1b026a02341d989cc811b034c68d819b0042188404640d3836a107c706819b07fe034c2388e0f1ade382c25686370cde482a069c3ff1c1e06d46b7841f1c1a066c09a82350042382c25686370cde033c069920b08ea26a20dac0d5033706d409a823504ca07bc0cd847326e509961fd83e5036a04d411a858304ca3c141d5859b066e14fc022819e84cb160c1ff8e0f07ca377c3ae81b5026a08d470682a7129e226c2cd8e0312aa37ec0a9819d08e64d5a0dac135046a0df41f283ff07660e741db8ddf1c1e346c6e38e0d0eba1b4cb3386f3036a160c15382e5129a14fc9cb893925f6243c39141b58da604d4b1286c50f9214fc172411b92920f048e54113803e1f4a022c04507fe0f9446782350d3a00843b38733033a02644c8841f02360d6408987cd0f0a0d742e983168237107c0e08161067a57a47248ae70b1e5f5432c835d123e44fc87989090369011602282350d3a00841a29795119e1d9c02882650236171c15a46c58042011411a869d0d8a0f643108fe0808b02541fd804513ce02544ef469d80422472333c23304622f2a1d4cc350956477201fc033007e40da0bac38b02e90cc61d483308b3b15142ce41658c6e0592046c3b30119107e09a841e8527053c14945ff8bce1a721b5c21106d5055e3828156808b0d1402245318fe6199a075c53101d5120e01f8482857b17fc15e458d8fe61632146c21705191cd61a8835321f502ee3d080ba8d7f16fc4b145cf885222522d1d79d0f5d1606bbb858082eb08ac0ba4283868a0a0a29ac7f711050a2e0a8828a851b08243e742498492173c14685d50d7e285a18bcd35062e34e21b0c3611fbe07ec4dd88f4862f1cd469e85a3191214d418b8cee8a6b0fbc39a85a30a691cd669c85a31912164c3a5873519dd1d2e2d18c890b2634e45c693ab11fe229c1fb95031a3d1cd69fc8b8c8b4734e42d18b8d0b221cd49908cee8e6b0fd468f83ff137a34f2361c5912755168e1ff8d3c8a6b34f468f8c891a6a21345c6452f8d1a0e4a26ecfe92922170218bc2270b2a19bc47887b52dcd0aa640c91ca808b0974022801482730c5c8fb91fd09d24772027c22f04523152026d1a9280a199a020d1a9280a299a009d147241e478c85c898d12d50036024804d001a010c0278138801f0f5c0fc400d87fa021c024804d05fe0b0c1718043009e004c007800d023e2ca41a383e306760d541f783712cbe1374b9f804125b20b8c1b880410e0614bc29a847117ee4f3c154879902e6180c638453595f21d2c6078c851a6e34343f086c28a5f14bca4d96a90b0614fc398452f8e6a04743b6847117ed010629785a300825a142c8949b196614d463f44dd86e21eec96c821513ee13741ca47bb8abe2cf226ec1a90e2a1372361c5970d86288c4b046038b2e1b0a297c6030a5e342a3dbc9ff223e444c2829264807300e4736903b005a42823d8c6bd14d11da617195a2813f027ca3e46ed8dda24023b0c4a308f11d363f787eb1ae10b963f189370f11045e08b82e48e871c7caec473b8a2e1382394c9e92e2d0cc632483308df317740428cc2850b256460e428385060a12376c6ed0eae1b2c3f181fd12690876155835883bf006c96441d583aa077c10e46db8fde1ca472f883c8d6f124c23c4695807e282a01dc03d00765132341c55d0d3119de79e93568ce7575c6a446678fde1fa471a45bb8232589a052c057014a25fa299c93d0b6d0c8e04c907881d703ac29983228b4b27d418d41cf839e2a5c2dd4215842a1692311c29f23a517ce11886828b7b3c2401545bb971a2f2c1bf8bb88b7317c4175836c840f21e410344018dd607f21b4c54d127d0c9609a977a84d309a440987b906d1005e00b83b105223c24015801505223c2401584710649005e1488f0900560ec400b92c515ba2be200bc2911e1200ac1d880152a7e082c1ed87fb08024b242dc8af906a618e43a6800d002e1d0a2dcd74f0cee005c9e244018522)) (q (ReplayFast.packedGroup 6 0x4d422fac1350ced123e9ff933a84ff097413f42f595de1c6c17a434ba0c6461c24782990696474a1c1c3b70aba0e0c233855d02650e0e234819e828317d41c1413f827e0504406473d8de6080a065c2eb0195115e22b9077205614148384457ae06115a396d51309c253b49a946dd94b2254a307c54f18b1168e675866f1a6d136610f84d1841e19bc57044af8e021362222c7f30e9a35ca214c6510c2210a42f2890100ba10a445a87ff09a22a8cbad431586a20b02187c2c1062d06eeb3487a1037501a639686dd061e01a40ef4185830a2b12123c60f0889090605094af1f4507e69f894e92755046e06f898480c7168424a8062813b2a044be405f85a22a32019c48304b1003e0198475069211c40cf800f08ce0d441eb8314801f11c41a484750066067c007835107ae04d423394c5095a2324b5b400f88e211d41a48033033e119c007801506ae0a4420181f8801f021c23a8471069200cc0cf846706ae003a019c46708ea11c41a480330c920054171805f049e0f5cb5b405f88e20d4c89f403388e20d248e5803300be0af489f405f88e20d242338475049e0f5c567403388e211d422a846708b60d24019873d0236100c39f91da806711d4233845b00660d242fd82b7067a168a019c34908e212bc2fd824706ae0d042d1837304ba238c04e91db23ca460482d91bf004643cc02f824100660404a2a473f88aa1cf408d979306ae4794900918120b6008c02f88628e7b0d4c1f782b70ea11cce2a392e0837b1dac0de470d82d643a234ec22f04662e6a325d6dd219d191660c855102d654b2320c4ab02550896117822516f5188e070868b2626505201dc03b21a503d607080f48c431c0c9624609a5e209622f4c7712681083610688128b7b1b9435382fe8b3b037ca4a458f86c25a0a2b2ca811659156e32497ea8aab19241dd8a8a8a5b0a1c44e44f98f561ed435244eb96e22e242ca8b8e89bb371c37d8dfa89ab4eac47c882f04624cec1528f06877b02641de44cd82a60c92265c13518d510ee133890e886715741db86e307fa264a19bc13514b90b1e1ae831683cf079c562412b851e13548ee4007807a20e45498503087646fc2398839007a2a4c21d84f7237a2074430803d10722a4c284850309ee04ac00380fb086610ec28691c3238213348df84cb066e0b1c1a49034899720e401e812b01f61434549843b238621842818433103a142427b8007238213348df84cb058e13743a08af889bb1af48df95e91e6e15645fe8bf917f62fd45ad8231139513368df92852bd2155c30484dc89971cf446f42c7858e13aa21dc33d087611cc19c850d228e218419a850d058e188c831443b823e10dcb6b4433807a20e409580070a1a2a4c430811f086e0a441638433087613348e1932f0a1a138428b852d06721e348bb84cb22c513361a9886105220b1c26684f72279133621d843310c20a44163803d107204ac07d8007152657a453a8517067a452c26691488877218414882c71072140c01e8a93086e047c21d913e89d700f40449043207e17a4af48a750a2e132c81e44dd8b325672266c5e909971844224880111565f92219c86105220b1c01e88390256001c549881d08ea11c401e850d0a060a4421984cb21020d0483244cb852200f4044443ba2365b5a219c0892081100e01080870c821924720867909e90ef609a897884ef2fcc3a48bea849706a426e420f84962e2c0cd8c11045209dc1f783fb07c634746438d0f0fd2049c2cb964d03521d749d0820f062e210c1be958b0e063494070828684ef092c0cd8b8b077a0fc41ed8c8704ee343c0d48d332aea21021dec24b0336304468e95111a65092e1258d1d1a760ffc643819b182234cc88b83e71a1d092e1f98d3a8337066c6438403077a092c68e43bd8336321c6998b8b07be343c3ae8989062e0ef4066424b8336321c69983ff137a34ea0cdc24b1a5634cc2a084cb1a1e092c6958d330a822e2c51f8a3b033610ec69d419b8446336c98c819a849710cc69d8d33099a153418b83b7049513362198d3b1a6610ee1f9843a89970f6c21dc59326f23472219cd33171628fc51d836128d233b41f18d0e819b04d406643618b2a0d82201c3ff1a750fe634587f129d50f063228e812ac2444219bc5fb0f260cda01bc03729e90a2e1459572871306a43ae8444870717c48254157887a055c21d43799646132a19bc73d15ce192a199d3192741088646e859c82bb36240ae8d830a8213ac11082e587e203fa110c2211b220fcc0ae8d831b12150427542219b123f7c47f88a71fd235c40ae8d830a820cda0aecd8905ca03fc110833306f235c40ae8d8f070315349d442e585ca36220aec15d184e156cbb8437987e60882199c59304421c343808d551b1e13e41c1895885cb0ffc110cd910b22364411082e501fe0de46c7854d06650de60ae8c270aaa526c6b8433382ba309c2ac837d14f629dc66d833311fe358c45396131fd235546b88555262e363c04c838719d90b9607f8d91086635c40ae8c270aaa15646c7854d075e472a110c15d184e08841be8959075e35c2110c15d184e08d409a81530ab206720aecb9d0702363c6c4822d2a2a23e4417815d19da0e4404094d72a3105766c483811b1e51d46b883ad1b120e046c7951511e64c6ca3a8d71173a08b411083f91b220e242668f191aaa) (q (ReplayFast.packedGroup 6 0xb3a0d3c1a9034e0ad2167c653014200b40449455102a21b44808321059d0c463718682848302d4b9787ad0f2903e63b993751c5a03e20dbd7a92bc61ee4340415b8b2a4eac47a8931108a23cc44988ff0fce1024ab19551035251b43ae968501821e2435781b7049a056c12b42218dc61fdcab641c78b124a620adc0dd0481027618883f30aba0ffc11d83fd0aae02d43718221005611642328471062a1b8c3fb870f058a02740ad932f068e0d4457c810d1c8e160c1d4409d87fa0ffc3fb81c7013a5a8a18ac4ab158a5c5a110c31107ce0ffc1f9855d0aae14fc05a86e30fee0cc432483b511020dac4c086eb0b060b140e38221077a11cc23284ab062a1c92110c17b044232d465d8ccf0b3e3332110c5b12d5223dc43e8cbf044233021dec17b018a20cc2d8949b11ee2d8c5e1822117890c461ff83fd01fe0f9c1f9855d0a7e02d4371815d06220cc41da836b0b0605740bd83bd0b621fc447a88ff108a229c8d48c1d1ab6049c9d043bd9ade30942fe915286230ffc1fe80ff07e615742ab853f043e11c4525860b15be0dd409380811aa205d42ec8d6e813b137c3738693062202721b5c6e30fee1ea43d68534832b06545e24325a92a083a189c099128d0b362ac8694822715741de40118022044a124c6072b39034e09a80d2842708241b540a5806202920edc07b14d907363c0849c8337171c12440b185461f6200cc37d026a0d141ce83b714ba0064362832507f60ffc4d783e50b0602d42cd8a3316561d3475a82cc803304d4189839d076e0ecc1fd83ff07ca100c210853f14ba02d411a821303b600641ae859b039a066c232887e803302c438987790031084e09a82130b921e6c279440383da129cb8b431388e20d2409a876e8617102c39e42f5844e088c5cd428d862602a20e4c085039107562c493f88393177424186f8834b36346b08c250fca25820cac4c7178504e694b9730821b42748a19137122644e205ac087150219a405a853f02721dd42528195095a11c42398459092e12a4b8b815b0e524d5414694090a2e155c2ac82f106a216fc57c820f062e14dc17a8ee9021a0754b2941958c02122a09cc1c9034a129409c80b50cd212b4238847308b206540628be117a21a2c1f980852de62f1a0caca810cd242ac85690b5203642bc1528194839306941ff866916f233541f98cc30c52332a0d2c1a507e60ffc05a853f03925aa466241c9816a0ffc0d283f30bba14fc33498052d5232f20d2c4ad027202d411384a90a7e19a42c993a9216603141f98bc9300a2f020a3c7f9271104e60438139016a14fc0ae8b9b07fe03fc3348227161d04e61ff808701fe057405a853f150219a409c8161034a5cc447c8929094a11cc22c86a10952164c82e91cd23ba051c8f341a5810e057405a81390aba362c3f585591b0214fc5408669094a12a433c867d1af25cec49388dd0f46056c26284050c2a1ef46a941398cd2021c05a83ff02ba03fc1118471027235e434583f31ade5bac540830b0e1104e605a853f010e05741ff80ff044619a4b5687bf300a1fc422c847308e2129409c8a81024e164c13281c901de069496893b702ce0bc20d2c3ff010e03fc0d281ab1aee125c3c741c9839207ec57b413981fe088c29f8c25300a307a05ac087095212942dd81390e6204ac0889577082a0d5c20180430276023c05a87c888072a0400a84030c0916ee252808709520ffc3ba971302721cc409585bb082a197430640218d2e008216dc66505b51eae38087aa8fc70e0c23c45d1975e0ffc5ba44cb841e46a4a4d88a5114620c446889290ba2132c2c88b8e8ba3164469344cbad5214fca4d858300e61a2ca4793f10ba202fc01687e31916132c52047e38146161c79288bb2eb5123e107848f16e232146408c7f0e2a500a247c7e31a422e3c693848f280d1f8e3f18b851a2a346c070859513091f8ea03869f114a348c4328b88849b103406f824c825b0034497801f02591f4e35e81151e6d066e171819b0b4619bc5c78d13046234c47648d2e80530b8c014469584720ee404c9314890708bc5bc403b8d2a120c01d45cd977637847908dda804300842e647cf8042221213fc02104fd018e0108062837700840dd470780421c1a2f4c0210bd1044e010811282af00840ab44f5804213d208bc021022d02d601080b489db0084276430b80420c2a098c0210261120601084808f9b008459447cb804222423e4c021140105c601081708f830084446478b80421e2a2bec0210af91ef60108a168f7700844f947af8042267a32ec0210cb91eb6010896c8f5700843d646098042236a2f0c0210bc10b9e1738609122d1e9e59f8d8a8f43471489b829f20b11e668a3829f20c518861f18d0c8177010c05d42c78ba61d3c1634489814656940e08651115622bc45a891909120ddc976406982b2187c03441598c4205623c9c42727725b523a9c38b0ea514de5be8ce50a6e33aa35ad20b241a1e0c90246b18d621ad40fe41c5838a526a3c6c429103d1bb62f2802d13f9198e33586ec85b7502433182db29a502de0b98862815b02b405b82fe8f0b35bca918d72808b04d402247719b160e346b7476797460dfc5d3474d9b1635bc3598d8d1ac21a74369875d16b11d2e02c80fd0ffd1d265c2949b171109de13b8ae50f4d1cfe3ae89c08cef3c847bf80c30cda) (ReplayFast.packedGroup 6 0x145c33082f103ea27dc1ca93f916c10f5e3d284a3016a12ac20d83512dad0dee3d284a305c612ac05a809d10420dbe1a28347090a30d428689e286971164b6b4329aaa24e8418e9670859f227444988a5106222a494d82cf25e50c6e2969404856b0ad4514413f8fe25f6447c8929105e23cc449931b11fe06ac2c48231081a1a3406f824d14524ce4082811b28c255c47cc80590c26028406185e5027e0b3a18cc0bf12d604320bec22b083a228441f817d2aa50b1e2869062839f0ffc5bd40cb8d6a032a0a5d0290a164172085d0632052143482c402186fa042c57c83d70c3e4b14163802107061e840a58329039d0b1e1be8af90c3e12cc32c82238f42073e280879882170df400a83ef019a0d8c0cf811f07c6122a074c37d07de0fec08583cd019a03a41bd410b84c60df40cf835704a60b1c30c831b06fa067c1ab82c7039e11541a5850108ce042a0e7c37d033e0d5c163862b07de0fec10780cd06f6073c11189251636164c7dd40e986fa067c1f1811f07de0f341fe820f019a2b640e7831716a21f943ae86d3044603a2066c20f019a0c641b7843104825ebc2c1862b0e924a647838d148863033413983191a420334a4d836f841e346c6428d372f5e18ac1b74319819a083c3f2877b063231fc64281c90996123a18cc0cd0392083c387816108621a7c5c28d151fbe23e4494882f0b2a1f9434580e129f63c1c7a1933b2e76030c18c4431819a07243bd870f041e05845c48d1b280e10c4452868b2f8218a44688677091d10c6640869f1a450dde25095cb0ca2475a187c9a322710b9e858850309fe0a7e85684a3216509661a2811082df119c08840cb82220d148a1816f23fe129c85a920d02222a0401782590936032a0b7d143094e42d49068111150200bc03890f704b2142c0b742598cbe47c20b7c49b240904460b7811083d32be4187416f894a00bc3b184a70946119422884930ba605bc8e991cb09fa47320b7c16f217242c427e90b282df00bc23481e9054a00b40b7920323fa47948f68a1d0bfe4d443288517121a008c45a867f1cce158474491f482df05bc8f584fd23cd07a6831905b09fa41720c6d0630f0641720b7c02d13d9044623284a3241a47fc065c4fd2409027e12d804680e301c4065802f0222027c4f2846b130e124c25191f30172482204fc34f08ca00bc127847115f2027c09bc96b20b1027e017824f08e22be4160820f0196212c4b5802f0ac62164402885b1232217c40d8857116a11c42f891df0d36027c8eb86510b7202e433f867503820ddc8ee409f88e2477c8e28f3108f6027c08cc45923a9027e400823f00ba5604ae78eb725ee05140b780e1013e0632088c0cb109600bc2f8824f203611c4481825510be22c4232893b2159032e127802f05d611c4481846505c101c6232824f005e17b403890590062032c8ee87830222475c17395ad233a139461a411188f600bc03880cb23ba4164018824f0bda12648568c3525b6215c42f885909e2200440d880508e2116450191df23aa063497b40cb80e200bc25590ad019612548eb407180e204440f48769030904460179481049e00bc80d8e472b460a7c1a3952e80e301c412785070b86568a038c02f0bda141c038824f007e096442f88b112764172038c24f09ca2762017c119228a01c4830802f02220644015829108da14d2096c7910e9d0446900811123c201c42349060822304648a2807120c200bc280920f025a13a427d91f9240e04442188e4682231af4abb95cd0222010c2fd84631e6e1664ace87732cd104b628084a9241d01c6038811986a200ba038c119228a01ccb7a8535093a01cc08c8453058247448a2813700625bd4905802f0a7e27f438f89ed0c0a461418b91e900e24a8c992915f0e0604b2254c34f005d046623391e108e24804315845b23d212a408c91d108a70d1c0174119805e0a7c8a28357095900be017803d069221fa01ec02f068a43e408c920109fe00f208cc537228a119c830920b023202c422991e8823343e429b906102d6127201ec4a3240d00be29b906123a20464900802f054a11c4905402f8232480487c853720c247440b4802f08ca478401e88b3103a573c04491e900b6461427b882323f10466456811908a247a208cd0f909e60464233920a823310fc29f90f90a6e41848e88169005e18ac4f682a52b9e56ec2f18ac9102a483c40095812e82145c8fc86bd2bd25b6425186b7023215fc28e93410b0114de29b846923c114de87c850308e6480229ace4723c100f68f090f9007a11c49058ac9087113ce28191e08953482c2548471240112a68f084a9095b140490744a980ba0d2423891d1240205cc28f85f7228a140c1ab90f8893b119490044979d124da438294e489170c5c58d837b2b922d42241c6e32e5e02743ca444b813a5eba210cd6f173635e46c680811a0d10560a2838885530aa41b540dd81ba03da120c6e30481100e452889d11a24c6ca1d92f927a10236629808d19850c461df8310877b07242e4817a87535734abb96690afa166c22594d50f550dae8e2846920ad0cc699d8fa5125620d2190c02d00ea201a18ac6490fc508f634680df081a08c4af1813925c22ba4bd5828d11e623fc03a807b26364ce44098653014204fc053c0a7034e08f209fc44304ae3aa409f8868834f037c0d342b580b6))))) (q (q (q (ReplayFast.packedGroup 6 0x572c92c40d7816e415a069cbcb1c22158470680d31c2a035c66383610b2a05a4180816f1bc65a1468281f91be905be0698e151796383406b8cc706c20f8c6b9416981a638545e58e0d01ae331c1b08d7307c638446d5868d01a638545e58e0d01ae331c7ef88f32636165408d8b09161a0d84793802d018223e449487f12ae2037c1838653034e19b4514805b29fa224c6f181bf0655035e0698e15179638447068591275623e44948df50d163c941fd8d7281a70ff40038d72818b11cc0c540b780e60dac21b8473239602bc05a82a90a0213ec05b923f224e455491c80c5011e06240c0807306d61f3435386e52f6e568a062c07306d6075cb47829112d6431205bc07308e60d5415440af86a602ba059cdd9070a31ca057c351011711a44b84049800e0572014c135140d001e05a80b7011612ac062802900920b8c04581e7005e001c06989d90a122b4a014c04905c6022c0f380af2e2e15d40c2845908e60124171808b03ce5c5c23880290a2e0d2417882dd0165031602482e30116079c06287970116031402482e303ce12c41a483d8818b0314003804905c605e43a840c580920b8c3a882910116079c014800702565b5c0f68acf14f2140c5698a6305b902de253808a816711c4024800706fa1db429f802f0052083c059866f171e038469340b3811602fc01780490052083c3378b8f051a34da045c0490052001c171816f214e06f405b80c513aa022c23880b3042e082c724833d052e0b7c1b982b907b62522045c0070116278a062c007051e30d41a489e30a1a07d205bc2e7000e022c4f18349000e00bc02480290116278c12282eb051e30d41aa8c1909ee44f42a889d502d2127c06281e50fa5022e024828f02de00bc364832c8093035c0248007016a306404589e306f6142c25185c28117012400380d7016a306405b847103220d240c98c350a1202dc017800701ae4d6c2f2853f02c20b8c2df84730aa22be410784d90cde168c1f8808b27f2322a0c9c0b7000e0b8c55285aa832302d400380d7016e012460c87a50b8614242328c3481af129c02487fd094e02dc02484ab015e156425580d70aea061624c87b081af02d400384a715a6012401780d30a1212ac4ec40b7816e05ba069c0070c9502de25380490c8102ae1be94728093001c171819101a6139409a81850092035ca6180ab0d76181405a919b20a607dc00a829108ce00bc0038ad3016e017422d89dc832302d40b78471000e05bc0c8819313aa06f4017953103d21c6c1aa89e2800f0d441a9800704b2129c235816e800f0d1457580b5000e129c1a987fc83d7476c38e91e283170444b6b400786960b9c0f581bd02de00bc1be835305d204443b188d9084a4cbc0c582c7054a0dbc15f800723c61c6c9a8882323a9001e003843886df0a9418b871b23c6001cbf242c7858e4162003c8b3000e022a0f5c16f08e20d4c1a8802f02de0df408881eb02c21d8c17388d921ee40a43eb82a526a2116487642e982d20a3c17390590a1a0d4c83142e788e605ba062c2e7018a0ba20dec1bd06a605bc0de874106de3c2439c93b50dc611c401782e30eda0f5c160820f0cde168c5c78c8b15fa4fe21b7c02f02de06f4238836f0e822754371853f07ae124416084d087af06f4017816f08da30d40b7846d08e21d04387855d08c209143b6831886df0d4c0de434b88e205ba0dec02f02de06f4147832d88e207aa0dec55d02df02d40de816e852f0c3414b41bd86a60d441a281bd2dad09161a9832d216211c4334828f06921db417041eb8cd209140f58351186907ae1228669069607ac23983510aa107ae122836f0a0e0f5c24a81ea87af19a41a885c283d7091433484b503d60d449ad41eb869619a403980711f6a22ac45a81ea869719a419683512a5907ae0f58351213907ae01481eb06a244ea0f5c67f0ac207ac2d0424586de1d8c33484252e2e062c1bd833907ae143487382450d5e1254877834b0ca243b4308879287af19a41b7837b06725b5c2399717084a1d8c8759059237609143578101092a062c46c91d7069610ac32880a3147247521bdcc190a1a30d21b7c66913c60dbc1a291d286df42e48f1832d240619a44f1876300521cd4239906302d224ec17388b3000f0314003432d86de119c196436f86f60dbc12c832d86de0cb41bd8351134e43ea1bdc35306df14fc1b7432d8a7e0cb41b7c0b502dd0cb605a8353023e14fc14796d685d32ffc3378bfa85cf2dbc3378b6a82df54b41478c350a02140c0b789e2851f11940de83452a5a128c2e1834709fe30620fac347183106f617185ab08ce05e41a9811082df0d5460c4029805206f41a2835302dd06f60de8349005205e417185aa837b00a40fa80b5094e278c2338483016a4d6c0de8c1900520ffc171846908ca0b9a0dec029068e012e1aa816e805307d405a804b00520d4405a81f500960b8c0de83e7143506f61a982e8809707d41ff82e30d262b141b786df051e012c0de84e3015d0a3e1ff82e3158a07d405a802f065a298cb4a8473051d0cb61b786e307fe0b8c562869303ea04ac05784712bd229d41f9851706920cb4160894905e10dbe1ff82e3158a07d4b8b402987ce00a2173c2e72a5a191438c909685d30ba4565850d2fa507d62518599016a0ffc25583f30b061e941bd83d708e61164238855f06de) (ReplayFast.packedGroup 6 0x1c6b78c53279a20ac4228597024e4e840a2c3e31bbd048e0428bc70aba155c6298dfb01024f34a25814480371c0ca0f8267285e0c7470587e50d1602145e380b50c464ad423d892d124620c498d889326764f44aa880731b4e377c3f185e9065e006a069c0071ade0fec661404f81a63834b16804f02ce18dc0038d6f178e048c629819d0a7e4e5c6f88cd3124e24b449c88d11e4210fc7bd94e52de21bac0d78722833b034c02781671c1a001c6b7819d1bf61bc4b1686371be2334c49389390e4206be36981a787fa383a0cec0d30246314c7068bc7009e059c2ac819d124e24b449c88d1034e371c7bd899b1be106760698e0d02ce013c6698df08247034c7068167009e05840ce40d3809e059c00381af01a618dc1c881650e4e2e5c36983fd1799034e02781af045a0584ab295e311f220bc47b883f02ce001c0698b09161a2f2c06e8e0701024f342c280f303fe036c132812302ed06be0278167000e06c410b80d316122c345e586671c0e16149d588f3119a0b4431a862f04520b7c6ff8df50327131c2c293ab11f220bc06e892911e623ac3f8933b291e07e4b9d807d0146064c2738571035e201a16fcbcb0ab23dec4cd8df48453059c02781b1042e1fc45e580d31c0e16149d582d10c5e18d447c892911e6233447b88dd161a2c240038dcb081608a46ff81530ab237d43458f21087e14ecb9d819308010b465e580d31c0e16147838df4845315042694217842e08a42c88593179a0ffc5bb4229809e2f04345854d02ce18dc2774217809e059c00382310c6e1534b9889cb2f525cb447c86870d121b4c36a86cd125220245788aed25cd079e00389c507f601b20d8c04f02ce001cab28c570442270c4e397310c6e23e4bd4972d12521a1c34486cd0da61b549738808833b2f1c62986ff1be104a6315843f00e61d82027ce111c162f240b38129198a013c0d88e13033a5684516419d826a08d42ac8153033a0df451641b182520ffc662404f825233141ff8e111bfa1bc40948cc51c162f241188e13009e3c6409a823506fa26d4b828151081d04a60b38e0b000e0574708962d03ce06c40948bc90a9a585447c882f04622f2499d8df28253085c6fe86f10b262f2411882a525ba1b4c09442179bfa2f242a6961511ee24e410b812883cf2f24ad0948718a906c67058e110b262f242a6961511e623ac4668893000e15640d8837d136a544cb098b2125b23dec9698de106020c746f9843f098a58ac07084bd09821ed468283d0836315647088e0b17921534118800702ba472c1ce8dc92a4604a61fe8e12824704a409141ad8d163c8498892b4809f2f247098e11009e1b4c0d6401b8c861ebc00d943e828b0514093854502ed06b60b38bc9008e31547098dfd0102152a0b3c1671a3503f6077825702c603f437b416782ce001c671416787c6083c5c281670fd6289c5158d0b07fa0fec6908c7f02421d7448d85951fbe06a433688f311ea224c4988d152a9e1e240fc86af03cd059e68d82df18120ba4690834d11f220bc5c2822902ce4cec68a4167841e2e145158a2705be30241738d0b05d607042a782e91a4216441a688f51262175c0d688ff11e60b4410782e91a421f941738d0b08122e1416f8c0904520c5c2218257276e33fc0b38d17073e155c8e541ad83f606b40d8828d064204e2175c2e71a160ba469082df1812289c5158b85041e31fc68d812183521f942ca812085d30b7c6048317041e1fdc05a8d1b07fe1fc463f818b1b9a3462173c31705ce0ba469087f70dc602d416242e985ce0b7c1748d1b0eee30245c2820f282e345423d854f07f10ba61078b851a361f94173856118fe3f7c2ca88f311f2233441789291a2a07e4b9d8f071e42523c33f866d1186201474c42e787ce348416f8c09041e2e1468d87f10ad623cc47588cd1a3216142a78229144e34540fc98051faa3c1c790847f0bca01ec74c842912190b7e18b855d076e033216ec6c9076e1d3a168c0e11a290b1e3e897308573252447e82c085531c2416c973111f60b64a55815d088a05540fb8672851f38146fe8ec91bc1081e346840d0fca1d7410394d884b3515402c805d2ea909160ae8d9319e205946c6422196d209145b182212935091600383ef16bd08861108b67048a2d6c2c48b68844309645b48221051e2dba110cb69016a1dac11083f716c62db4122838116b50a5e1688b1e851f09145ad869f07de2d8a122c3ff16de0fc41224259800e2d7a122cb63137a2da210bc6f10a8658ca0adc0e10d161fcc1178407114a2274451883111a224a499d84c12e7601d4308866d0cd63ac431d8757121a07f440086f5089104163f8868d01be0414049828d10621c7c49680268243056c090867083ef1a3443b892d10261a94133862b03eb0ae405782be83db03542e4415ba75623d4422823102b604949d041e78cd606f43f8885510a6207440781e729f62bdc06d848683cf4eac47c8929105e23cc466823101863b747908cd32b9e4cea091c123100d079634688f311f223fc98d882f1252229c40988a910161a8c376841c83af0a442df81792d6d037603b80dc837b18b43448fd0834f1bcc1c386371555064e327875b0ebe4b9a0c8c4c70a49062e37182c4830b1fcc346839310260a9443940a79026016c050802d014d05be34688a910160a744094169a2de)) (q (ReplayFast.packedGroup 6 0x17a03bc04f07fe1b8c013853f0036001c1fe815d01fe09043f89193023e128cb6b4027804e001c03b83fd172d01de013804f07fe072400d8167000e032406a80770b1216c447c882f01ee01cc04080db0866307206dc3fd004d01de2b08cc501fe27ecb988139051a0fac479807d00ee32e4b84889311d658aca1184cf08250356013800701c20ff46b440c9809e009c05a800700bf1b8c3fb82c507fa35b2013c0c900361c5401381c900be0bf42d988f9105e23cc466804f02ce001c06d8e13162a2c446648e0901aa31640778e010ee610fc7908df681df23e441780dd125223cc47584e70ade064427c875f0caa18d431781931305036e013805f00361c540e482fd0b6623e441781670192036c66080d518a2017c0138e050192006c38a82fd1bde03bc7ea40db8192006c38a80270392017c17e85b311f224a441788f311d623340278167000e036c66289f901ea32f4a478fd52e763c1c790812388fe01f40a240f58eb615cc2b681fb098a131c9e68cbf2fba2fca06dc0270036017c17e804f01b616842ae91fc81b7006c38a80270392017c17e85b311e623aca099691019223e441788cd02ce405426780d518aa270c626948f1faa3c1c790847f0186173a06ac08104ca07bc19240c980361c5401381c900be0bf42d988f5108a23cc475804f179a2f145bb9691035613140ca97dd0b820882013c05f00361c540b380070246036c5e68bc506ce16bc47988f9119a23ac49480f502ee2f04345847d004e18bc0d38b9701aa23ac4c5898f03820fa45dd84092c561ac442a882701920a7a0d3c0db000e2e5c06a8167009e006c38a81c102462f3402f8bc506ce16bc47988cd11d605dc5e0847f11f224a407a8fcf034e4f240ca85572161069e0d983e9177505dea0881fb282a2f0206dc0db0246006c02781671bee5cc447c882f01c24f3420f8c5881b7048c02f801b009e059c06d858702ed036e0b3804f0246006c02f80db02ef05dc0708dee82ef5cc447c882f279a107c62840db8246006c38a801b02ce013c00382312e6223e441780dd11e623ac0e081a703f607fc06d80e127922bc45768177083e31320bbd73111ee20fc118808102ee3bdc01a8103100d069eb9888f9105e23cc47588cd0462070409c8af7279a01f420f89c3189a0fe4c028f071e4211fc0a2c78d2b49048e02f801b0e2a2f247098e050462553447c882f1be603847ea832500e631541f28337051d03d631a866d0d41034e2cd81ec80bf006c003805f01a6051407a8b9716ee166c06a8591216503d609181670102006c02f8715034e03d462641a78036034c02f81a7198a0a340708cbc828b034c0918167179a332404081a718b1034e02f801b01a6384c5e6828d01c237da069c01b00be034c2ca871515ee07ec9fb40d3828a006a02fc12300361c5402f80d3010a06b400d816700be06bc06981230e2a001c10b8b01160a06e40ae421782ce020400d8cdb0b2a0214a308da3185a03be0778f06835f1c547098bcd1b5a1e74b9840d38246017c05f801b0e2a034c5bb859b077a06b65e48ba70d1a006c0b385b72a0a23cc14e8b2f1781034e027812300be00b42b0801b02ce001c04080d3198a107c62a40d38e2a08c42db9461035a368a02fc01b0e2a06bc09180d3005a1584003805f198a06b465e405f8036001c02f8b01160a057470981b9ad0606c61f18de080bf06bc02f80d30392158400d871502ce001c0d88df70d1653acc0297a90ca219fc31a92b88363006c38a81c90b6e23d4422812301a6013c2ae8073000e16540778f071ad20f8cbb98aff1bb503be027855d02ce0a941db91ca80bf06bc0e483010246158400d871502ce001c2db88f3119a034c04080ef17e6316462a8c1d189a50542ca98051e4211ec682867f1e0e5a144618c47116e017ca1b873b2b01034e0e4801b02ce001c5e48b9716ee1b645e0868b300a034c7e841af8246158400d871502ce001c0e081a7035e05ec4c7898b17922e5c5e683e9177610243ae80c91782207c2db868b300a200445a88f32a0a07f4336866b0cfe23343178901168612ea0d7c1c1005a158438a808118aa31340d6c2310d1653acc0288bb0cfd069e20f804e8247006c09181a7035a1c547ea800707f635a20d6c7151faa32f20d3c1230036001c5cb8bcd16ee06e406a859b005200ac2c8905c8247006c0918145979a336c47c8929000e2e5c5e480850e2a059c0a28bc10d16601401380d3979218bc5e6866d0602263c069819d87c62eea069d685133a034c33d414591f224a4479931b1792059c5d38bc1260e10ec9e8412380361c547ea8df7010a013c00d8167000e1c547ea8af10b2a16dc47c882f01e6030c07b80db03fe07ec06e892911ee23746f98aed1ad219c40a2950527aa13e43dc86870d1219b4bc48fa90a5237b42ab850d024611d42339070828b18ac091cfd51be616541328c4d0aba0b744ce83e31bb5034e36788708037001c6b781a701a6013c0b38007033a0edc70587e5178e37c407081230d1635bc0d781ad256a10fc4918773003613741958144835f0edc5e380e102460214705862b0e9e06bc21f93d300e60d54bb941af8c560edc7058bc701c2048c0428d6f0ee61f8c6fd8073016e4cec14d88292636224c46688eb27a24fc480a8d0507c65fba0cec16701a62f1c6f880e1010a) (q (ReplayFast.packedGroup 6 0x4eac0de88f311ea224c498815907b634fa0acc5950fce1d7433d9685123655443c486d1181904ae6de94391a910176148805c80d3001c6a2405d80ba0fbc0344129846208b41104069800e03d40348d49000e04a40ae8d451a8615344e54129972208c46a24069800e29245268b9102ba017407a8f09002e351460b8423074a08dc3a880ff013a0f6c6a581211a7d017600380691a8a0fec0348ba9003604a407a8cab00ba30c4093817480bb01a400d80071a8a04ac07a815900b9048e00680b705f643a202ec55d016a03d41db83fd001a02dc8e78dbb033e2be4091805c82b315741be837f001a36543a7833d274d01a6095801b000e03d40348b9102b20e2c3b38221274e3d9c1fe841f063a2e945d7896716e9056694588a511f60564b3e8b7482b30ffc20f8baf069a0882034c12b0252006c07a8069100659f44ac853f0a9e160c2c88241186e107c658406986fa0e2c006844b02ce056420f8c2f00d230da0b3c84d0b2613546da4159994e01a4658412b8252006c07a812b02b22eb46d9816709aa009c2c98cae82cf03d400d8159000e3524b3e83fb195d05661198637071a15341b488030d521742095c01b025203d45d48db90c6e0e347d28dae8253006c07a8bab1b6e08bc0948dbd2f6a229447d872f098636fc1ff8cac8253006c6db87f5175602d407a8db101c2176c619841f195a1a7c6df87f703163344a4d412386ba4c943b040f599f203d400d89bf18f60ffc4de8cfa81eb048c1fb83f501ea33ea091c00719b903d65bf8c7b0d3e006c1b083ef19b903a634592b480d3164426a400d88ea00342f586490c86119c31580e907de0ff400d83fb2cbe11c401180f52dae0d4c19e8069079903a632489208043119c530400d86a219242388015000e02d4233835515f62a741fd800d05fe0dc401082190f5d00361aa864908e20054006800708ce0fec1f7837117ee03a4b578223019903a62338649000e11c400a800d06aa0dc41fe80b507f62bec31e864305e600843d7937705aa12d40ac81bb285203a2010c00d0dfa136caea802101d1047662b8bfd18ee259c62540f5841e1fcc1108c0b181e3054b9c884d099503be0b9870c81cf1f340cf40db955214c449e8e0c8167083c059839103b103560ae8c251852272c60f40d386063f6418280df0d1a2f4a064d3f11a4501c62c9859100e1017601780af06ae5c8c152818c80730d442398347007211c40038af900ba119422c830f2b96184482c900f28ee24ac064885680bb11c41a38af9206e00e4232845905f244dc89c8fb50c2201744558f110a3e0326400870f02c255fc28b855e807311cc23880070072450c1a38af908ca572c8ef403988e211948ef8471007248141ab8507241901c60e78be880730d4405a802f000e11cc23284ab00e200e489b909d2daa22cc4138495091244ea045cd8b04622e7a042c37d057209e415f405f81022cc2027c20f003651cc1e18f211a450066013801b000e057422283ff00321e1c451892906f2013c6148cd3183d013e0038379003605742228787114a23ec210872b0fb90116615824517410066013800702ba111400d869d083a006405b83630a7e14844288816803304d41a4808b0031009e013837d03ce11cc1fd8044804f001c1fd8b228037006c042804f004e017c06480d3000e036c0738585275623d442288f311d623342a080ef1ad632fc70080d507c63772077d7dd0ee6131421f8f211bee5a4465e40e781b6006c042804f004e017c06480d30b0a4eac47988eb119a153c29f811d18b22fccb4885ad098a3c8421f88ec81b7006c042804f004e017c06480d30b0a4eac47c8929105e23cc47588cd0a9e08c438a8167000e070420f8c59138616b479081f91e0e523c99d81232e75034e2b082310e2a07842a7854118aa37f4bee8773098a10fc6f985b501c223cc47c8567105e06ac99d8cc500e60cda064c01b010a08c402f8715004e14fc00380c916022c140ae8e130a9e16442a08c551bfa37cc2da88f9105e4cec03984cd198a163c0d840c9800e006c013805f01b6034c04282310e2a013c2c885410b6a23cc47c88cd105e032407a804f070604d4013853f0b3604aa069cd751c12034c30740db80360214118805f0e2a009c02780db1992153c2c9854118b216d470088f30ee6060c6fb40db8036021402f8027009e059c00386c311e623e4466882f0192150407a80e7197a036c65f40e78a821b0c47a884511e6233406a80ef01cd03d66f78df901b7036c79040ef8a821b0c47c882f11e62334118871528c214fc0778773087e3c841f18d6881df08c46f68d6b1b4a4cec790975902520a5a06ac59104620352073c5cd1bba036e21f877281ab1d749d0850527850326013801b010a16b43458591150a006c042823100be1c542da88f3119a059c06e8027023a145c2d693f1291e3c1c790867f0c5e4afc2244085804e006c042854117850216027801b004e021402f8bcd0e2a001c2a782210ee62f0421f8bc90d1616445e28b9701a607245bb93331e8623cc07388cd09763414b42819c810b02145bb801b004e013c20f854f0441021600d805f179a0214aa688f3119a1d6c38a8bc92b0e131447d8587004e14fc0b38bc10d163f440648bc30c4a243a064c5190a361304100820280ef102c37d820280bf013c0038077016a) (ReplayFast.packedGroup 6 0x2784354402d806a0124003805d00d2026401681c1026a044c11a833715aa0ecc595808d172e2e6c5d089e10eb1023606d8089011a1acc045408981125cc2045c69d100636346c58d530da61e7a016c035000e01a4024805d076600b46ba8ba10fe614f46c693ab011323ec0fb402d80ba00d4003804901fe22240448a5f172e296c0168d6e811300d400380ff00ba012403485970766222404c8fe9114a2274424931b01125e5408f81cb03f628a41338351117902267f4889d26360264346853f0aba4ea45cd8d8b1026529c0bb4069800e006c5be8cf100ee01a407f4077883e0062034c84d19d500d602e83ef006a083c0038ceb142a28645be823107e633c401682e4806b00a49df802907de0174003804904421fe405a8c25136626dc01a8c29082e062c09f8c22806b08840248c25136e26cc03483ff0b2603fa014c3ef00ba00a41108049006a001c6128c2b136626dc614859100d31a3454280691e4d00d602e83ef00521554003870f009208846108c25185626cc4db8129005a03fc1ef8c1b0eba16443f8868d150a046c9d58fbb0cda23cc47d931b00ee0832016c7f101be10342ca8fdf005a046c57b88f30352030c06080fd0ce100a678483ef00920f6c014402d8d1a037c542811b1e4e4eac335802d11e64c6c514830700b64d1443780888053017434682cd07de103409587f1005200d40038d87150e364c5448ba10de2151c06f82310af60a34163813911e60b2401681fd04b20f240a48256806b37ac6b38bbf0e6637a2014c05d07de04ac3f8868d059a1034014800714aa357c52b8b951aca151c2bd80df04620a3437888f315d207f43bf806880530174003814501320b341dc803501fe04d4b3993730116160c4d7802881172cac3ae87f10d1a029c118808b17260c2c47d8514814f59cc09e87f10d1a07c447988ff26360cac07280df051a0b1c08d824d017e090c16580a7036617d42cd8a6a81cb0f4c5cf40358fe202641dc8595035200d4bca811f0ce100d60d48595044e103429f8cdb27ee23cc47a88ff11262114aa8945f0396047c0808035254e04f412b824d01ca25ec4e8414581320ee411c815115aa4bfcb39811f0a7e001c07f853d19b6089c199412b8d1a026416683b902560544b3980070a7a36346c58d611b021b4c3f2899482570b3409580071ac104ae095814502b2354c6ea9655040d056606f875d0fca1a3420680071b1629bc5398d812caa0c2c23b88e11136234443a8a2926722cac138826f05961b4c20894330c2a0b24bc28633099251c44c14145800e2e6a095c0071b1903d61078273275501a606f868d27563e6408d88f30bca18b498d8893056a4ce2032c663103d017602e806501ea01a40ca814481eb01740c6806587b60192034c06900ba369c1ee806480bb01740958159000e35140b3805d025605640ba8cab000e35147f4889f12621cfc07a4175800e0174095815902e905de3f98fe90da6228444f893912621c843d989c082cf0ff40b3417587f63512095cdb9025605da0b3c1771b7501760ba8ba902ea01741fd806880bb05d40038d4502ea06ac0d381910fe65c6c45288d1109208bc655859700ba30c409393a101eb0f8c0b3405d80ba03d404c855d062a10fc7908dae8357001c1fe8d44834f36ec0bac05d01ea192405a817525325aa42c185910b2614fc2a787db186e044c6584175800e2e440ba83fd175d05d60038b910ef605d20cec15b01d10646024819107fa36fa0cac00702eb0f8c0ba41918ef6001c6db817507c601220bac06502ea06446d6819507f632c20cac067175d06460ba817702ce06440ca8aad15625a0c656419580ca17740b3875d00ba03d40ca819d152a2a6465281210b2a3f7c61688f311ea0efc12d8893108a24c419486c9267d06762c89298832b01942ee816700ba03d45ba825b144106461fd817580ca352c4de814480cb019400381751e12001c1f9819d02ef05dc0c8417587de305a032c065000e0672032c17500ba03d41dd86490896019400383ef1a950196003819500ca0fd46a24065846e017407a954b00c906560ca83ef01fd06560b38193032a06761f78d44832b0fbc5268a4902422e420c9c00707de05720b3c1671b3e05646cd41679b36059c6d08193174a0fbc1fd8d97109a328a0b3c0b50fee062c0b383ff1945059e6cd8ba5032a059c1fb8d3e832b365c5d280671b35064e0038d3e832301946e0412b825606446d583ff00ce32ba0c8c19100ba4efc07a4191832205d40c6419187da5aa20acc17502ee05640c6c3fd0289060e2c9854d046210240d48e5b273a030406180fc82ef05d403281591b5905d61f783f300ca001c6a541679b3a07546cc412b80ca2ebc00383fd17210196032812b000e2e42095c06502560fec5ba412b80ca0fbc34f8ba680cb04ac03283fb000e3522095c12b02b205141fd8064828b001c6a040d981b2233c4e6853f00e604e2095c3f100cb04ac6578167195a27bc118817511e623e446688eb105e24a403286d30b221b743378ca72676523c79093f1005a028c0a24175995a017407a95150af62fbc1668ca880cb1f9c03286a482cf32940acc54d2d5104ae09581590d3e36a20acc12b02ce21346d58a990b2a06f49d588f3112623d4498815907c6365a0b3c007109a3502095c00707de04ac2ca815d149a)))) (q (q (ReplayFast.packedGroup 6 0x2f3a005c01b008e002c02e804f003a08842c6889d2636012403393d117a9019e02e804f008e006c00e82210b1a228c494838b01ae1fc414e93068093011c00d804f003a08841c580d70252006c2c688a511f60e2caf1853f02d6048a00ec05d008e1a34094804f01be012400e96b901ae0a7444e805fa63628a2024c0df0d1a061414c829b0be5011e005804f008e14fc23981930036017c03380710442027463a804911fe229c41d407188e614fc027838b0ea601c475a406797ce1d4c639405f8a7e02aa024c7e7025216da023c1930092002c094804f00361fd40338be718e638acadc804700bd019e015801b0092013c680905b28e60a941be800d23fd012602780670092006c2a78b36809301e4024804f076201d203cc5570093019c024800b00ba04a40278be70b3a20bc47c80790a7e14cc3ee83f7003501e602e800b00ce013c0948be70b3a20b44438829263601e44668f7b087e50ec711407997ce013c0598dd9028609a203ac00d16420d72033c05d0442037c0058c730a2e01241718129009e155c62e806700361fd403a841d12b2554c049889d0806160c03e931b117e09047ec882718ea1a7cac74075809e0df41bf979b1881019e0058c7318ba155c024805d009e0fdc3428c7518822c0c43b88fb1fbe01d2005c05d0252013c3f68067009201ec29f85b711e623fc98d88a700165ed400d807918ba4f4458182672f66310203cc22102521fb429f85b711f220bc06f80f700fa02a406e89d713b623cc98d88f71272237405a8c630de25ef49e8881306061a3c34880a100fe0a9439086c9011a1ab403c846508e2135a046c6f12d3214a422381492b6d01fe37889d713b604a43f685b711ee2374a2d8f010bce01e436583f718e901e64298983101a0524295400b80ce04a43f6807b0a7e16dc47c882f11e64c6c47b893911ba017402783910b3a26944d0808d17b21bc42ef945b302a3c0435595ed02061ab42f3807f00f25ef431893d1088e260c45f868f2af2002a046c04f148e019c02e81290fda01ec29f85b711f220bc2ce8bb728ea006c479931b00ba5ecc13393d117a501ee033805d0252013c03d83910aa6291ca8a9475239623e400d882f0b3a0e645db407b80ce1c3c02e804f00f60234adc979b164202ccbc78c40811b01ec110804f00ba037c03381292c2a472c47988f9263620bc07b829927a2317203dc22100ce1fb402e8129009e0df462e807b2c2a3f54479931b119a4f44581943b053a310421f8f011ef6318a03dc0672a4d01d61fa8bfa80cf013c31b805d0d1a04a42a6950480cb0d74027c06500ce013c00382e480cf0234033800700ca33c2033c04f00ce0fbc0038b7c80cf013c033820f000e01946758a1514320484b14400181be000409388468003037c346840d0fca01d403d8877112e253c0008309260a06fa03dc849040a058c9d0406587de013e0468067009e019469b801b190a001c67583e304963432032c01b0456083c03d80652606501203dc01b04e64a62032c01b041e08ac3f984eb0b69013e03381c1011a029c0608ae10786083c00d87f302fa01ecb548a35146e08aca0288a3125222944688407000e013c69180c30c525f04074868b2b4a19b40ad861100c9030e10780c917110306046806707c21c3c107801b045650144518929018234dc5c48a37146a067469140c1841e08aca0288a511f61fcc2b540a7800e019c1be83fb043e1d4401580390e1502361ff80b507e6001c00d808d07fa1fdc0c58ceb01fe33a40e38b7c811b0fcc00d80a706fa019c1078317011a32145b892291005023600d837d011a154c35440a780ce083c04680c3062e154c0608b712e6223fc4538579014d030604680c301820fcc03380c3062e154c354801a81870ff404e87508183019c18b838f014f0fcc00d408d800e0ff4675406780ce001c1f78c0080cf006c60796a9293614fc2c1806704820f82033cc0f0036526c2c88c1480b7474c87483590ad204443134041814e2e6a01ac02d07f6019c02d8035062e006c02e8041011a2e3c34f8b70811b0724107801b0fe604140f280f4808300d40e48067005a021c01783170036083c003805d00822e22033c035003600b402d80671712083c3f983172e36227c4988d3704e6148c3104067ad52006a02dc3fd0059010651a8a37190a037c3f989652e361c7c2f2862d2a021c5caa9805b059d00b601a8007005a0ffc07f804100362df40338cea808300b41888099005a001c020853f1656054c9ba83b32f2a0c8c046845b030e113415f833f01d61ae2046cb2b26ea02d446992810f8a125c162878f091a13d2020c0350092001c2228099005a0ffc07f805d011a0e9c0208089014f4ea45cb404180ba001c02483ff01fe0e9c05380b5005e07245cd8d6f1b16037c06080c300821bac3d983e705de0c6c6b04041800e362c6b78b9b009211141ff81c900ba1a34390862b03ea099c409931b113a0102061c1c91282229c02040c1abaa0e9c04c877b0d921c6c060846709021934061803920b653040f540c388ce0e9c04c928f265e1564270821d0e5903068ff811100721092053c4452396156401c80a7173635bc6c58d810de259ec36d86c90c5602fe0888aea814f02243548b96811b01a41d980df088a02246b78d8b0d66354c38b86f3294e1b6a034cb971736) (q (ReplayFast.packedGroup 6 0xd6c03092a322fd00ce009804b004300bc0098007004200f424c84ab2b46093c008803b001e00cc1ac808b08e22be4003806b10be20dc0218161237643ac8eb91dd1526165cad6403d849e004c007803306b2022c2388007007e00f4024403f8022003c009824f00660d64045847115f200bc09b901a807b00440078013049e00cc1ac808b08e22be4017800700d6217c458804302c23ed405881188043003c0098033049e0d64232808a80270d1c1a480210022004c01e84250546042a01ec03d0027001c009815d001e0df40278b7d02c20edc1d78019003622243aa88a510620cc46724013868e0d2401f96d70026004408582a308e2109201fc013007b0044251807905460232009c03d001e013c0b0820f06fa001c008824f07f60d1c1a483ef07c60e741db85f900363e1c08588a1113a221c009403d894e119c007804f06fa004412782ff07f60d1c1a483ef07c60e741db908b0282006c01e82d305aa119400783170036013c0b080070022072472a88a1113a221c21e80130c12416c0ab9394807b0b0c02e94bb000e095442f882510ae22d4007820f0d1a013c0b080112a0200fc44e931b060e0c147ec807d01c6020c03a4013852a101c007831701da3dd402b8059045e54cc12b8cfd035231f2007c013049e00441608467001e0a447239058806301bc21e87cb0e55003e05a803d001e00c400982910022093c003803905820944233885f1036391c0b492272f9a116c924403d80620a44b5f885f1036014c01e824f00260044038845b058101c61278013000e00c41488061959e46dcbe6830e801f00cc127801306b2004401e819f000e01842fd845b001a003c713872b07fa2d5a030c24f0026004416040538026093c0088467058100f6038801381220d1c0088291049e00f401d96bf10be22c473c80130692014c01e84ab00c1004e009853f069200f4b6b40138026024c148824f002200f401d96bf10be22c42f897e481270a444b5908c8027004c01e91da802711c401e801323bd014e01e90ea80270a441278011007a00ecb5f885f1162004c127801100764cc2009c013002200f482c40138522093c008803d00765afc42f88b11f6a093c01e862b069200445408013052200f4127801100765afc1d690eb000e215c2f8839b07660ed41be823f0a16317c029815d12ea2b6c40b8adf0d3618b424a837707aa297c3314053875a0ecc01e824f002218ac8758349215a142c62f8a090576014c2f8839b0aca0f8c1e2809308de0c3408a932e8127001c01e80330022093c0c394bb237647548eb8101085d0246540802e807b0d1c01e834900f3004483184a3029500f62538a81007a128c1a48011150201e4046c467019501e6249834900f243d42f88007052200c41288857116a21ec019823f216648248e08f5123de1abc19381010856041c0e8836d014619fc0528b1d039a2c4c07881c30e96024203cc49306920a4403c850b23e602e485c4079800e0a4404680b900f102463b28246811b0044127908b21f64264af3909280670cf40198467066a0442045c011033e010a03fc15d00fe022c6a7407f82ba022c3c28d7480fb037c07180c680eb40942439020808f0e2c1c6811c80670cec19e803280870044127804f079a2be42fd800d270900ce19a824f00ea02d42fc8007002200cc42f88b10086115c54d87b6808701d40038011033e011c021804f0d3201f461481eb15d501f618e83e307de0ff41fd8aeb03d60472021c04320ae41c40b6902a80eb0cd403a807b800e568c023407580e2013c202932e80e3093c2df4061a3c6142c8ee40478022093c3d040438e8a5b0a008c46900c200440c4812f030204d40b08047049e010c30e802d016a1f3c180802f0d4e0b8472389432339010e0308011031204bc0c0824f016a16f43e7401188d2011c72380070022013c0308043049e01c4bc982af08ba01d439581d680eb00e4003804f2f5e20842ad934123b60ea4276806e80e300e40038791111500460308347008e013c1fd806100720b8c021824f00ce11a422e813b00222cf2033c03906aa1a62030c04700e601d41be879100c20ecc1d7820f000e006c033801916fa2224b5c88a510624cec6724067808e01d403083b3075e0fec03983fd00e1018603a879108ea011c02782ad000e0184239846908ba0f0442b8801000e093c723806703b90186234806080f343bc8f7850b23e501862398641008e11d403a8a81009e001c723845d075a0fec11d83c110ae4acc40082ad0a4e093c17f83fd07c601840af80678a2e475497c917e80c3093c17f823b08ba011c027809701223364030830100f10186030865b2976045403340799c8e475413a917e80eb11a4239807301ae11d4023824f1c8e001c5fb845d049e074c8ea874323bd01c60e4848e80cf018c25a4047808e001c234807301ae0a8423a8049ab46477a023c997031e065c2348796807f10647c38224803b1fc4a41400b808e0174094804f0036002c1be96b9114a22744518831263624a400e816f0441007602e804f008e006c005837d016a00bc0158007003a099c135826d06ba243c23383490a1e0d14b3581a3007e10e44558801088e568c89c845f0a9e5b3200ec05d003604a4023800b06fa5ae444e931b27a21a34409804f166e195c29f8549121e4c9410982890a76) (ReplayFast.packedGroup 6 0x57429f888901fe14f4034807f0d664eac47b88dd08ca0d4c02e400f8016003c1a28007076a0044395805e8023003c1a4834508ca00e4063400f804a003c23382910022472c02991c5015e0aac82b917d016a00bc2f7801f23a60d5c0118736803f119c9f2401180220094007800b000e52ac3158709003e23bc899402588e2003a00fc00b000e0b640ae97a90d1616a2008c00d001f007c00780110016472c003872a8023001c00f800f00a6472c06b8a1f06ae03bc87484ff008d003e00581f504ce001c0ae800f088a0b64a5580930d1a204c43b931b1062248c00887090016001c0ae868d01121c7c35240118016001c61482d90b4e05742228709011205cc952400f8016007cbd78a1f000e003c04985cb0c3617f42c880250a9e0042012c00b25323072007c00b003e287c003800f004a01bc2518493094e114401880b9095d009650f801186a6017a007c00b003e001c50f870f03ea0a44227802700de1c0402082c10022025c1a18025013a04c4067800e808302bc1a0809d08f1009e00f81f5089e5ebc50f804100be0a04be78026803f11cc1608353003e00e405f401f801614fc003815d055211cc1608353003d010600580070082057200fc00b02f6155c29f800702ba007c04985fd2bc623dc46e846500bb002c01c853f000e4cbc26296a91a9e18546b5401f8016112c0bd853f000e057400f80418b96186c2fe87e50111007e005800702ba044431c89810aae11cc160825d04be00e429f81f504ce1c0c13f87df003e1f84b8b932f09be4d4c2bb85d509561c1c161859b01a603fc98d8041113a02248d48d6e808f002c1428c24808702bc1d1833f1489002e1f7804308ea002a021c04706a2011c1aa80470016119c01c8042809b140402f40478016119c023825b08e200ea023c00b01860034023847106a617ec0cf8539009d011e00580c3001a1714233804704c60af419c8171157223f4575404780360ff41f183fb0016030c0068359063a0134027804700a5013600580c31571010e02f80d100d500ce3b6804e80170fbc0054027815e4d0a008c76d00b201ac02782c108e6140c02f400b8022002c0138033007200fc3a783570eda019c027403f80421e441cf83b503c60d72019c02700160ff400883fb006600fc17b825b04c20d4c1768339009e006c3a7853f265e5c5cb7f8aeb22ca1f048c6403f801600cc00880270eda013cb9f84730077016406d805e80670324013c00b004e00e41a38132804f1194005802700221d3c1a9876d02f2013a013c34506921194042401180161574008874f06aa002c2ae8b17002217ac06680af016e54a402c850308d201aa008c3b70017032c00880330016096c0658027002200cc1be800b05820fec01d4033804e058401c801101960df4b2d80c1006a2be41ae833b0161009e0658011004e0df4005825b058201cc239837d00ca099c03c805900be1c7c0b68c5718e614bc5b6400b809e006c005838b2df9009e0b0801101960df4b2d801b004e00d41c6835d04ce00fc060853f03920ff4019403f86ba596c57c80b1067a0312008c0cb01220df403280110072021c171802f009a01e43b683e307f6017c027871f012601745b08215072a01cc234845d00d6010c18c957d009203cc4868911093220a44368919007e224c976893328bd0246008803901960df4043965b014204bc060807900be1c7c0f48109015a1f3a008c0cb06fa00440328087009a1db402c804f058211cc062805f01220ff4281824900d501361be82f711fa027c1318261014e096c1f183fb009e006c13b81a12cbe0ff419c838b071a05fc3a387f3280e06a496c811718ee1a2c070889d18ca11ec1af40118196596c01380dd0a7e11cc0e4837d0176006c1f183fd009a229444f88fb1262004457c837f071a098c1768a0501664de4aea8dd481bb032cb2d837d033e030402f808f018a01e402c871f062e0d740cd83fd0dd2181c06dc50300d501960fa80648197030c02980cb06ae00e48e9811127cd032e061805306a602fa061c0c3068a01ac0658039069e017c068c5010095032e06180c986920d14063c05900d6143402540c386920d14025834700b2142c2518056818302bc55e408580be0164282804a80770c0401d4033860200ca014c301005100d61808034805b0c04016405d810a0172005c301001502ee4fa805c801f003c08640b986020b6a059c1df00b902c6180828a8157169402e40a9801e462a053c28300b90296518805c81470c0410d40a19392017204ec3011355024e0aa805c8123003c21a408d801e5f82045d4c900b9020e433805c80f70b5c02e4079801e450a03ac27b00b901c613e805c80d7003c89b4061801e435202fc00f227d016600790ce80af003c8a04055801e40da029c00f2269012e00791468093003c84e4043801e44e201fc00f227500f6964805c807708ec05d403380ba0134b54889d17c6017c717401180220c5a010c3b5076e013a009c3ad075e013a008c1c904e6257c69b8ab5054d003e05a80130022093c0078af908ce01ea007c00f002600440108039002a00bc2f8803300760344007804f000e004412795cb2d6e46dc82c89eb00aa039a01dc033001e013c0b080130022008401c802f0be2001c127884b04aa217c42e881b111e0d5436095cb2d6e07ac1cb90592b56))) (q (ReplayFast.packedGroup 6 0x583c3e2800501060ebc1f880ff07b61f1c11c853f00720a4c00680af06260ce41a9825f014a02ac0cc803d00e2054c161807b0bc21b1c262800f1fbe5a1447b80d11666007a007c007004e00c4008889928bd00360048001075e16fa005c009000e00ac00083af07e203fc1ed960f0f8e3c2405b80252d0a0364161803c800b00241488001075e051c0b080288003001c00280af068a0004005804f022e006401280230102003a005c007005600240008005068a0fcc00580c5008e02fc3f8803280170024003800b000200141ed835301da002400383f101fe000401686d32405002e0158009000e0004002834507e614fc00680c5008e02fc3f8800a801b0024003853f05220004002834507e203fc1f983db06720d4c016800d011611c400980230dc20242009c009000e00141a283f101fe00040168039015e019413380131fbe57c447980d1013e02740c189b88027001c9848030801b002401580070fca0a4407f8123081a037c34680290112009c079875d06ca00c496c80110de21052000c009000e00141a283f101fe048c1f980af096e0f6c1a98001008e030c065840b028606a4085802b000e031429f973111e6095c070805a800300141a28353015e042c00480070056001425b8017009e097ca9f820b068a0d4c1ed87fb07e203fc09183f3015e14fc158800d12de0424b0587bb0c9a000403a803d058601ec4a580fb0026049c39a86030dae1b3c013805d010a01fc00f95bf04ca1a2c070966f0882076c42a4013800e008cb428090800300240038005068a003425b80170002013a002c009000e0fcc0098005075a0ec402240058056001c00483f3002603143f88047000a02fc02280338aa6002ea5480890116030a002c009000e0fcc009804707e203fc3fd8005022e046436481110015004e003800900560fc407f83db006600b401b801306920d1c31b80c708ce01e201bc007006e00cc076805e806f0024003853f07b60fc407f8033005a048c2df804f00a60e4406a403380120ec400480070ff60fc407f83db000a045c08c86c906aa0444030812700462674048402d800e00ac05380ad016e009409080b8800b0024238803308e60012015c0070225008608987e5016e02cc050875d021d006e089811d09aa01a200cc53f0462013c06a81130a7e013c3f8808102ca3f54034400f8722415a005c12701190006004973d01fe112c1488029024e042408980012e620b1c47b824311ae08f4213842d0a210006004973d0212002406280e901fe049c091811307b61cd4079802702561df400040098016119c0048345069201ac025800f009900260058009001e11d400a400f88e2002e0058009000e044c00d800f002a0df41a280790042006407f802b0c6e59f4012402b8012001c00c80ff003659f402040218012001c005800f002a0d1402f8021076e0e7c1ae92a3007e01bc3b084a7078e026c02b8211041218fc084400f8012001c089801b015e01e40078791017a006402c803701fe012405481c5022a18dc012400f8012001c057800b00be014c007806d08ba3dec078400f8012002c01597af025a4d0403b8469001200ac08680af000e042402b80cd012a023c07c80632b9a00ea005c0090036001c08d853f0226002c007802d2d722144082402d8012001c007801b2d52047a007c009000e03d2005c55d00160d1423980090a7e001c00d804f001e5aa4011400f8012001c00d8753071603da005c473001214fc003811300aa01e4005800f06fa0edc07e86370209003e004800715f203d2005c009000e013c1528103010203da004c0990012003c07780070132002400783b302c20a4402f802d04a60adc00680f10c8e002c0a980750d7e039c3ea878b00f600f204cc009001e0ecc0168abd020d00b604c800e8017002c01640198016006203bc00b00ed035600580d4808b002c022412b80160692091c00b05e9047e0058770823b002c3d340038016000a08dc00b0d3904660058820822f002c3a84037801600da08ac00b0369044e005815c802f002c00b4111801607ca086c00b0755042e00589928213002c29e41078016181207fc00b01fd041600588168207002c56f41018016162a07ec00b0a4103de005837481eb002c10f406d801601b200ac00b002901be005806e81e7002c17740f180162caa077c00b056503b6005872a80a3002c02840eb80164d32074c00b14e50396005897a81c7002c4bb40dd80162df206dc00b19e1034e0058ba081a3002c6a640cf8016361a065c00b1acd03260058b9a818b002c6c640c38016356205fc00b1b2502e60058c28816f002c6b240b380163612058c00b173d02b60058a82814f002c53f40a18016355a04fc00b14a102760058a4e812f002c544409380162a1a048c00b1835021e0058b94810b002c52b407f80162952034c00b1af9019e0058b9880bb002c6ae405b801635fa023c00b185501060058cea8063002c6a9402780163582012c00b1b15008e0058c24803f002c6af401180163602004c47108ca002c007855d000e14fc0b08291005a024c00483ff01fe01a41d9968900ea02641608559001600e4003815d06a60ce402d96ff0d660174a4c93aa8013002c0078161052200b41d9809301320b042ac855d002259cc0a68353022200e41a980090b365c5a008c00b000e) (q (ReplayFast.packedGroup 4 0x336c47a88450b810006003800900023c241d781470472583c1f887c501fe048c002800b018a02fc0068011128a151c067400d8056001c0048f09075e051c05f80db0c6e583c3e2853f08e206dc03c80430201002e0048007000a00041d783f101fe051c784800b002a004403980af01ae11d403c871f004a006c18b400b8012001400083af07b6583c3e387c307e208e40a380b50072003400580af00a202ec055819926e600f40a9814d029e03ac6818a25096a2bd42d0400b8012001c0158039001a002c002800107e203fc007859500ae11c408a863700f1003e0048007075e014c01c823900820e1c239886b00610036004802b000e00e40028001075e0fc407f812307b6583c3e287e104723c240b0840d01be1a3400680af0086066409e81530042003c2ca801d0069003e0038123004e59541c4400d801200ac003800500020fc407f8123001a165400e811500ad0036004802b000e0ebc029960f0f8a08e47848025008218dc1c380790062028c5ef4005801200ac0038001075e0fc407f83db2c1e1f1c3e280b5005e051c78480050106003c0088039001a031404b8093017e032c06180d92e6206a401e88f311f20b0c449892907960f3c18f864f097213e2008c009075e030402f400f8012001c78482cd01e1003600480070002) (ReplayFast.packedGroup 3 0x480070002000c78480b101920fcc1f880d307b603fc04381230eba5a02001c02b000e00040648221025200140588553000603744e5806680070024015800700020014001808b0d1a10341d08221019202c42a981290fe2038c07283f107e60f6c07f80d3010e12fc2ca875d0352185c4ce88f311ea07f49fb866d108a1bac377871127420a1c3318125103e01f2002c009000e000411080c9000a037400b973d07620fcc25b97f307b603fc0698053063a144c04340058012001c53e80ff00020f6c1f9808701a60014004800707761fec0884005800e000406481a90442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36062 : (runProg 6 (evenMask 217) (s36062,get4 s36062 0) p36062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h88 h90 h94 h100 h102 h104
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6688,(R u1 Z3 1)⟩,⟨(R u15 Z738 15),(R Z4160 u103 103),(R (R Z7559 u24 24) u88 88),(R u15 Z738 15)⟩,⟨(R u94 Z1546 94),Z4921,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2572 113),Z5742,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z158,Z3560,Z6877,Z158⟩,⟨Z952,Z4306,Z7845,Z952⟩,⟨Z1887,(R Z5065 u103 103),Z1887,Z1887⟩,⟨(R u102 Z2799 102),Z6062,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,Z7108,(R u1 Z414 1)⟩,⟨Z1129,(R Z4541 u120 120),Z1129,Z1129⟩,⟨(R u42 Z2150 42),(R Z5239 u103 103),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3050 127),(R (R Z6238 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z593,(R Z3992 u72 72),(R (R Z7315 u24 24) u88 88),Z593⟩,⟨Z1400,(R Z4771 u72 72),Z1400,Z1400⟩,⟨Z2347,(R Z5404 u112 112),Z2347,Z2347⟩,⟨Z3188,Z6479,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z6723,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4202,Z7647,(R u15 Z759 15)⟩,⟨(R u94 Z1645 94),Z4946,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2632 113),(R (R Z5834 u103 103) u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,Z6907,(R u1 Z200 1)⟩,⟨Z985,Z4346,Z985,Z985⟩,⟨(R u102 Z1959 102),Z5087,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6108,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z460,Z3823,Z7165,Z460⟩,⟨Z1254,(R (R Z4638 u103 103) u120 120),Z1254,Z1254⟩,⟨Z2203,Z5267,Z2203,Z2203⟩,⟨Z3092,Z6328,Z3092,Z3092⟩⟩,⟨⟨Z616,(R (R Z4037 u72 72) u120 120),(R (R Z7405 u24 24) u88 88),Z616⟩,⟨Z1425,(R Z4798 u72 72),Z1425,Z1425⟩,⟨(R (R Z2397 u106 106) u112 112),Z5453,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3220,Z6555,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z6759,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4244 u120 120),Z7733,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,(R Z4988 u120 120),Z1782,Z1782⟩,⟨(R u100 Z2683 100),Z5970,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z249,Z3661,Z6978,Z249⟩,⟨(R Z1022 u88 88),Z4428,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2002 u40 40),Z5143,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z6150,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3864,(R (R Z7211 u24 24) u88 88),(R u15 Z517 15)⟩,⟨(R u90 Z1323 90),(R Z4700 u120 120),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u42 Z2243 42),Z5316,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3113,(R (R Z6371 u24 24) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z671,Z4076,(R (R Z7497 u24 24) u88 88),Z671⟩,⟨Z1445,(R (R Z4851 u72 72) u103 103),Z1445,Z1445⟩,⟨(R u49 Z2524 49),Z5508,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),Z6591,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R (R Z6804 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u90 Z907 90),Z4272,Z7766,(R u90 Z907 90)⟩,⟨(R u100 Z1853 100),(R Z5043 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2739 113),Z6015,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3722,Z7062,(R u15 Z309 15)⟩,⟨Z1075,(R Z4500 u112 112),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z5196,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,Z6195,Z3002,Z3002⟩⟩,⟨⟨Z565,Z3907,Z7256,Z565⟩,⟨Z1355,(R Z4738 u72 72),Z1355,Z1355⟩,⟨Z2295,(R Z5359 u112 112),Z2295,Z2295⟩,⟨(R u63 Z3137 63),(R (R Z6396 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z710,Z4116,(R (R Z7529 u24 24) u88 88),Z710⟩,⟨(R u94 Z1530 94),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2540 113),(R Z5660 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,Z6654,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3323,Z6695,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4174 u112 112),(R (R Z7563 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4926,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),Z5746,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3578,Z6883,(R Z165 u36 36)⟩,⟨Z965,Z4311,Z7852,Z965⟩,⟨(R Z1896 u38 38),Z5071,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),Z6068,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3773,Z7117,(R u1 Z426 1)⟩,⟨(R Z1154 u24 24),Z4545,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2154 42),Z5246,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3061 127),Z6260,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z602,(R Z4004 u72 72),Z7338,Z602⟩,⟨Z1404,(R (R Z4780 u72 72) u112 112),Z1404,Z1404⟩,⟨Z2352,(R (R Z5412 u112 112) u120 120),Z2352,Z2352⟩,⟨(R Z3200 u30 30),Z6535,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R (R Z6734 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4210,Z7651,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4950,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z5859 u112 112),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3620,(R (R Z6946 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z999,(R Z4354 u112 112),Z999,Z999⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5096,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2912,Z6122,Z2912,Z2912⟩⟩,⟨⟨(R u42 Z474 42),Z3829,(R (R Z7174 u24 24) u88 88),(R u42 Z474 42)⟩,⟨(R u90 Z1262 90),(R Z4648 u103 103),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2212,(R Z5299 u112 112),Z2212,Z2212⟩,⟨Z3096,(R (R Z6350 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),(R Z4044 u72 72),(R (R Z7409 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1429,(R (R Z4809 u72 72) u112 112),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5461 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z6562,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R (R Z6765 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4253,Z7739,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),(R Z4998 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2693 100),Z5990,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z271 u38 38),Z3668,Z6995,(R Z271 u38 38)⟩,⟨Z1037,Z4452,Z1037,Z1037⟩,⟨(R u42 Z2086 42),Z5147,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2965,Z6158,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),Z3874,Z7218,(R u15 Z525 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z4712 u112 112) u120 120),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2249,Z5325,Z2249,Z2249⟩,⟨Z3118,(R (R Z6381 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z693,Z4080,(R (R Z7506 u24 24) u88 88),Z693⟩,⟨Z1467,(R (R Z4856 u72 72) u120 120),Z1467,Z1467⟩,⟨(R u113 Z2528 113),(R Z5605 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),Z6607,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z6826,(R u65 Z126 65)⟩,⟨Z922,Z4292,Z7786,Z922⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5047 u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2753,Z6023,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3732,(R (R Z7083 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1086,Z4510,Z1086,Z1086⟩,⟨(R u42 Z2138 42),Z5203,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3012 u106 106),Z6200,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z579,Z3950,Z7282,Z579⟩,⟨Z1366,(R (R Z4747 u72 72) u112 112),Z1366,Z1366⟩,⟨Z2312,(R Z5365 u103 103),Z2312,Z2312⟩,⟨(R u127 Z3152 127),Z6411,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,Z4126,(R (R Z7537 u24 24) u88 88),Z715⟩,⟨(R u94 Z1534 94),(R (R Z4902 u72 72) u120 120),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2544 49),Z5697,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z6660,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6703,(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4184,Z7591,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4934 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5750 u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3587,Z6891,(R u100 Z177 100)⟩,⟨Z970,Z4322,Z970,Z970⟩,⟨(R Z1923 u103 103),Z5076,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2824 63),Z6083,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,Z7134,(R u65 Z441 65)⟩,⟨Z1171,Z4549,Z1171,Z1171⟩,⟨(R u42 Z2158 42),Z5256,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3075,Z6288,Z3075,Z3075⟩⟩,⟨⟨Z606,(R Z4008 u72 72),Z7356,Z606⟩,⟨Z1414,(R Z4784 u72 72),Z1414,Z1414⟩,⟨(R u42 Z2360 42),(R Z5416 u120 120),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3208,Z6540,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3397,Z6746,(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4232,Z7674,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4962 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,(R (R Z5870 u112 112) u120 120),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R (R Z6954 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1010,(R Z4359 u120 120),Z1010,Z1010⟩,⟨(R u102 Z1968 102),Z5101,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2926 49),Z6134,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3847,Z7186,(R u90 Z491 90)⟩,⟨Z1277,(R Z4682 u120 120),Z1277,Z1277⟩,⟨Z2223,Z5306,Z2223,Z2223⟩,⟨Z3101,(R (R Z6361 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z632 15),Z4056,Z7430,(R u15 Z632 15)⟩,⟨(R u90 Z1433 90),(R Z4827 u72 72),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2476 u40 40),(R (R Z5485 u103 103) u120 120),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3235 63),Z6568,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,Z6778,(R u65 Z71 65)⟩,⟨(R Z885 u26 26),Z4263,Z7756,(R Z885 u26 26)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5007,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2706 49),Z5995,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3686,Z7041,(R u102 Z283 102)⟩,⟨Z1051,Z4468,Z1051,Z1051⟩,⟨Z2099,(R Z5184 u120 120),Z2099,Z2099⟩,⟨Z2976,Z6164,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z544 79),Z3879,Z7235,(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z4720 u112 112),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u42 Z2258 42),Z5346,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3122,(R (R Z6385 u24 24) u88 88),Z3122,Z3122⟩⟩,⟨⟨(R Z697 u30 30),Z4104,(R (R Z7510 u24 24) u88 88),(R Z697 u30 30)⟩,⟨Z1473,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1473,Z1473⟩,⟨(R u113 Z2532 113),(R Z5639 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),Z6614,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z6843,(R u65 Z130 65)⟩,⟨Z935,(R Z4298 u112 112),Z7807,Z935⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5053 u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2776 u38 38),Z6030,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z364,Z3756,(R (R Z7089 u24 24) u88 88),Z364⟩,⟨Z1109,(R Z4523 u103 103),Z1109,Z1109⟩,⟨(R u42 Z2142 42),Z5207,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3024 63),Z6215,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z584,(R Z3980 u72 72),Z7286,Z584⟩,⟨Z1382,(R Z4751 u72 72),Z1382,Z1382⟩,⟨Z2318,(R Z5370 u120 120),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z6442,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4130,(R (R Z7543 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4908,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2548 49),(R (R Z5728 u103 103) u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),Z6669,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,Z6714,(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4191,Z7619,(R u79 Z752 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z4939,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R (R Z5824 u103 103) u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3596,Z6897,(R u100 Z187 100)⟩,⟨Z978,Z4327,Z978,Z978⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5083,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6094,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3813,Z7159,(R u65 Z450 65)⟩,⟨(R Z1179 u88 88),(R Z4628 u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,Z5263,Z2191,Z2191⟩,⟨Z3085,Z6310,Z3085,Z3085⟩⟩,⟨⟨Z612,(R Z4030 u72 72),(R (R Z7398 u24 24) u88 88),Z612⟩,⟨(R u90 Z1421 90),(R (R Z4791 u72 72) u103 103),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u102 Z2382 102),Z5449,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z6550,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,Z6752,(R u1 Z42 1)⟩,⟨(R u79 Z790 79),(R Z4240 u112 112),Z7684,(R u79 Z790 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4979,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),Z5954,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3645,(R (R Z6958 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1018 u88 88),Z4366,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1990,Z5127,Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z6139,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3860,(R (R Z7206 u24 24) u88 88),(R u90 Z502 90)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4692,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2238,(R Z5310 u120 120),Z2238,Z2238⟩,⟨Z3109,(R (R Z6366 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z648 79),Z4060,Z7475,(R u79 Z648 79)⟩,⟨Z1437,(R Z4836 u72 72),Z1437,Z1437⟩,⟨(R u49 Z2509 49),(R Z5504 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),Z6584,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,(R (R Z6796 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z889 u26 26),Z4268,Z7761,(R Z889 u26 26)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5011,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2727 113),Z6006,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z300,Z3716,Z7052,Z300⟩,⟨Z1070,(R Z4484 u103 103),Z1070,Z1070⟩,⟨Z2122,(R Z5189 u112 112),Z2122,Z2122⟩,⟨(R Z2987 u26 26),(R (R Z6178 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z3883,Z7252,(R u79 Z555 79)⟩,⟨(R u90 Z1338 90),Z4732,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u100 Z2277 100),Z5351,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3126 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4110 u120 120),(R (R Z7525 u24 24) u88 88),(R u94 Z705 94)⟩,⟨Z1499,(R (R Z4891 u72 72) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z5650 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z6622,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z149,Z3543,Z6870,Z149⟩,⟨Z948,(R Z4302 u120 120),Z7836,Z948⟩,⟨(R u100 Z1868 100),Z5057,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u102 Z2787 102),Z6042,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3761,(R (R Z7093 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1120 94),Z4534,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u42 Z2146 42),(R Z5218 u112 112),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3036 63),Z6222,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z588,(R Z3986 u72 72),Z7292,Z588⟩,⟨Z1392,(R (R Z4764 u72 72) u112 112),Z1392,Z1392⟩,⟨Z2342,(R (R Z5393 u103 103) u112 112),Z2342,Z2342⟩,⟨Z3175,Z6456,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z731 15),Z4145,(R (R Z7555 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R u94 Z1542 94),(R Z4917 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2568 113),Z5738,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),Z6675,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z6690,(R u1 Z4 1)⟩,⟨(R u15 Z739 15),Z4168,(R (R Z7560 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R u94 Z1550 94),Z4922,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2573 113),(R Z5743 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z162,Z3561,Z6880,Z162⟩,⟨Z960,Z4307,Z7847,Z960⟩,⟨(R Z1892 u38 38),Z5067,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u120 120),Z6063,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3767,Z7112,(R u1 Z415 1)⟩,⟨(R Z1150 u24 24),(R Z4542 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2151 42),(R Z5243 u112 112),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3051 127),(R (R Z6240 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z594,(R Z3998 u72 72),(R (R Z7317 u24 24) u88 88),Z594⟩,⟨Z1401,(R Z4772 u72 72),Z1401,Z1401⟩,⟨Z2348,(R Z5405 u120 120),Z2348,Z2348⟩,⟨Z3194,Z6487,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z6726,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4204,Z7648,(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),Z4947,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2633 113),(R (R Z5835 u103 103) u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,(R (R Z6918 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z986,Z4348,Z986,Z986⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5090,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6114 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u42 Z463 42),Z3826,Z7166,(R u42 Z463 42)⟩,⟨(R Z1256 u26 26),(R (R Z4640 u103 103) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2209,(R (R Z5288 u103 103) u112 112),Z2209,Z2209⟩,⟨Z3093,Z6336,Z3093,Z3093⟩⟩,⟨⟨Z617,(R (R Z4038 u72 72) u120 120),(R (R Z7406 u24 24) u88 88),Z617⟩,⟨Z1426,(R Z4800 u72 72),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5456 u103 103),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3221 94),Z6556,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z6761,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4246,Z7735,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),Z4989,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z5974 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z258,Z3663,Z6980,Z258⟩,⟨Z1023,(R Z4440 u103 103),Z1023,Z1023⟩,⟨Z2003,(R Z5144 u112 112),Z2003,Z2003⟩,⟨(R u113 Z2955 113),Z6151,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3866,(R (R Z7212 u24 24) u88 88),(R u15 Z518 15)⟩,⟨(R u90 Z1324 90),Z4704,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2245 42),(R Z5319 u103 103),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3114,(R (R Z6372 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z676,Z4077,(R (R Z7500 u24 24) u88 88),Z676⟩,⟨Z1447,(R Z4853 u72 72),Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z5587,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z6595,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R (R Z6805 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u90 Z908 90),(R Z4282 u103 103),Z7767,(R u90 Z908 90)⟩,⟨(R u100 Z1854 100),(R Z5044 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2744 113),Z6016,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3724,(R (R Z7068 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1076,(R Z4502 u120 120),Z1076,Z1076⟩,⟨(R Z2134 u106 106),Z5197,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z3004 90),Z6196,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z567,Z3922,Z7264,Z567⟩,⟨Z1356,(R Z4740 u72 72),Z1356,Z1356⟩,⟨Z2300,(R Z5360 u120 120),Z2300,Z2300⟩,⟨(R u63 Z3138 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4120,(R (R Z7530 u24 24) u88 88),(R u94 Z711 94)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z4899 u72 72) u112 112),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨Z2541,Z5661,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z6656,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,Z6696,(R u1 Z18 1)⟩,⟨(R u79 Z744 79),(R Z4176 u112 112),(R (R Z7564 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4929 u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),(R (R Z5747 u112 112) u120 120),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3581,Z6884,(R Z167 u36 36)⟩,⟨Z966,Z4312,Z966,Z966⟩,⟨Z1897,Z5072,Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6070,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7131,(R u65 Z434 65)⟩,⟨Z1155,Z4546,Z1155,Z1155⟩,⟨(R u42 Z2155 42),Z5247,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z603,(R Z4005 u72 72),Z7340,Z603⟩,⟨Z1411,(R (R Z4781 u72 72) u120 120),Z1411,Z1411⟩,⟨(R u42 Z2354 42),(R Z5413 u112 112),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3201 u30 30),Z6536,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z6738,Z35⟩,⟨(R u15 Z764 15),Z4211,Z7655,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4951,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z5860 u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R (R Z6947 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1000,(R Z4356 u112 112),Z1000,Z1000⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5098 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2914 49),Z6130,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3830,Z7176,(R Z480 u26 26)⟩,⟨(R u90 Z1264 90),Z4676,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2214,(R Z5300 u120 120),Z2214,Z2214⟩,⟨Z3097,(R (R Z6352 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z622 15),(R Z4046 u72 72),(R (R Z7410 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1430,(R (R Z4810 u72 72) u120 120),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5462,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z6563,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,Z6767,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4254,Z7742,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),Z5000,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2695 u120 120),Z5991,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3670,Z7000,(R Z272 u38 38)⟩,⟨Z1038,(R Z4456 u112 112),Z1038,Z1038⟩,⟨(R u42 Z2087 42),(R (R Z5168 u103 103) u112 112),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2966,Z6159,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z3875,Z7224,(R u15 Z531 15)⟩,⟨(R u90 Z1328 90),(R Z4714 u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2252,Z5326,Z2252,Z2252⟩,⟨Z3119,(R (R Z6382 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R Z694 u30 30),(R Z4092 u103 103),(R (R Z7507 u24 24) u88 88),(R Z694 u30 30)⟩,⟨(R Z1468 u30 30),(R Z4857 u72 72),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2529 113),Z5606,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),Z6608,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,Z6827,(R u65 Z127 65)⟩,⟨Z923,Z4295,Z7788,Z923⟩,⟨(R u100 Z1858 100),Z5050,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2755,Z6024,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z3733,(R (R Z7085 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1095,Z4512,Z1095,Z1095⟩,⟨(R u42 Z2139 42),(R Z5204 u112 112),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3018,Z6203,Z3018,Z3018⟩⟩,⟨⟨Z580,Z3966,Z7283,Z580⟩,⟨Z1375,(R (R Z4748 u72 72) u120 120),Z1375,Z1375⟩,⟨Z2315,Z5367,Z2315,Z2315⟩,⟨(R u127 Z3153 127),Z6412,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4127,(R (R Z7538 u24 24) u88 88),(R u94 Z716 94)⟩,⟨(R u94 Z1535 94),Z4904,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2545 49),Z5707,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z6666,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z6706,(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4188,Z7592,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4935,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z5751 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z181,Z3589,Z6893,Z181⟩,⟨Z972,Z4324,Z972,Z972⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5077,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2826 63),Z6084,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z7135,(R u65 Z446 65)⟩,⟨Z1174,Z4550,Z1174,Z1174⟩,⟨(R u42 Z2159 42),Z5257,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3079,Z6292,Z3079,Z3079⟩⟩,⟨⟨Z607,(R (R Z4018 u72 72) u103 103),Z7357,Z607⟩,⟨(R Z1415 u26 26),(R Z4786 u72 72),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u42 Z2361 42),Z5417,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3209,Z6546,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,Z6747,(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4236,Z7676,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4963 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R Z5871 u112 112),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R (R Z6955 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1012,(R Z4360 u120 120),Z1012,Z1012⟩,⟨(R u102 Z1969 102),Z5116,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2927 49),Z6135,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z496,Z3854,(R (R Z7188 u24 24) u88 88),Z496⟩,⟨Z1287,(R Z4684 u120 120),Z1287,Z1287⟩,⟨Z2229,(R (R Z5307 u112 112) u120 120),Z2229,Z2229⟩,⟨Z3105,(R (R Z6362 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z634 15),Z4057,Z7432,(R u15 Z634 15)⟩,⟨(R u90 Z1434 90),(R Z4832 u72 72),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2477,(R Z5486 u103 103),Z2477,Z2477⟩,⟨(R u63 Z3237 63),Z6571,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z87,Z3465,(R (R Z6779 u24 24) u88 88),Z87⟩,⟨(R Z886 u26 26),Z4264,Z7758,(R Z886 u26 26)⟩,⟨(R u100 Z1846 100),(R Z5008 u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2707 49),Z5996,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3688,Z7043,(R u102 Z291 102)⟩,⟨Z1052,Z4470,Z1052,Z1052⟩,⟨Z2102,Z5186,Z2102,Z2102⟩,⟨(R u42 Z2977 42),Z6166,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z545 79),Z3880,Z7236,(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4724 u120 120),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2261,(R Z5348 u112 112),Z2261,Z2261⟩,⟨Z3123,(R (R Z6386 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨Z702,(R Z4106 u112 112),(R (R Z7511 u24 24) u88 88),Z702⟩,⟨(R u94 Z1478 94),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2533 113),(R (R Z5647 u112 112) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z6615,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z6844,Z141⟩,⟨Z939,(R Z4299 u112 112),Z7814,Z939⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5054 u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2777 u38 38),Z6034,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3758,(R (R Z7090 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1110 94),(R Z4524 u103 103),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u42 Z2143 42),Z5209,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3025 63),Z6216,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z585,(R Z3982 u72 72),Z7289,Z585⟩,⟨Z1388,(R Z4752 u72 72),Z1388,Z1388⟩,⟨Z2319,Z5371,Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z6448,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4132,(R (R Z7545 u24 24) u88 88),(R u15 Z727 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4910,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2549 49),(R (R Z5729 u103 103) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z6670,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z6717 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),Z4192,Z7622,(R u79 Z753 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z4940,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R (R Z5828 u103 103) u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3613,Z6900,(R Z188 u72 72)⟩,⟨Z979,Z4328,Z979,Z979⟩,⟨(R u102 Z1955 102),(R Z5084 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2860,Z6098,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z452 65),Z3814,Z7162,(R u65 Z452 65)⟩,⟨(R Z1180 u88 88),(R Z4632 u103 103),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2192,(R Z5264 u112 112),Z2192,Z2192⟩,⟨Z3086,Z6311,Z3086,Z3086⟩⟩,⟨⟨Z613,(R Z4032 u72 72),(R (R Z7399 u24 24) u88 88),Z613⟩,⟨(R u90 Z1422 90),(R (R Z4795 u72 72) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u102 Z2383 102),(R Z5450 u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,Z6551,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,Z6754,(R u1 Z43 1)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4241 u120 120),Z7685,(R (R Z810 u72 72) u112 112)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z4980,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2671 u36 36),Z5959,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,Z6969,(R u65 Z239 65)⟩,⟨(R Z1019 u88 88),Z4368,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z1998 u40 40),(R Z5134 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2943 113),Z6146,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3861,(R (R Z7207 u24 24) u88 88),(R Z507 u106 106)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4694 u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2240,(R Z5311 u120 120),Z2240,Z2240⟩,⟨Z3110,(R (R Z6367 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),Z4062,(R (R Z7491 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1438,(R Z4838 u72 72),Z1438,Z1438⟩,⟨(R u49 Z2510 49),(R Z5505 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),Z6586,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R (R Z6801 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u90 Z901 90),Z4269,Z7762,(R u90 Z901 90)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5032 u103 103) u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2731 113),Z6008,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3718,(R (R Z7054 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1071,Z4492,Z1071,Z1071⟩,⟨Z2125,Z5192,Z2125,Z2125⟩,⟨Z2992,(R (R Z6180 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),Z3884,Z7253,(R u79 Z556 79)⟩,⟨Z1341,(R Z4733 u72 72),Z1341,Z1341⟩,⟨Z2278,Z5352,Z2278,Z2278⟩,⟨(R u63 Z3127 63),(R (R Z6391 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4111 u120 120),(R (R Z7526 u24 24) u88 88),(R u94 Z707 94)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z4892 u72 72),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2537 113),(R Z5655 u103 103),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z6623,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z152,Z3553,Z6873,Z152⟩,⟨Z949,(R Z4303 u120 120),Z7837,Z949⟩,⟨Z1871,Z5058,Z1871,Z1871⟩,⟨(R u102 Z2789 102),(R (R Z6046 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z406,Z3762,(R (R Z7094 u24 24) u88 88),Z406⟩,⟨Z1121,Z4536,Z1121,Z1121⟩,⟨(R u42 Z2147 42),Z5221,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3037 63),Z6227,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z589,(R Z3987 u72 72),(R (R Z7293 u24 24) u88 88),Z589⟩,⟨Z1393,(R (R Z4765 u72 72) u120 120),Z1393,Z1393⟩,⟨Z2343,(R (R Z5394 u103 103) u120 120),Z2343,Z2343⟩,⟨Z3177,Z6460,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z732 15),Z4147,(R (R Z7556 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z4918 u120 120),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2569 113),(R Z5739 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),Z6676,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3320,Z6691,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4170,(R (R Z7561 u24 24) u88 88),(R u15 Z741 15)⟩,⟨Z1553,Z4924,Z1553,Z1553⟩,⟨(R u113 Z2574 113),(R Z5744 u120 120),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3572,Z6881,(R Z163 u36 36)⟩,⟨Z961,Z4308,Z7848,Z961⟩,⟨(R Z1893 u38 38),(R Z5069 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6064,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z423 1),Z3769,Z7115,(R u1 Z423 1)⟩,⟨(R Z1151 u24 24),(R Z4543 u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2152 42),(R Z5244 u120 120),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3056 127),Z6248,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z595,(R Z4000 u72 72),(R (R Z7318 u24 24) u88 88),Z595⟩,⟨Z1402,(R Z4773 u72 72),Z1402,Z1402⟩,⟨(R u42 Z2349 42),Z5406,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3198,Z6488,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z6729,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),Z4208,Z7649,(R u15 Z761 15)⟩,⟨Z1659,(R Z4948 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R (R Z5857 u112 112) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,Z6930,(R u1 Z207 1)⟩,⟨Z990,Z4350,Z990,Z990⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5091,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6115 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z470,Z3827,Z7171,Z470⟩,⟨(R Z1259 u26 26),(R Z4644 u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2210,(R (R Z5289 u103 103) u120 120),Z2210,Z2210⟩,⟨Z3094,Z6342,Z3094,Z3094⟩⟩,⟨⟨Z618,(R (R Z4039 u72 72) u120 120),(R (R Z7407 u24 24) u88 88),Z618⟩,⟨Z1427,(R Z4801 u72 72),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3222 94),Z6558,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z6762,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4248,Z7736,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),Z4990,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,(R (R Z5976 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨Z261,Z3665,Z6981,Z261⟩,⟨Z1025,Z4446,Z1025,Z1025⟩,⟨Z2083,(R Z5145 u120 120),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6152,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3868,(R (R Z7213 u24 24) u88 88),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4708,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u42 Z2246 42),(R Z5323 u112 112),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3115,(R (R Z6378 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z689,Z4078,(R (R Z7502 u24 24) u88 88),Z689⟩,⟨Z1464,(R Z4854 u72 72),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z5596,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),Z6596,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,Z6813,(R u65 Z117 65)⟩,⟨Z913,(R Z4284 u103 103),Z7768,Z913⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5045,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2745 113),Z6019,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3727,Z7070,(R u15 Z317 15)⟩,⟨Z1082,(R Z4504 u120 120),Z1082,Z1082⟩,⟨Z2135,(R Z5200 u103 103),Z2135,Z2135⟩,⟨(R u90 Z3006 90),Z6198,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z569,Z3926,Z7278,Z569⟩,⟨Z1361,(R Z4745 u72 72),Z1361,Z1361⟩,⟨Z2303,Z5361,Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R (R Z6399 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4124,(R (R Z7534 u24 24) u88 88),(R u94 Z713 94)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z4900 u72 72) u112 112),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2542 49),(R (R Z5683 u103 103) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z6658,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z6698,(R u65 Z19 65)⟩,⟨(R u79 Z745 79),(R Z4178 u120 120),(R (R Z7565 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4931,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z5748 u112 112),Z2594,Z2594⟩⟩,⟨⟨Z175,Z3582,(R (R Z6887 u24 24) u88 88),Z175⟩,⟨Z967,Z4318,Z967,Z967⟩,⟨(R u102 Z1905 102),Z5073,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),Z6078,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,Z7132,(R u65 Z437 65)⟩,⟨Z1167,Z4547,Z1167,Z1167⟩,⟨(R u42 Z2156 42),(R Z5254 u112 112),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3063 127),Z6276,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z604,(R Z4006 u72 72),Z7341,Z604⟩,⟨Z1412,(R Z4782 u72 72),Z1412,Z1412⟩,⟨(R u42 Z2355 42),(R Z5414 u112 112),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3202 u30 30),Z6538,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,Z6743,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4212,Z7658,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4955,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R Z5865 u112 112),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R (R Z6949 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1004,(R Z4357 u120 120),Z1004,Z1004⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5099 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2920 49),Z6131,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,Z3831,Z7183,Z486⟩,⟨(R u90 Z1265 90),(R Z4678 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2217,Z5301,Z2217,Z2217⟩,⟨Z3099,(R (R Z6354 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z630 15),(R Z4048 u72 72),Z7424,(R u15 Z630 15)⟩,⟨(R u90 Z1431 90),(R Z4811 u72 72),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5463,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z6564,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z6776,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4255,Z7754,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5004 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z5992,Z2700,Z2700⟩⟩,⟨⟨(R Z273 u38 38),Z3680,Z7026,(R Z273 u38 38)⟩,⟨Z1046,(R Z4458 u120 120),Z1046,Z1046⟩,⟨(R u42 Z2089 42),(R Z5179 u112 112),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u42 Z2968 42),Z6162,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z539 79),Z3876,Z7228,(R u79 Z539 79)⟩,⟨(R u90 Z1329 90),(R Z4716 u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u42 Z2254 42),Z5340,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3120,(R (R Z6383 u24 24) u88 88),Z3120,Z3120⟩⟩,⟨⟨(R Z695 u30 30),Z4098,(R (R Z7508 u24 24) u88 88),(R Z695 u30 30)⟩,⟨(R Z1470 u30 30),(R Z4858 u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),Z5607,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z6611,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z6828,(R u65 Z128 65)⟩,⟨Z924,Z4296,Z7793,Z924⟩,⟨(R u100 Z1859 100),(R (R Z5051 u112 112) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2764,Z6026,Z2764,Z2764⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3735,(R (R Z7086 u24 24) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨(R u94 Z1107 94),(R Z4521 u103 103),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u42 Z2140 42),(R Z5205 u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3019 63),Z6212,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z581,(R Z3976 u72 72),Z7284,Z581⟩,⟨Z1376,(R Z4749 u72 72),Z1376,Z1376⟩,⟨Z2316,Z5368,Z2316,Z2316⟩,⟨(R u127 Z3154 127),Z6418,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4128,(R (R Z7541 u24 24) u88 88),(R u94 Z717 94)⟩,⟨(R u94 Z1536 94),Z4905,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2546 49),(R Z5726 u103 103),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z6667,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z6712,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4189,Z7596,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4936,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z5752,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3591,Z6895,(R u100 Z182 100)⟩,⟨Z973,Z4325,Z973,Z973⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5080 u103 103),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2847 127),Z6086,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,Z7136,(R u65 Z447 65)⟩,⟨(R Z1176 u88 88),Z4551,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2162 42),(R Z5260 u103 103),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3080,(R (R Z6294 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z608,(R (R Z4020 u72 72) u103 103),Z7389,Z608⟩,⟨(R Z1417 u26 26),(R Z4787 u72 72),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨Z2364,(R Z5439 u112 112),Z2364,Z2364⟩,⟨(R u94 Z3210 94),Z6547,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z6748,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z4237 u112 112),Z7677,(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4964,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,(R Z5872 u120 120),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R (R Z6956 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1016,Z4362,Z1016,Z1016⟩,⟨(R u102 Z1975 102),(R Z5123 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2929 49),Z6136,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3858,(R (R Z7203 u24 24) u88 88),(R u90 Z497 90)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4686,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2236,(R Z5308 u112 112),Z2236,Z2236⟩,⟨Z3106,(R (R Z6363 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z645 79),Z4058,Z7433,(R u79 Z645 79)⟩,⟨(R u90 Z1435 90),(R (R Z4834 u72 72) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2478 u40 40),(R Z5487 u103 103),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),Z6580,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z6781,Z88⟩,⟨Z887,Z4265,Z7759,Z887⟩,⟨(R u100 Z1847 100),(R Z5009 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2717 49),Z5998,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3701,Z7048,(R u102 Z293 102)⟩,⟨Z1053,Z4472,Z1053,Z1053⟩,⟨Z2109,(R (R Z5187 u112 112) u120 120),Z2109,Z2109⟩,⟨(R u42 Z2979 42),Z6168,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u79 Z550 79),Z3881,Z7237,(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4726 u120 120),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2267 u36 36),(R Z5349 u120 120),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3124,(R (R Z6387 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u94 Z703 94),(R Z4108 u112 112),(R (R Z7522 u24 24) u88 88),(R u94 Z703 94)⟩,⟨(R u94 Z1481 94),(R (R Z4881 u72 72) u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2534 113),(R Z5648 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6616,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z146,Z3540,Z6846,Z146⟩,⟨Z940,(R Z4300 u112 112),Z7833,Z940⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5055 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2778 u38 38),Z6036,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3759,(R (R Z7091 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1111 94),Z4530,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u42 Z2144 42),Z5211,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3030 63),Z6219,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z586,(R Z3984 u72 72),Z7290,Z586⟩,⟨Z1389,(R Z4753 u72 72),Z1389,Z1389⟩,⟨Z2321,Z5372,Z2321,Z2321⟩,⟨(R u127 Z3165 127),Z6454,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4140,(R (R Z7552 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R u94 Z1540 94),(R Z4913 u103 103),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2550 49),(R Z5730 u103 103),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z6672,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,Z6719,(R u65 Z27 65)⟩,⟨(R u79 Z757 79),Z4194,Z7629,(R u79 Z757 79)⟩,⟨(R Z1629 u30 30),Z4941,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2623 113),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3614,(R (R Z6903 u24 24) u88 88),Z194⟩,⟨Z980,(R Z4338 u103 103),Z980,Z980⟩,⟨(R u102 Z1956 102),(R Z5085 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2870,Z6103,Z2870,Z2870⟩⟩,⟨⟨Z455,Z3816,Z7163,Z455⟩,⟨Z1235,(R (R Z4634 u103 103) u112 112),Z1235,Z1235⟩,⟨Z2197,(R Z5265 u120 120),Z2197,Z2197⟩,⟨Z3087,Z6312,Z3087,Z3087⟩⟩,⟨⟨Z614,(R (R Z4034 u72 72) u112 112),(R (R Z7401 u24 24) u88 88),Z614⟩,⟨(R u90 Z1423 90),(R (R Z4796 u72 72) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2384,(R Z5451 u120 120),Z2384,Z2384⟩,⟨(R u94 Z3216 94),Z6552,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,Z6755,(R u1 Z44 1)⟩,⟨Z811,(R Z4242 u120 120),Z7686,Z811⟩,⟨(R u102 (R u100 Z1751 100) 102),Z4985,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2681 100),Z5962,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z244,Z3649,Z6972,Z244⟩,⟨Z1020,Z4424,Z1020,Z1020⟩,⟨(R Z1999 u40 40),(R Z5140 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),Z6147,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z3862,(R (R Z7209 u24 24) u88 88),Z512⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4696 u112 112),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2241,Z5312,Z2241,Z2241⟩,⟨Z3111,(R (R Z6368 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z659 79),Z4064,(R (R Z7495 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1439,(R (R Z4845 u72 72) u112 112),Z1439,Z1439⟩,⟨(R u49 Z2514 49),(R Z5506 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z6587,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,(R (R Z6802 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u90 Z904 90),Z4270,Z7763,(R u90 Z904 90)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5033 u103 103) u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2732 113),Z6011,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3719,Z7056,(R u15 Z305 15)⟩,⟨Z1072,Z4496,Z1072,Z1072⟩,⟨(R Z2130 u106 106),Z5193,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z2995 90),Z6186,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z557 79),Z3885,Z7254,(R u79 Z557 79)⟩,⟨Z1343,(R Z4734 u72 72),Z1343,Z1343⟩,⟨(R u100 Z2288 100),(R Z5355 u103 103),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3128 63),(R (R Z6392 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,(R Z4112 u120 120),(R (R Z7527 u24 24) u88 88),Z708⟩,⟨(R u94 Z1528 94),(R (R Z4894 u72 72) u112 112),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2538 113),Z5657,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),Z6626,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z153,Z3555,Z6875,Z153⟩,⟨Z950,(R Z4304 u120 120),Z7839,Z950⟩,⟨Z1885,Z5060,Z1885,Z1885⟩,⟨(R u102 Z2796 102),(R (R Z6047 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,Z7097,(R u1 Z408 1)⟩,⟨(R u94 Z1122 94),(R Z4538 u112 112),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u42 Z2148 42),Z5235,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3045 127),Z6228,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z590,(R Z3988 u72 72),(R (R Z7308 u24 24) u88 88),Z590⟩,⟨Z1394,(R Z4768 u72 72),Z1394,Z1394⟩,⟨Z2344,(R Z5395 u103 103),Z2344,Z2344⟩,⟨Z3182,Z6472,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z734 15),Z4148,(R (R Z7557 u24 24) u88 88),(R u15 Z734 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z4919,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2570 113),(R Z5740 u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6683,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,Z6694,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4172,(R (R Z7562 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4925,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z5745,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3575,Z6882,(R Z164 u36 36)⟩,⟨Z964,Z4309,Z7850,Z964⟩,⟨(R Z1894 u38 38),(R Z5070 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2808 63),Z6066,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3771,Z7116,(R u1 Z424 1)⟩,⟨(R Z1153 u24 24),(R Z4544 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2153 42),Z5245,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3057 127),Z6256,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z599,(R Z4002 u72 72),(R (R Z7319 u24 24) u88 88),Z599⟩,⟨Z1403,(R (R Z4776 u72 72) u103 103),Z1403,Z1403⟩,⟨Z2351,Z5407,Z2351,Z2351⟩,⟨(R Z3199 u30 30),Z6534,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z6731,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4209,Z7650,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4949 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z5858 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3619,(R (R Z6932 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z998,Z4352,Z998,Z998⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5094 u103 103),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6116 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u42 Z472 42),Z3828,Z7172,(R u42 Z472 42)⟩,⟨(R Z1260 u26 26),(R Z4646 u103 103),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2211,(R Z5291 u103 103),Z2211,Z2211⟩,⟨Z3095,Z6344,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4040 u72 72) u120 120),(R (R Z7408 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1428,(R Z4802 u72 72),Z1428,Z1428⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5460 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3223 94),Z6559,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,Z6763,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4252,Z7737,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u36 36),Z4991,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2689 100),Z5978,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3666,Z6992,(R Z270 u38 38)⟩,⟨Z1027,Z4448,Z1027,Z1027⟩,⟨(R u42 Z2084 42),Z5146,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2961,Z6155,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),Z3873,(R (R Z7214 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4710 u112 112) u120 120),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2248,(R Z5324 u120 120),Z2248,Z2248⟩,⟨Z3117,(R (R Z6380 u24 24) u88 88),Z3117,Z3117⟩⟩,⟨⟨(R Z692 u30 30),Z4079,(R (R Z7503 u24 24) u88 88),(R Z692 u30 30)⟩,⟨Z1465,(R (R Z4855 u72 72) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R Z5604 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),Z6600,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,Z6824,(R u65 Z118 65)⟩,⟨Z917,Z4290,Z7783,Z917⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5046,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2750,Z6022,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z320 15),Z3729,(R (R Z7082 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1083,Z4508,Z1083,Z1083⟩,⟨(R u42 Z2137 42),Z5202,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u90 Z3009 90),Z6199,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z573,Z3930,Z7279,Z573⟩,⟨Z1364,(R Z4746 u72 72),Z1364,Z1364⟩,⟨Z2304,Z5362,Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R (R Z6400 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4125,(R (R Z7535 u24 24) u88 88),(R u94 Z714 94)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z4901 u72 72) u120 120),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2543 49),(R Z5694 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z6659,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6700,(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R Z4180 u120 120),(R (R Z7566 u24 24) u88 88),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4933 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2596 49),(R Z5749 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3585,Z6889,(R u100 Z176 100)⟩,⟨Z969,Z4320,Z969,Z969⟩,⟨(R u102 Z1906 102),Z5075,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2821 63),Z6080,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,Z7133,(R u65 Z440 65)⟩,⟨Z1168,Z4548,Z1168,Z1168⟩,⟨(R u42 Z2157 42),(R Z5255 u120 120),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3071,Z6280,Z3071,Z3071⟩⟩,⟨⟨Z605,(R Z4007 u72 72),Z7342,Z605⟩,⟨Z1413,(R Z4783 u72 72),Z1413,Z1413⟩,⟨Z2358,(R Z5415 u120 120),Z2358,Z2358⟩,⟨(R Z3203 u30 30),Z6539,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z6745,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4224 u103 103),Z7659,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4958 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2654,(R (R Z5869 u112 112) u120 120),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R (R Z6950 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1006,(R Z4358 u120 120),Z1006,Z1006⟩,⟨(R u102 Z1967 102),Z5100,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2921 49),Z6132,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3832,Z7185,(R u90 Z488 90)⟩,⟨Z1274,(R Z4680 u112 112),Z1274,Z1274⟩,⟨Z2219,Z5302,Z2219,Z2219⟩,⟨Z3100,(R (R Z6356 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z631 15),Z4054,Z7429,(R u15 Z631 15)⟩,⟨(R u90 Z1432 90),(R Z4812 u72 72),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2475 u40 40),(R (R Z5484 u103 103) u112 112),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3234 63),Z6566,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,Z6777,(R u65 Z70 65)⟩,⟨Z864,Z4261,Z7755,Z864⟩,⟨(R Z1817 u103 103),Z5006,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2705 49),Z5994,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3684,(R (R Z7039 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1048,(R Z4460 u120 120),Z1048,Z1048⟩,⟨(R u42 Z2090 42),(R Z5183 u112 112),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u42 Z2971 42),Z6163,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u79 Z543 79),Z3878,Z7233,(R u79 Z543 79)⟩,⟨(R u90 Z1330 90),(R Z4718 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u42 Z2255 42),Z5341,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3121,(R (R Z6384 u24 24) u88 88),Z3121,Z3121⟩⟩,⟨⟨(R Z696 u30 30),Z4100,(R (R Z7509 u24 24) u88 88),(R Z696 u30 30)⟩,⟨(R Z1471 u30 30),(R (R Z4877 u72 72) u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),(R (R Z5628 u103 103) u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z6612,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,Z6842,(R u65 Z129 65)⟩,⟨Z934,(R Z4297 u112 112),Z7804,Z934⟩,⟨(R u100 Z1860 100),(R Z5052 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2768,Z6028,Z2768,Z2768⟩⟩,⟨⟨Z354,Z3739,(R (R Z7087 u24 24) u88 88),Z354⟩,⟨Z1108,(R Z4522 u103 103),Z1108,Z1108⟩,⟨(R u42 Z2141 42),Z5206,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3023 63),Z6214,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z582,(R Z3978 u72 72),Z7285,Z582⟩,⟨Z1381,(R Z4750 u72 72),Z1381,Z1381⟩,⟨Z2317,(R Z5369 u112 112),Z2317,Z2317⟩,⟨(R u127 Z3162 127),Z6434,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z719,Z4129,(R (R Z7542 u24 24) u88 88),Z719⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4906,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2547 49),(R Z5727 u103 103),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z6668,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z6713,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4190,Z7618,(R u79 Z751 79)⟩,⟨Z1606,Z4937,Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z5823 u103 103),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3595,Z6896,(R u100 Z183 100)⟩,⟨Z974,Z4326,Z974,Z974⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5082,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2850 127),Z6087,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3811,Z7158,(R u65 Z449 65)⟩,⟨(R Z1177 u88 88),Z4552,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z5262,Z2189,Z2189⟩,⟨Z3082,(R (R Z6296 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z611,(R Z4028 u72 72),Z7391,Z611⟩,⟨(R Z1418 u26 26),(R Z4788 u72 72),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u42 Z2367 42),Z5443,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u94 Z3212 94),Z6548,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R (R Z6750 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),(R Z4239 u112 112),Z7679,(R u79 Z787 79)⟩,⟨Z1712,Z4965,Z1712,Z1712⟩,⟨Z2665,Z5915,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3644,(R (R Z6957 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1017 u88 88),Z4364,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1989,Z5125,Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6138,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3859,(R (R Z7205 u24 24) u88 88),(R u90 Z499 90)⟩,⟨(R u90 Z1316 90),Z4688,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2237,(R Z5309 u112 112),Z2237,Z2237⟩,⟨Z3108,(R (R Z6364 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4059,Z7456,(R u79 Z646 79)⟩,⟨(R u90 Z1436 90),(R (R Z4835 u72 72) u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2479 u40 40),(R (R Z5503 u112 112) u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3239 63),Z6583,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R (R Z6794 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z888 u26 26),Z4267,Z7760,(R Z888 u26 26)⟩,⟨(R u100 Z1848 100),Z5010,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2719 49),Z5999,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3710,Z7049,(R Z294 u72 72)⟩,⟨Z1065,(R Z4482 u103 103),Z1065,Z1065⟩,⟨Z2121,(R Z5188 u112 112),Z2121,Z2121⟩,⟨(R u42 Z2982 42),Z6172,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u79 Z551 79),Z3882,Z7251,(R u79 Z551 79)⟩,⟨(R u90 Z1334 90),(R Z4728 u120 120),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u100 Z2276 100),Z5350,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3125 63),(R (R Z6388 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z704,(R Z4109 u120 120),(R (R Z7523 u24 24) u88 88),Z704⟩,⟨(R u94 Z1482 94),(R (R Z4890 u72 72) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2535 113),(R Z5649 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z6619,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z147,Z3542,Z6847,Z147⟩,⟨Z941,(R Z4301 u120 120),Z7834,Z941⟩,⟨(R u100 Z1864 100),Z5056,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2779 u38 38),Z6040,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3760,(R (R Z7092 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1119 94),Z4532,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u42 Z2145 42),(R Z5214 u103 103),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3031 63),Z6220,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z587,(R Z3985 u72 72),Z7291,Z587⟩,⟨Z1390,(R Z4757 u72 72),Z1390,Z1390⟩,⟨Z2326,(R Z5392 u103 103),Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6455,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4144,(R (R Z7553 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R u94 Z1541 94),Z4916,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2551 49),(R Z5731 u103 103),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),Z6674,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,Z6721,(R u65 Z28 65)⟩,⟨Z758,Z4196,Z7646,Z758⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z4944 u103 103),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2624 113),(R (R Z5833 u103 103) u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3615,Z6905,(R u1 Z199 1)⟩,⟨Z984,(R Z4340 u103 103),Z984,Z984⟩,⟨(R u102 Z1957 102),Z5086,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2881 u24 24),Z6104,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z459,Z3817,Z7164,Z459⟩,⟨Z1248,(R (R Z4636 u103 103) u112 112),Z1248,Z1248⟩,⟨Z2198,Z5266,Z2198,Z2198⟩,⟨Z3091,Z6318,Z3091,Z3091⟩⟩,⟨⟨Z615,(R (R Z4036 u72 72) u112 112),(R (R Z7402 u24 24) u88 88),Z615⟩,⟨(R u90 Z1424 90),(R Z4797 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u102 Z2394 102),Z5452,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u94 Z3218 94),Z6554,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,Z6758,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4243 u120 120),Z7687,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z4987 u112 112),Z1765,Z1765⟩,⟨Z2682,Z5964,Z2682,Z2682⟩⟩,⟨⟨Z247,Z3651,Z6977,Z247⟩,⟨(R Z1021 u88 88),Z4426,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2001 u40 40),Z5142,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z6148,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3863,(R (R Z7210 u24 24) u88 88),(R u15 Z513 15)⟩,⟨(R u90 Z1322 90),(R Z4698 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2242,Z5315,Z2242,Z2242⟩,⟨Z3112,(R (R Z6370 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4072,(R (R Z7496 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1440,(R Z4848 u72 72),Z1440,Z1440⟩,⟨(R u49 Z2522 49),(R Z5507 u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3245 63),Z6588,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R (R Z6803 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u90 Z905 90),Z4271,Z7765,(R u90 Z905 90)⟩,⟨(R u100 Z1852 100),(R Z5034 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2733 113),Z6014,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3721,Z7058,(R u15 Z308 15)⟩,⟨Z1074,(R Z4498 u112 112),Z1074,Z1074⟩,⟨(R Z2131 u106 106),Z5195,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z2998 90),Z6194,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z562,Z3886,Z7255,Z562⟩,⟨Z1344,(R Z4735 u72 72),Z1344,Z1344⟩,⟨(R (R Z2291 u106 106) u112 112),Z5357,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3136 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4114,(R (R Z7528 u24 24) u88 88),(R u94 Z709 94)⟩,⟨(R u94 Z1529 94),(R Z4897 u72 72),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2539 113),(R Z5659 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3263 127),Z6628,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z155,Z3559,Z6876,Z155⟩,⟨Z951,Z4305,Z7841,Z951⟩,⟨Z1886,Z5062,Z1886,Z1886⟩,⟨(R u102 Z2798 102),Z6050,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3764,Z7101,(R u1 Z411 1)⟩,⟨(R Z1125 u88 88),(R Z4540 u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u42 Z2149 42),Z5236,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3049 127),Z6232,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z591,(R Z3990 u72 72),(R (R Z7310 u24 24) u88 88),Z591⟩,⟨Z1399,(R Z4769 u72 72),Z1399,Z1399⟩,⟨Z2345,(R Z5396 u103 103),Z2345,Z2345⟩,⟨Z3185,Z6478,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z735 15),(R Z4158 u103 103),(R (R Z7558 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4920,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2571 113),Z5741,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,Z6686,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36062 ok36062)
