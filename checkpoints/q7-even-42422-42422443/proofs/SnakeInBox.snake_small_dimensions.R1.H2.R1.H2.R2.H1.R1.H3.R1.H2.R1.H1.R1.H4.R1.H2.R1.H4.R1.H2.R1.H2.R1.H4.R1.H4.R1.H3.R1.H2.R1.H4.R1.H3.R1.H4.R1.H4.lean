import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s21216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963859940924637212) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1008905279020367912) (lf 22542605918217) (lf 22542605918217)) (node (lf 925775) (lf 7231790284410349322248) (lf 925775) (lf 925775)) (lf 16712130743)) (node (node (lf 900803497552822404) (lf 1080973869248479299) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416622771) (lf 8043681235024925491252) (lf 12416622771) (lf 12416622771)) (node (lf 2039961) (lf 1098959680723648524) (lf 2039961) (lf 2039961)) (lf 2023663)) (node (node (lf 6641530511650192507012) (lf 8855301925681393827856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9150449853405433594008) (lf 8855446074954330406990) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1990891) (lf 8560090972305744085012) (lf 1990891) (lf 1990891)) (lf 3244331)) (node (node (lf 221199) (lf 7600923333064909127704) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 12818137124) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 882796793678037030) (lf 7584211047) (lf 7584211047)) (lf 3375473))) (node (node (node (lf 1089541) (lf 131952334995496) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1008911876090232872) (lf 1433647) (lf 1433647)) (node (lf 7583899665) (lf 74774038741000) (lf 7583899665) (lf 7583899665)) (lf 16712130745)) (node (node (lf 3154239495) (lf 5756068777307456864272) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 9150449851752004452406) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1044926379994693644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050849)) (node (node (lf 1253401) (lf 9298140877041540218896) (lf 1253401) (lf 1253401)) (node (lf 12953493661) (lf 134153237332063) (lf 12953493661) (lf 12953493661)) (node (lf 15638241477) (lf 1098959680724369428) (lf 15638241477) (lf 15638241477)) (lf 3277113)) (node (node (lf 6509830173) (lf 9298140881439586730008) (lf 6509830173) (lf 6509830173)) (node (lf 7047028745) (lf 108864469516330) (lf 7047028745) (lf 7047028745)) (node (lf 1974385) (lf 9002839868166017318962) (lf 1974385) (lf 1974385)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 819754092724666420) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 1080981565829988392) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832787653) (lf 7231952413996934955016) (lf 14832787653) (lf 14832787653)) (lf 16980599027)) (node (node (lf 10805715081) (lf 783705503087001616) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813337) (lf 9150485886046581620800) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218715) (lf 1044942872669356044) (lf 139103322218715) (lf 139103322218715)) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 819738698689347608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564847) (lf 990896930509520904) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 97863783039012) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 8265006124671490523280) (lf 7379508363183486566428) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314768011) (lf 1098986074036666436) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 9003002001051137835064) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184))) (node (node (node (lf 1122313) (lf 963872585778118714) (lf 1122313) (lf 1122313)) (node (lf 8929061901273753084066) (lf 9150485876150976970798) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 8117513223126915891208) (lf 118211661586583) (lf 118211661586583)) (lf 16980599005)) (node (node (lf 7748434236364146507923) (lf 9150368766067990708240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 8855365006862502707272) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 882786895388770324) (lf 1827023) (lf 1827023)) (lf 3440927)) (node (node (lf 15944730714125) (lf 6715425574329711493144) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 115461539381260) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 120953527566372) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375457)) (node (node (lf 25841275035655) (lf 8265123215508996046876) (lf 25841275035655) (lf 25841275035655)) (node (lf 893021) (lf 666607512983797768) (lf 893021) (lf 893021)) (node (lf 16712114405) (lf 8560280157574954451026) (lf 16712114405) (lf 16712114405)) (lf 810737553325326360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134996726765027356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 900819985864507432) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198289) (lf 8559955857719852957704) (lf 5302198289) (lf 5302198289)) (lf 9150697582724241866934)) (node (node (lf 5033271307) (lf 1080977171206242382) (lf 5033271307) (lf 5033271307)) (node (lf 16443154611) (lf 9298059832039456702516) (lf 16443154611) (lf 16443154611)) (node (lf 16711753881) (lf 101158828146700) (lf 16711753881) (lf 16711753881)) (lf 2105473)) (node (node (lf 3691192343) (lf 8043681215233716191248) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 9298239990318203011150) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 828743702544842772) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 1319063) (lf 9150449835259330035736) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 108864469516324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 8560280133385698639910) (lf 7449927727) (lf 7449927727)) (lf 3277173))) (node (node (node (lf 4630585349) (lf 810743601377476654) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 927851479636181032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 7231871349203642138632) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16712114361)) (node (node (lf 11745239183) (lf 7600743184681767469072) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669479) (lf 8265105215404137693238) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 882803388063301644) (lf 1810525) (lf 1810525)) (lf 17248952513)) (node (node (lf 10330428900450345598996) (lf 9150666003643397701648) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2072757) (lf 860268901815189512) (lf 2072757) (lf 2072757)) (node (lf 7047274535) (lf 882796790993436708) (lf 7047274535) (lf 7047274535)) (lf 3473723)) (node (node (lf 4362346513) (lf 9150666008041444212760) (lf 4362346513) (lf 4362346513)) (node (lf 15638012103) (lf 882810542673657912) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 9003056040948131495986) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539325))) (node (node (node (lf 4765048839) (lf 837769597188259894) (lf 4765048839) (lf 4765048839)) (node (lf 63225878454323) (lf 1135026961187029032) (lf 63225878454323) (lf 63225878454323)) (node (lf 1810581) (lf 9002839845076273135624) (lf 1810581) (lf 1810581)) (lf 16846315707)) (node (node (lf 5570207763) (lf 900799095143464976) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 9150512907644345892928) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 111057922768908) (lf 139103053766813) (lf 139103053766813)) (lf 3490065)) (node (node (lf 6107144219) (lf 927825091356852248) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1098983321566609416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129453998121) (lf 1044936275599491108) (lf 62129453998121) (lf 62129453998121)) (lf 3293511)) (node (node (lf 352291) (lf 8855274910680699322396) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 1098987173548294214) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 8560181070686570725444) (lf 16309182643) (lf 16309182643)) (lf 819744752043212816))) (node (node (node (lf 40134926016521) (lf 900825489529700416) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 9298122879135705120814) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 9003001974662858768392) (lf 2040023) (lf 2040023)) (lf 1056887)) (node (node (lf 29139004497941) (lf 7600869285471334072336) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 8855401035659521736776) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304993) (lf 81371108507668) (lf 15101304993) (lf 15101304993)) (lf 3227941)) (node (node (lf 10477894764999764770828) (lf 8855247886883911794712) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13490495621) (lf 122610311200780) (lf 13490495621) (lf 13490495621)) (node (lf 7315742763) (lf 1044926379994726438) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 30239724199943) (lf 9150593952646429409308) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241689613) (lf 828737101985054728) (lf 6241689613) (lf 6241689613)) (node (lf 16980549813) (lf 1098999263142969436) (lf 16980549813) (lf 16980549813)) (lf 963859940656201752)))) (node (node (node (node (lf 1335429) (lf 100066497314856) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 864793387331960872) (lf 57728185999369) (lf 57728185999369)) (node (lf 794697) (lf 74769609555976) (lf 794697) (lf 794697)) (lf 113643749955258445950943288)) (node (node (lf 13624369291) (lf 1135024764781297750) (lf 13624369291) (lf 13624369291)) (node (lf 16443154581) (lf 8265123228703135580212) (lf 16443154581) (lf 16443154581)) (node (lf 67626206978131) (lf 127550328438796) (lf 67626206978131) (lf 67626206978131)) (lf 8658067521)) (node (node (lf 84023517546404981246148614) (lf 9298059812248247402512) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824091) (lf 9298167939321234718810) (lf 12550824091) (lf 12550824091)) (node (lf 7047258149) (lf 8560172037099036901396) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 1269903) (lf 8855337958876459368472) (lf 1269903) (lf 1269903)) (node (lf 4899528773) (lf 120952655151140) (lf 4899528773) (lf 4899528773)) (node (lf 16175194319) (lf 9003056034351061729318) (lf 16175194319) (lf 16175194319)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 900815593925050414) (lf 2483200005) (lf 2483200005)) (node (lf 1581231) (lf 1080973869248479272) (lf 1581231) (lf 1581231)) (node (lf 14698602707) (lf 9002758780282980319240) (lf 14698602707) (lf 14698602707)) (lf 16712016057)) (node (node (lf 11745222791) (lf 702640709391581200) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 9150449853951027707962) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 909828284765110284) (lf 8389369947) (lf 8389369947)) (lf 3187075)) (node (node (lf 10268893321) (lf 7379400274593406222360) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 105012487602184) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 91266713174052) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 10805813393) (lf 864776894657396764) (lf 10805813393) (lf 10805813393)) (node (lf 13490495625) (lf 891820491177246788) (lf 13490495625) (lf 13490495625)) (node (lf 1990771) (lf 8560172056890246201400) (lf 1990771) (lf 1990771)) (lf 3473791))) (node (node (node (lf 11208302727) (lf 963870386754863158) (lf 11208302727) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 1117024657037197352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832672917) (lf 882780301003620360) (lf 14832672917) (lf 14832672917)) (lf 9298289549712696230074)) (node (node (lf 10134659219) (lf 1008885487810969616) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 8855446067257749012544) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 1044956066809085964) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3277079)) (node (node (lf 14698127515) (lf 1080947480969150488) (lf 14698127515) (lf 14698127515)) (node (lf 2105537) (lf 12818087948) (lf 2105537) (lf 2105537)) (node (lf 108807751456828358694338600) (lf 945863679390810148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277139)) (node (node (lf 29139809902597) (lf 8855301932278463594524) (lf 29139809902597) (lf 29139809902597)) (node (lf 893003) (lf 115455969452114) (lf 893003) (lf 893003)) (node (lf 68727597867109) (lf 990899677409542212) (lf 68727597867109) (lf 68727597867109)) (lf 963859940119330832))) (node (node (node (lf 79791760605869319544422404) (lf 1008911880586788928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 29140480991253) (lf 9298239972726016966702) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711868617) (lf 81366276538380) (lf 16711868617) (lf 16711868617)) (lf 115457138689183988937637950)) (node (node (lf 10182836931262867980292) (lf 9150395787665754980368) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 8855419050058031251528) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 7748380189865518874644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 10478164982626875768844) (lf 8264961083723387158552) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 7248535564) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 9002812839971183280166) (lf 16846250187) (lf 16846250187)) (lf 3309923)) (node (node (lf 100617059360903) (lf 864786790262095912) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 1044909887320064008) (lf 131405532717255) (lf 131405532717255)) (lf 8121147495) (lf 1116982327987077144)))) (node (node (node (node (lf 1204363) (lf 109962102112296) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 900825483422728232) (lf 32438747488267) (lf 32438747488267)) (node (lf 794641) (lf 891787497707962376) (lf 794641) (lf 794641)) (lf 13872528070710125199416)) (node (node (lf 1946263557) (lf 1135030262339436640) (lf 1946263557) (lf 1946263557)) (node (lf 65424633258023) (lf 9298167918430513791028) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 828753594659684364) (lf 138003542139083) (lf 138003542139083)) (lf 8657969217)) (node (node (lf 12282159251) (lf 9150512881256066826256) (lf 12282159251) (lf 12282159251)) (node (lf 1532085) (lf 9298276029010826690656) (lf 1532085) (lf 1532085)) (node (lf 7852564549) (lf 891794097328144404) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 8191210140627507527822) (lf 8855364980474223640600) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 134153237332004) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 120953527566378) (lf 16040911055) (lf 16040911055)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 1080959579020197934) (lf 13221568645) (lf 13221568645)) (node (lf 1581201) (lf 1080977167783411752) (lf 1581201) (lf 1581201)) (node (lf 1810643) (lf 74774038790152) (lf 1810643) (lf 1810643)) (lf 8389615723)) (node (node (lf 1187857) (lf 8043483056850111528976) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9150666026733141884986) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 101162317971468) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 12416393365) (lf 9150287705672744402968) (lf 12416393365) (lf 12416393365)) (node (lf 516143) (lf 909832137216704520) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 7248101412) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 15100813465) (lf 1008892084880736284) (lf 15100813465) (lf 15100813465)) (node (lf 6107553867) (lf 1044942878508122180) (lf 6107553867) (lf 6107553867)) (node (lf 8255332435) (lf 909828287046959160) (lf 8255332435) (lf 8255332435)) (lf 95668450910254))) (node (node (node (lf 11208417415) (lf 1116992774085738550) (lf 11208417415) (lf 11208417415)) (node (lf 133602945179827) (lf 9150449847353957941294) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248672278) (lf 8560181037701221892104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14020102025499227619436)) (node (node (lf 14161207443) (lf 7379481334988652527632) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 9298276011418640646208) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 134148204101644) (lf 778319) (lf 778319)) (lf 3440925)) (node (node (lf 14698111115) (lf 8264925054926368129048) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 105015708942348) (lf 680003) (lf 680003)) (node (lf 132506789388489) (lf 1098986069003108388) (lf 132506789388489) (lf 132506789388489)) (lf 3424599)) (node (node (lf 88255274414891845003001860) (lf 8855337961075482624028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315480589) (lf 122610311331932) (lf 7315480589) (lf 7315480589)) (node (lf 16712114419) (lf 9003056051943247773766) (lf 16712114419) (lf 16712114419)) (lf 1134996725959720976))) (node (node (node (lf 110510650499205) (lf 927851485340483656) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864357) (lf 8265006135112823734324) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040033) (lf 882786895388639244) (lf 2040033) (lf 2040033)) (lf 2105535)) (node (node (lf 12147957909) (lf 9150404794865009737744) (lf 12147957909) (lf 12147957909)) (node (lf 136901614280857) (lf 9150666034429723279432) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876131) (lf 9002758786880050085908) (lf 1876131) (lf 1876131)) (lf 3424553)) (node (node (lf 990879889489084564) (lf 7379535382582227583000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821732469624815622) (lf 105013292859412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930661) (lf 828753598149492774) (lf 68727060930661) (lf 68727060930661)) (lf 3309929)) (node (node (lf 1035923583015338118) (lf 819754091852234792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 6124985639985762959368) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7986798679) (lf 783715955829489692))))) (node (node (node (node (node (lf 155653) (lf 1008895937198424092) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 1080962874132037672) (lf 57727112241189) (lf 57727112241189)) (node (lf 647185) (lf 7305577260705321746440) (lf 647185) (lf 647185)) (lf 16577880247)) (node (node (lf 900803498022609030) (lf 1135017068199903304) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 101716973740181) (lf 8265042163909842763828) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950537) (lf 91262015537164) (lf 16711950537) (lf 16711950537)) (lf 2023615)) (node (node (lf 1237015) (lf 9150449830861283524624) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 9150593980134220103758) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925283) (lf 801722104780570644) (lf 1925283) (lf 1925283)) (lf 3260715)) (node (node (lf 778263) (lf 7896071238244798824472) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 105015306240036) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 9002893904764476096550) (lf 7584211023) (lf 7584211023)) (lf 3457393))) (node (node (node (lf 872488965) (lf 136350381572136) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 1080969471201902632) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096273) (lf 1098953083654012936) (lf 7584096273) (lf 7584096273)) (lf 17249018101)) (node (node (lf 5301985295) (lf 684626310882066448) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 9298023804341949300790) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 91266713174028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018097)) (node (node (lf 31338296188949) (lf 8855446040869469945872) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581213) (lf 105012487356424) (lf 1581213) (lf 1581213)) (node (lf 134155989721284) (lf 91262283989028) (lf 134155989721284) (lf 134155989721284)) (lf 3359035)) (node (node (lf 2214797329) (lf 8855446045267516456984) (lf 2214797329) (lf 2214797329)) (node (lf 13490512069) (lf 134153237332010) (lf 13490512069) (lf 13490512069)) (node (lf 7584211049) (lf 7748515314347014651954) (lf 7584211049) (lf 7584211049)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 864790095440904244) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1117010363385823272) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 8117396129536604045320) (lf 16443482323) (lf 16443482323)) (lf 16980599019)) (node (node (lf 87970662170760) (lf 810727101253877776) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136309) (lf 9298059838636526469184) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977949) (lf 107759387836428) (lf 123709890977949) (lf 123709890977949)) (lf 3293449)) (node (node (lf 1269787) (lf 837753097467265048) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1044940126038065160) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 882806686598234148) (lf 66527500754985) (lf 66527500754985)) (lf 3162439)) (node (node (lf 1335331) (lf 8264952078723155656732) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 1098986069003329604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 1044936275868319800) (lf 16577880243) (lf 16577880243)) (lf 89619861667856))) (node (node (node (lf 13745036271623) (lf 1008908582051905594) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929043885775664726162) (lf 9298059828740921819182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 945830695786921992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050845)) (node (node (lf 1220629) (lf 9297942718657935556624) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 9150512912042392404040) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 945837291111481364) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 51129237069845) (lf 7084360455804573614104) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 115455096930316) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465800) (lf 127550597431332) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408225)) (node (node (lf 56628003282983) (lf 9150566931048665137180) (lf 56628003282983) (lf 56628003282983)) (node (lf 761869) (lf 74769206706184) (lf 761869) (lf 761869)) (node (lf 136905641205941) (lf 990907373990936658) (lf 136905641205941) (lf 136905641205941)) (lf 819744752580083736)))) (node (node (node (node (lf 1106053) (lf 95668450738216) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 1008906378532012072) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096335) (lf 666607518889443336) (lf 7584096335) (lf 7584096335)) (lf 2039929)) (node (node (lf 5033287691) (lf 1008923975214694486) (lf 5033287691) (lf 5033287691)) (node (lf 12416622741) (lf 8265069185507607035956) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867253129368) (lf 107756703219724) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8658067577)) (node (node (lf 5838675991) (lf 8265042144118633463824) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 9150666042126304673878) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 9002839851673342902292) (lf 7315726437) (lf 7315726437)) (lf 3440943)) (node (node (lf 1319055) (lf 9298023787849274884120) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 111063492804644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 990883184735125542) (lf 7449731119) (lf 7449731119)) (lf 3309941))) (node (node (node (lf 1409392645) (lf 819750800632234030) (lf 1409392645) (lf 1409392645)) (node (lf 11745419407) (lf 963880277192015912) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 8117315064743311228936) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 17249018089)) (node (node (lf 13892722831) (lf 8264825971336519286800) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669463) (lf 9298122883533751631926) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 97863783038988) (lf 6510321755) (lf 6510321755)) (lf 17248821441)) (node (node (lf 10330428896601853558792) (lf 9298239956233342550032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980025501) (lf 666607518017028104) (lf 16980025501) (lf 16980025501)) (node (lf 7986798631) (lf 945847186716147748) (lf 7986798631) (lf 7986798631)) (lf 3506491)) (node (node (lf 6509830161) (lf 9298239960631389061144) (lf 6509830161) (lf 6509830161)) (node (lf 13490512009) (lf 909832140437930040) (lf 13490512009) (lf 13490512009)) (node (lf 16175194345) (lf 1098976173398786098) (lf 16175194345) (lf 16175194345)) (lf 3359103))) (node (node (node (lf 79187223900077411688054791) (lf 864791194952532022) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32439284424723) (lf 1080987063388209192) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007237) (lf 7305793433487435923464) (lf 2007237) (lf 2007237)) (lf 16846250203)) (node (node (lf 3422740499) (lf 927820693310341136) (lf 3422740499) (lf 3422740499)) (node (lf 31339772715033) (lf 8265105220901695832128) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980386013) (lf 990907372917112844) (lf 16980386013) (lf 16980386013)) (lf 3178773)) (node (node (lf 6107389979) (lf 963853888912687128) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320480) (lf 1099000913752653832) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66527500509225) (lf 101162317971492) (lf 66527500509225) (lf 66527500509225)) (lf 3342663)) (node (node (lf 417827) (lf 9150422815860589019164) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 990902981514461258) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 9002902928456405270596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864780748316999696))) (node (node (node (lf 40134926082057) (lf 927847087293972544) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638579237) (lf 8855446057362144362542) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761433) (lf 1044909887589253128) (lf 1761433) (lf 1761433)) (lf 1007735)) (node (node (lf 83417800140907063963435012) (lf 8043591143241168617488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107974297) (lf 9150548940839411433544) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564941984) (lf 747678904822841364) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260709)) (node (node (lf 10478164982626875818004) (lf 9150395792063801491480) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125907571875973) (lf 127556167467020) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960491) (lf 6789203551122010554406) (lf 7449960491) (lf 7449960491)) (lf 3162467)) (node (node (lf 56628003266567) (lf 9298167905236374257692) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315431437) (lf 882780298318807048) (lf 7315431437) (lf 7315431437)) (node (lf 16443547829) (lf 1099005860212736104) (lf 16443547829) (lf 16443547829)) (lf 963877532842246168)))) (node (node (node (node (lf 1138823) (lf 102265520603176) (lf 1138823) (lf 1138823)) (node (lf 10920724715757726105608) (lf 900822184887795752) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 925769) (lf 801715503818375176) (lf 925769) (lf 925769)) (lf 13872528070710259515448)) (node (node (lf 111061010333835) (lf 1008926174237950042) (lf 111061010333835) (lf 111061010333835)) (node (lf 1098979476296319124) (lf 9298140896832749518900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626072694811) (lf 7248052236) (lf 67626072694811) (lf 67626072694811)) (lf 8658034801)) (node (node (lf 10268893331) (lf 7896134284241535614992) (lf 10268893331) (lf 10268893331)) (node (lf 16845856947) (lf 9298276025712291807322) (lf 16845856947) (lf 16845856947)) (node (lf 7852630117) (lf 882786898073387028) (lf 7852630117) (lf 7852630117)) (lf 3227955)) (node (node (lf 1564827) (lf 9150485864056349065240) (lf 1564827) (lf 1564827)) (node (lf 57729259987013) (lf 127556167467044) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 1098969576329019430) (lf 16175194287) (lf 16175194287)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 963865988708352046) (lf 4630683653) (lf 4630683653)) (node (lf 1433745) (lf 1117002666804314152) (lf 1433745) (lf 1433745)) (node (lf 16309248211) (lf 882780298319052808) (lf 16309248211) (lf 16309248211)) (lf 9445854497302812360888)) (node (node (lf 13892706439) (lf 6641530507245635469328) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 8265042167208377647162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 945857082320945164) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 12416393367) (lf 8043483061248158040088) (lf 12416393367) (lf 12416393367)) (node (lf 532543) (lf 860288693024784392) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1098969576328445988) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 15100813469) (lf 900805692213231644) (lf 15100813469) (lf 15100813469)) (node (lf 128106595131529) (lf 945863686705791044) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679251) (lf 882806689282687032) (lf 7852679251) (lf 7852679251)) (lf 3506559))) (node (node (node (lf 13355786375) (lf 981884785264377910) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 1135039055815114792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443285653) (lf 9002893888271801679880) (lf 16443285653) (lf 16443285653)) (lf 2072701)) (node (node (lf 10403094675) (lf 1080943082922639376) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 9150593972437638709312) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 120953527566348) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 12550627475) (lf 1116976278524985368) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 6375637004) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803303) (lf 990899676335603748) (lf 136905372803303) (lf 136905372803303)) (lf 3293523)) (node (node (lf 55528894308389) (lf 9150449837458353291292) (lf 55528894308389) (lf 55528894308389)) (node (lf 614413) (lf 1044956066809110620) (lf 614413) (lf 614413)) (node (lf 68727597867061) (lf 1044942872938086468) (lf 68727597867061) (lf 68727597867061)) (lf 1008895936393117712))) (node (node (node (lf 84122371432583) (lf 1080969474624847936) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987412517) (lf 7084369478396991160372) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430052505) (lf 747678904554258444) (lf 14430052505) (lf 14430052505)) (lf 2105595)) (node (node (lf 10182836931263069331460) (lf 7084369458605781860368) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136901614297241) (lf 8855446071655795523656) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 8117315071340380995604) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 10537361557) (lf 9150404799263056248856) (lf 10537361557) (lf 10537361557)) (node (lf 56630687883271) (lf 14966161420) (lf 56630687883271) (lf 56630687883271)) (node (lf 137454927306954) (lf 7231952430489609371686) (lf 137454927306954) (lf 137454927306954)) (lf 3342691)) (node (node (lf 127005875364007) (lf 900815587817930792) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 74774038544392) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147479) (lf 1134996726496591896)))) (node (node (node (node (lf 1335435) (lf 117658683621416) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 927847081589604392) (lf 58827831894059) (lf 58827831894059)) (node (lf 925713) (lf 909801896485879816) (lf 925713) (lf 925713)) (lf 16712130805)) (node (node (lf 9887580933094851559428) (lf 1117024659922944112) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633159703) (lf 9150666023434607001652) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 882796790993436684) (lf 121510733373595) (lf 121510733373595)) (lf 8657838145)) (node (node (lf 12282159239) (lf 8855401004873196158992) (lf 12282159239) (lf 12282159239)) (node (lf 1532061) (lf 9298276037806919712880) (lf 1532061) (lf 1532061)) (node (lf 7852564517) (lf 945837292856688660) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 2214830105) (lf 9150512885654113337368) (lf 2214830105) (lf 2214830105)) (node (lf 7047028805) (lf 1044926379995160614) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 134148204101674) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1116988376039227438) (lf 13221666949) (lf 13221666949)) (node (lf 1974465) (lf 1117005965339246632) (lf 1974465) (lf 1974465)) (node (lf 1728709) (lf 1098953083654062088) (lf 1728709) (lf 1728709)) (lf 8389615707)) (node (node (lf 1140957193) (lf 8264843985735028801552) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 7600959383852160712768) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1098979471933243404) (lf 68725987057693) (lf 68725987057693)) (lf 3350935)) (node (node (lf 10805780617) (lf 9297861658262689251352) (lf 10805780617) (lf 10805780617)) (node (lf 1581247) (lf 945860934235734024) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 828760191729549348) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 12953329809) (lf 1080949679992406044) (lf 12953329809) (lf 12953329809)) (node (lf 7181393995) (lf 107764958199876) (lf 7181393995) (lf 7181393995)) (node (lf 8255332403) (lf 945857084065988664) (lf 8255332403) (lf 8255332403)) (lf 100066497421366))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 133603213615283) (lf 7600959373956556062766) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248573974) (lf 891787500258377736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 14020102025499227619420)) (node (node (lf 12013756563) (lf 7600842263873569800208) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 7896134315027861192776) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 747678904554389524) (lf 1843423) (lf 1843423)) (lf 3490077)) (node (node (lf 14698373275) (lf 8855220865286147522584) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 107764957872140) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 1044943972181000228) (lf 136905372803273) (lf 136905372803273)) (lf 3490135)) (node (node (lf 10773348927598900822020) (lf 9298059818845317169180) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 761925) (lf 1098999263142862940) (lf 761925) (lf 761925)) (node (lf 136905641320629) (lf 1098987168515063878) (lf 136905641320629) (lf 136905641320629)) (lf 734172511369134104))) (node (node (node (lf 110511187435657) (lf 1008916278633300040) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325255864341) (lf 8855301945472603127860) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843353) (lf 945837291111350284) (lf 1843353) (lf 1843353)) (lf 2056439)) (node (node (lf 10537312389) (lf 7379562399781945344016) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184537) (lf 9298239987019668127816) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925351) (lf 81371108556820) (lf 1925351) (lf 1925351)) (lf 3522857)) (node (node (lf 270363) (lf 8264979098121896673304) (lf 270363) (lf 270363)) (node (lf 118211393167559) (lf 882810540257738772) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389533805) (lf 9002839861568947552294) (lf 8389533805) (lf 8389533805)) (lf 3342697)) (node (node (lf 1035927981061849222) (lf 864790088797028392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 666607514460258312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986798647) (lf 819744752848519196))))) (node (node (node (node (node (lf 155655) (lf 1080953531236483100) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 1135006070465789992) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510207049) (lf 7453151213295266594824) (lf 6510207049) (lf 6510207049)) (lf 16577781943)) (node (node (lf 900803498022609028) (lf 963883580894396494) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134702591025331) (lf 8855337974269622157364) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101141145) (lf 2818867212) (lf 15101141145) (lf 15101141145)) (lf 1958079)) (node (node (lf 1677910035) (lf 7600959357463881646096) (lf 1677910035) (lf 1677910035)) (node (lf 1116998273120764056) (lf 9298167932724164952142) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990819) (lf 7231952420594004721684) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 86441664369572614215221262) (lf 8265006119719660945432) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 105015708942372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 8117459196424061763622) (lf 7584210991) (lf 7584210991)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 138549404860456) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 1116998268757737512) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 747672307753074696) (lf 1728595) (lf 1728595)) (lf 16712114409)) (node (node (lf 9731956875) (lf 7084234350616960499728) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669491) (lf 8265042165009354391606) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1098969576328445964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018081)) (node (node (lf 31337759285257) (lf 9150593946049359642640) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072769) (lf 74773166129160) (lf 2072769) (lf 2072769)) (node (lf 1892455) (lf 801731996492808228) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147973) (lf 882810542271004722) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194665) (lf 882803390747803698) (lf 7584194665) (lf 7584194665)) (lf 3441021))) (node (node (node (lf 4764852231) (lf 1008905283517022260) (lf 4764852231) (lf 4764852231)) (node (lf 32439284441139) (lf 1135024762163740712) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810629) (lf 8560117987306438590472) (lf 1810629) (lf 1810629)) (lf 16980599003)) (node (node (lf 1204243) (lf 819734300642836496) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 8265069192104676802624) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 1098986069003108364) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 1946378259) (lf 864774695634141208) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669792) (lf 105012488142856) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642313) (lf 891813885987192868) (lf 66528037642313) (lf 66528037642313)) (lf 3211591)) (node (node (lf 303139) (lf 9297969746852769595420) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 108864469827654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 9003056044246666379320) (lf 16846315731) (lf 16846315731)) (lf 783715955024183312))) (node (node (node (lf 22541666230281) (lf 1116994973108994106) (lf 22541666230281) (lf 22541666230281)) (node (lf 8929061900174174208146) (lf 8265069182209072152622) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843415) (lf 8560280116893024223240) (lf 1843415) (lf 1843415)) (lf 16980549853)) (node (node (lf 29139004465171) (lf 7084360451406527102992) (lf 29139004465171) (lf 29139004465171)) (node (lf 94298575369917379513745432) (lf 9298086864632337252424) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12987084341976450695200) (lf 990873288056274964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178789)) (node (node (lf 18143888187405) (lf 7379508360984463310872) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 120959097602060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621449416) (lf 1099005860212703268) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440993)) (node (node (lf 56628540153895) (lf 9298140883638609985564) (lf 56628540153895) (lf 56628540153895)) (node (lf 892941) (lf 747672307484426248) (lf 892941) (lf 892941)) (node (lf 16712114357) (lf 1098993765584830546) (lf 16712114357) (lf 16712114357)) (lf 837759151089598488)))) (node (node (node (node (lf 1138821) (lf 98966985670696) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 1116992771199516712) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510206993) (lf 9002677715489687502856) (lf 6510206993) (lf 6510206993)) (lf 66528306077753)) (node (node (lf 5033517067) (lf 1080981569252753494) (lf 5033517067) (lf 5033517067)) (node (lf 16443187381) (lf 8855364995867386429492) (lf 16443187381) (lf 16443187381)) (node (lf 1794139) (lf 115454224138252) (lf 1794139) (lf 1794139)) (lf 8658067569)) (node (node (lf 5838659591) (lf 8855337954478412857360) (lf 5838659591) (lf 5838659591)) (node (lf 11585104751532957909018) (lf 8855446081551400173658) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 7305793440084505690132) (lf 7852597349) (lf 7852597349)) (lf 3457327)) (node (node (lf 1564833) (lf 7600959361861928157208) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 115461539381284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 9003001991155533185062) (lf 16175194347) (lf 16175194347)) (lf 3342709))) (node (node (node (lf 2483134469) (lf 837765199141748782) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 981894675969933352) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 8560036922513145774088) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 141303956185273)) (node (node (lf 11745222795) (lf 8855121781696298680336) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1098976173398310924) (lf 68725987057755) (lf 68725987057755)) (lf 9482761497348356702400)) (node (node (lf 10330428900450345598984) (lf 702645107438092312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2072733) (lf 1004384089891045384) (lf 2072733) (lf 2072733)) (node (lf 6912794663) (lf 990883183660941348) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 6510092321) (lf 9298275989428408090648) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 1044940129259290680) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952553) (lf 7305793459875714990136) (lf 17248952553) (lf 17248952553)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 900819991971561526) (lf 9597689991) (lf 9597689991)) (node (lf 63225878470707) (lf 1117015860944044072) (lf 63225878470707) (lf 63225878470707)) (node (lf 1613973) (lf 8117450172732132589576) (lf 1613973) (lf 1613973)) (lf 16846250171)) (node (node (lf 5570256915) (lf 963849490866176016) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136297) (lf 8855401031261475225664) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304989) (lf 115455969345548) (lf 15101304989) (lf 15101304989)) (lf 3277077)) (node (node (lf 10537361555) (lf 981868287690604568) (lf 10537361555) (lf 10537361555)) (node (lf 1581241) (lf 105013292728332) (lf 1581241) (lf 1581241)) (node (lf 108807751488355205487820840) (lf 1098979471933243428) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162451)) (node (node (lf 1368227) (lf 7379562406379015110684) (lf 1368227) (lf 1368227)) (node (lf 614469) (lf 990907373118521426) (lf 614469) (lf 614469)) (node (lf 2007157) (lf 909834884116725828) (lf 2007157) (lf 2007157)) (lf 900809545336029200))) (node (node (node (lf 79790579942186610048679940) (lf 963875884313002048) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339638579221) (lf 9150593962542034059310) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101255881) (lf 9003056017858387312648) (lf 15101255881) (lf 15101255881)) (lf 974959)) (node (node (lf 10182836931263069331474) (lf 8264952072126085890064) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136901614297269) (lf 9298122893429356281928) (lf 136901614297269) (lf 136901614297269)) (node (lf 942187) (lf 6567788569145960087572) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 10478164982626875817996) (lf 7084369463003828371480) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369543813) (lf 127550328922124) (lf 15369543813) (lf 15369543813)) (node (lf 7181262891) (lf 8560090982201348735014) (lf 7181262891) (lf 7181262891)) (lf 3195235)) (node (node (lf 56628540137479) (lf 9150666010240467468316) (lf 56628540137479) (lf 56628540137479)) (node (lf 7315628045) (lf 945830694041518088) (lf 7315628045) (lf 7315628045)) (lf 9298276040563618513076) (lf 1008895936929988632)))) (node (node (node (node (lf 1204359) (lf 105564055535656) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440740) (lf 1008908577555300392) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 598033) (lf 828737101985251336) (lf 598033) (lf 598033)) (lf 13872496543863466164280)) (node (node (lf 1946263563) (lf 1080987066810892384) (lf 1946263563) (lf 1946263563)) (node (lf 1499191) (lf 8855446060660679245876) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 134148203511820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034785)) (node (node (lf 10268893319) (lf 8265069165716397735952) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 9150666047623862812768) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 9002893894868871446548) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 1237135) (lf 9298059816646293913624) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 12818677796) (lf 7047028807) (lf 7047028807)) (node (lf 16040943823) (lf 1044936275599491114) (lf 16040943823) (lf 16040943823)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 981880387217866798) (lf 4630814725) (lf 4630814725)) (node (lf 1974447) (lf 1135017065582231592) (lf 1974447) (lf 1974447)) (node (lf 14698569875) (lf 990866690986557448) (lf 14698569875) (lf 14698569875)) (lf 2056315)) (node (node (lf 13892968591) (lf 7084252365015470014480) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 8855337977568157040698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 990893079265738764) (lf 68725718605853) (lf 68725718605853)) (lf 3260675)) (node (node (lf 101715094446217) (lf 8264843990133075312664) (lf 101715094446217) (lf 101715094446217)) (node (lf 516155) (lf 882810539452432392) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 101158828195876) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 10805780625) (lf 963856087935942684) (lf 10805780625) (lf 10805780625)) (node (lf 15638012041) (lf 990899682979577924) (lf 15638012041) (lf 15638012041)) (node (lf 7852679219) (lf 9002893914660080746552) (lf 7852679219) (lf 7852679219)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 1008906383028650038) (lf 11208351879) (lf 11208351879)) (node (lf 102816619602099) (lf 1135043453861691432) (lf 102816619602099) (lf 102816619602099)) (node (lf 1098999269451923604) (lf 7453376393276635529224) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 70926889558125)) (node (node (lf 12013707411) (lf 1116971880478474256) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 9150666030031676768320) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 1098999263142838284) (lf 778331) (lf 778331)) (lf 3490073)) (node (node (lf 14698111123) (lf 1134990677302902808) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 105014500835340) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 1044942872669356068) (lf 132506789404873) (lf 132506789404873)) (lf 3342675)) (node (node (lf 10773132748219717271556) (lf 7600959364060951412764) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7315480645) (lf 120959097733212) (lf 7315480645) (lf 7315480645)) (node (lf 13724918087124272316468) (lf 9003056050843736145988) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1080953530431176720))) (node (node (node (lf 110510650499207) (lf 1116998271643877440) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412501) (lf 9150404814656219037748) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711868569) (lf 801722100888010764) (lf 16711868569) (lf 16711868569)) (lf 2105591)) (node (node (lf 10537312403) (lf 7379517363785671557136) (lf 10537312403) (lf 10537312403)) (node (lf 106115288703129) (lf 9150593976835685220424) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925349) (lf 8560036929110215540756) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 14832345243) (lf 9297978751853001097240) (lf 14832345243) (lf 14832345243)) (node (lf 98531217821735768226848834) (lf 134153237331980) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930667) (lf 8117396146029278461990) (lf 68727060930667) (lf 68727060930667)) (lf 3178857)) (node (node (lf 819750800901554310) (lf 1008901980485435432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 1098953083653816328) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147447) (lf 89620666974236)))) (node (node (node (node (lf 1335443) (lf 119857706909736) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 963875879145439272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7584096329) (lf 990866690986508296) (lf 7584096329) (lf 7584096329)) (lf 16712130793)) (node (node (lf 3154255887) (lf 1135039058432458864) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 7379562420672666271798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 945847186716147724) (lf 138003542139035) (lf 138003542139035)) (lf 17249050873)) (node (node (lf 14429905047) (lf 9150548910053085855760) (lf 14429905047) (lf 14429905047)) (node (lf 2072763) (lf 12818571276) (lf 2072763) (lf 2072763)) (node (lf 6778560549) (lf 990873289130475540) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 2214830097) (lf 9150548914451132366872) (lf 2214830097) (lf 2214830097)) (node (lf 4899512329) (lf 105014501408806) (lf 4899512329) (lf 4899512329)) (node (lf 16040714415) (lf 8560118010396182773810) (lf 16040714415) (lf 16040714415)) (lf 3219847))) (node (node (node (lf 107762072748165) (lf 1135002774548742190) (lf 107762072748165) (lf 107762072748165)) (node (lf 1974417) (lf 981902372551442472) (lf 1974417) (lf 1974417)) (node (lf 2007251) (lf 6789203534629336137736) (lf 2007251) (lf 2007251)) (lf 8389615675)) (node (node (lf 10035172900632860393480) (lf 8855139796094808195088) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 8265042170506912530496) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 909834881834975244) (lf 8389369885) (lf 8389369885)) (lf 3408135)) (node (node (lf 12416458905) (lf 783709901133512728) (lf 12416458905) (lf 12416458905)) (node (lf 1564859) (lf 945830694914506760) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 882803388063301668) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 15100813457) (lf 1116978477548240924) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 107759388057668) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 8560280143281303289912) (lf 7718199347) (lf 7718199347)) (lf 105564055560256))) (node (node (node (lf 13356032135) (lf 864793393975787578) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 8265042160611307880494) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134471) (lf 8117477194329896861704) (lf 14430134471) (lf 14430134471)) (lf 14020102025499227553884)) (node (node (lf 14161240211) (lf 8264925050528321617936) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 8043708267617806041160) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 801722100888141844) (lf 1827035) (lf 1827035)) (lf 3522845)) (node (node (lf 8043618171440365453450) (lf 9150368770466037219352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 107758515421196) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 115455969345572) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490139)) (node (node (lf 1368103) (lf 8265069172313467502620) (lf 1368103) (lf 1368103)) (node (lf 892997) (lf 127556167499880) (lf 892997) (lf 892997)) (node (lf 16980549875) (lf 8560280153176907939914) (lf 16980549875) (lf 16980549875)) (lf 89620398538776))) (node (node (node (lf 684626317392527492) (lf 1080973869248479267) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987297813) (lf 9150449850652492824628) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040009) (lf 990873288056143884) (lf 2040009) (lf 2040009)) (lf 2056431)) (node (node (lf 12147990677) (lf 7600923328666862616592) (lf 12147990677) (lf 12147990677)) (node (lf 864792845495992472) (lf 9298276015816687157320) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990887) (lf 6789203541226405904404) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 270359) (lf 9150422813661565763608) (lf 270359) (lf 270359)) (node (lf 127007486189767) (lf 990873288258060308) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408036) (lf 8117450189224807006246) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 900818886352863272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 647241) (lf 6567707497755597504520) (lf 647241) (lf 647241)) (lf 7986667575) (lf 837759151358033948))))) (node (node (node (node (node (lf 548883) (lf 1116982328255512604) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 864791188308672552) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583948873) (lf 8117233999950018412552) (lf 7583948873) (lf 7583948873)) (lf 16577650871)) (node (node (lf 2885787659) (lf 1008919577168183374) (lf 2885787659) (lf 2885787659)) (node (lf 12148170901) (lf 9150485879449511854132) (lf 12148170901) (lf 12148170901)) (node (lf 16711950489) (lf 97859890610188) (lf 16711950489) (lf 16711950489)) (lf 9445859000902036996286)) (node (node (lf 1677910023) (lf 7896107262643771342864) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 9150666037728258162766) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 8117396136133673811988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 1319067) (lf 8855301930079440338968) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 107764957872164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960527) (lf 8560181054193896308774) (lf 7449960527) (lf 7449960527)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 138546787147816) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 1135012667535654952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 6789149491433807593480) (lf 63228026216531) (lf 63228026216531)) (lf 136905641238713)) (node (node (lf 9731956871) (lf 7379382255796850196496) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 828760191729549324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17248952545)) (node (node (lf 84626873552489231146975240) (lf 9298167898639304491024) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1482909) (lf 666607515869544456) (lf 1482909) (lf 1482909)) (node (lf 7047274567) (lf 828753594659684388) (lf 7047274567) (lf 7047274567)) (lf 3440955)) (node (node (lf 6509830169) (lf 9298167903037351002136) (lf 6509830169) (lf 6509830169)) (node (lf 110514274869385) (lf 105015306715186) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657969261) (lf 9002893911361545863218) (lf 8657969261) (lf 8657969261)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 1135006073083625524) (lf 2617434119) (lf 2617434119)) (node (lf 32439150206995) (lf 1008926169741606952) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007261) (lf 828737105475076104) (lf 2007261) (lf 2007261)) (lf 16846315739)) (node (node (lf 3422724115) (lf 864770297587630096) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 8855365002464456196160) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 990902974870536204) (lf 14832853149) (lf 14832853149)) (lf 3293453)) (node (node (lf 3959660571) (lf 900803493189976088) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320504) (lf 74774039224328) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 66528037642281) (lf 990893079265738788) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 319523) (lf 7084369465202851627036) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 108858899685446) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 1098979471933669432) (lf 16846315699) (lf 16846315699)) (lf 810737552788455440))) (node (node (node (lf 40133852274697) (lf 1135009371618508858) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273685835922) (lf 8855401021365870575662) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761481) (lf 990866692060708872) (lf 1761481) (lf 1761481)) (lf 1153060609606975708)) (node (node (lf 15944596496389) (lf 7379508356586416799760) (lf 15944596496389) (lf 15944596496389)) (node (lf 94300641436780481776877608) (lf 8265105225299742343240) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 17248821469) (lf 1044916484390027284) (lf 17248821469) (lf 17248821469)) (lf 3195173)) (node (node (lf 51129237020685) (lf 8264952076524132401176) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369576645) (lf 120952655151116) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 134148204101668) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 56627600613383) (lf 8855446047466539712540) (lf 56627600613383) (lf 56627600613383)) (node (lf 7315628101) (lf 801715503818178568) (lf 7315628101) (lf 7315628101)) (node (lf 16980549861) (lf 1044956067077619804) (lf 16980549861) (lf 16980549861)) (lf 864780748853870616)))) (node (node (node (node (lf 1204357) (lf 98960543219752) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 1135007169977434152) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583948817) (lf 747672307484622856) (lf 7583948817) (lf 7583948817)) (lf 13872528070710259515496)) (node (node (lf 13624270987) (lf 1117010366271782998) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 8265105214304626065460) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 120952453365772) (lf 51133398278219) (lf 51133398278219)) (lf 8658067553)) (node (node (lf 5838921751) (lf 9150485859658302554128) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 9150593986731289870426) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258181) (lf 7748515297854340235284) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 1269911) (lf 8265042148516679974936) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 120959097602084) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 1044926380263669798) (lf 16175194343) (lf 16175194343)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 864786796906020910) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 1008916274136809512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668770955282) (lf 747672312182259720) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 17249018041)) (node (node (lf 13892706443) (lf 9150269686876188377104) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 7379562422871689527354) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 882806686598234124) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 10330428900450345582600) (lf 7084252369413516525592) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1135012671697354908) (lf 105012487553032) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16040927463) (lf 1044926379994693668) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 10805813401) (lf 837755296490520604) (lf 10805813401) (lf 10805813401)) (node (lf 15638012101) (lf 105015709368376) (lf 15638012101) (lf 15638012101)) (node (lf 140753663541480) (lf 8117450199120411656248) (lf 140753663541480) (lf 140753663541480)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 927841589735833654) (lf 10134560903) (lf 10134560903)) (node (lf 63225878437907) (lf 1135030259721961512) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007189) (lf 8560172030501967134728) (lf 2007189) (lf 2007189)) (lf 16846119099)) (node (node (lf 5570453523) (lf 981863889644093456) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 9150548936441364922432) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 1098993765584617484) (lf 139103322218653) (lf 139103322218653)) (lf 3293461)) (node (node (lf 10537361547) (lf 1008889885857480728) (lf 10537361547) (lf 10537361547)) (node (lf 1581217) (lf 81370235961356) (lf 1581217) (lf 1581217)) (node (lf 108807456308923179341512744) (lf 891820483057057828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195219)) (node (node (lf 1466531) (lf 8265006121918684200988) (lf 1466531) (lf 1466531)) (node (lf 761931) (lf 115461539594322) (lf 761931) (lf 761931)) (node (lf 68727597867123) (lf 8560280149878373056580) (lf 68727597867123) (lf 68727597867123)) (lf 927831143100301328))) (node (node (node (lf 79791760605864921497911300) (lf 981890282822516800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864371) (lf 9150666020136072118318) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711950551) (lf 1098953083654602760) (lf 16711950551) (lf 16711950551)) (lf 974943)) (node (node (lf 10182836929063844724740) (lf 8855247882485865283600) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719513) (lf 8265123239698251857992) (lf 106115288719513) (lf 106115288719513)) (node (lf 942147) (lf 7231871355800711905300) (lf 942147) (lf 942147)) (lf 3326245)) (node (node (lf 10478164980977407000588) (lf 7379517368183718068248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026930679425286276) (lf 12818677772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 801732000385220646) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 88859811120682653817520134) (lf 9298275991627431346204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 990866690986311688) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 1080953530968047640)))) (node (node (node (node (lf 1335431) (lf 105557613084712) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378440712) (lf 1116994970222805032) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 925793) (lf 882780298319003656) (lf 925793) (lf 925793)) (lf 13872528070710259417144)) (node (node (lf 1946296333) (lf 1117015863829921888) (lf 1946296333) (lf 1946296333)) (node (lf 31339772796967) (lf 9150593965840568942644) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 801731996492808204) (lf 121510733439179) (lf 121510733439179)) (lf 8658034753)) (node (node (lf 12282175639) (lf 8855364976076177129488) (lf 12282175639) (lf 12282175639)) (node (lf 1581243) (lf 9298240000213807661152) (lf 1581243) (lf 1581243)) (node (lf 7315693605) (lf 8560181044298291658772) (lf 7315693605) (lf 7315693605)) (lf 3309875)) (node (node (lf 1564815) (lf 8265069170114444247064) (lf 1564815) (lf 1564815)) (node (lf 4899528713) (lf 7248535588) (lf 4899528713) (lf 4899528713)) (node (lf 16040943791) (lf 1044942872669356074) (lf 16040943791) (lf 16040943791)) (lf 3506553))) (node (node (node (lf 10000343173) (lf 1008901984982138926) (lf 10000343173) (lf 10000343173)) (node (lf 16174817455) (lf 1008919572671741992) (lf 16174817455) (lf 16174817455)) (node (lf 8929206034056095482002) (lf 1044909887320309768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615731)) (node (node (lf 7600842263877932630150) (lf 7379400270195359711248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 8265069188806141919290) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 1044936275599491084) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 10268876937) (lf 8855139800492854706200) (lf 10268876937) (lf 10268876937)) (node (lf 516151) (lf 891817738707189768) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 127550328487972) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 12953329817) (lf 981870486713860124) (lf 12953329817) (lf 12953329817)) (node (lf 1044945627757707400) (lf 990899676537126980) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986896947) (lf 8560181064089500958776) (lf 7986896947) (lf 7986896947)) (lf 89620667195420))) (node (node (node (lf 13355835527) (lf 1080963977066709046) (lf 13355835527) (lf 13355835527)) (node (lf 100617462112403) (lf 6715425586424339398702) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 8117459179931387346952) (lf 1761367) (lf 1761367)) (lf 68727329366109)) (node (node (lf 12013723795) (lf 1134986279256391696) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 9298239982621621616704) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 127550597431308) (lf 778327) (lf 778327)) (lf 3391773)) (node (node (lf 12550627467) (lf 7084333434206809341976) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 105015306240012) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 107759387836452) (lf 136905372803301) (lf 136905372803301)) (lf 3359063)) (node (node (lf 10773348921001831055364) (lf 8265042150715703230492) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241738765) (lf 120953527591004) (lf 6241738765) (lf 6241738765)) (node (lf 13724936101522781798452) (lf 1098986069003436100) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1116982327450206224))) (node (node (node (lf 84122371432581) (lf 1135012670153392192) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638464533) (lf 7379562419573154644020) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843401) (lf 828743699054886924) (lf 1843401) (lf 1843401)) (lf 2105583)) (node (node (lf 10537345173) (lf 8264961079325340647440) (lf 10537345173) (lf 10537345173)) (node (lf 136902151184565) (lf 9298167929425630068808) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 747678909252026388) (lf 1990885) (lf 1990885)) (lf 3375401)) (node (node (lf 14832345237) (lf 7084387477402337886232) (lf 14832345237) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 134148203995148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501035) (lf 8560118003799113007142) (lf 8389501035) (lf 8389501035)) (lf 3211625)) (node (node (lf 1035927981531652258) (lf 1116988373152940072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 666607514057605128) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7986896983) (lf 85766403588124)))) (node (node (node (node (lf 7158066364012550996100) (lf 123156241842216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 981890277923356712) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510157841) (lf 1044909887320260616) (lf 6510157841) (lf 6510157841)) (lf 136905775456441)) (node (node (lf 5301739535) (lf 1135043456478969976) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 8265006136212335362102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 990883183660941324) (lf 138003407855819) (lf 138003407855819)) (lf 17249050865)) (node (node (lf 7896026202252887867526) (lf 8265123208911926280208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581237) (lf 107764958093380) (lf 1581237) (lf 1581237)) (node (lf 16443580645) (lf 9003056024455457079316) (lf 16443580645) (lf 16443580645)) (lf 3522871)) (node (node (lf 4362346525) (lf 8265123213309972791320) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 107764957872170) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855513644349823500462) (lf 828760195219259442) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375485))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 16174817425) (lf 1008923970718318632) (lf 16174817425) (lf 16174817425)) (node (lf 1728661) (lf 9002812823478508863496) (lf 1728661) (lf 1728661)) (lf 8255135803)) (node (node (lf 9731956873) (lf 9297861653864642740240) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813353) (lf 8855337980866691924032) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 990899676335603724) (lf 15101305051) (lf 15101305051)) (lf 3457287)) (node (node (lf 12416393353) (lf 810731499300388888) (lf 12416393353) (lf 12416393353)) (node (lf 1564855) (lf 990866690986729480) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1044932977064558628) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 15101075617) (lf 1134992876326158364) (lf 15101075617) (lf 15101075617)) (node (lf 120410416439435) (lf 122608700719172) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 990893080339775544) (lf 16443662515) (lf 16443662515)) (lf 734170311808974864))) (node (node (node (lf 7305658333200028598407) (lf 900822190994817082) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6863008549520194945170) (lf 8855337970971087274030) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 9002920909869565952008) (lf 14430036119) (lf 14430036119)) (lf 16980599029)) (node (node (lf 14161436819) (lf 8855220860888101011472) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 8265069196502723313736) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 828743699055018004) (lf 1827031) (lf 1827031)) (lf 3359007)) (node (node (lf 1286173) (lf 9297942723055982067736) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 122608700391436) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 1044956066809085988) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3318163)) (node (node (lf 30239724216359) (lf 8855364982673246896156) (lf 30239724216359) (lf 30239724216359)) (node (lf 565261) (lf 134153237332076) (lf 565261) (lf 565261)) (node (lf 16980582645) (lf 990902975944425546) (lf 16980582645) (lf 16980582645)) (lf 783715955561054232))) (node (node (node (lf 900799099506311300) (lf 1080973872671359048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363716797751741530132) (lf 7600959377255090946100) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1646745) (lf 81371108376588) (lf 1646745) (lf 1646745)) (lf 2056383)) (node (node (lf 12147925125) (lf 8265006115321614434320) (lf 12147925125) (lf 12147925125)) (node (lf 1116998273120780468) (lf 8855401038958056620110) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892515) (lf 7231925398996240449556) (lf 1892515) (lf 1892515)) (lf 3195179)) (node (node (lf 221207) (lf 7379562404179991855128) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 81371108990996) (lf 113812943986823) (lf 113812943986823)) (node (lf 1957999) (lf 8560172046994641551398) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 31338833174565) (lf 963869282075574312) (lf 31338833174565) (lf 31338833174565)) (node (lf 794703) (lf 6789068426640514777096) (lf 794703) (lf 794703)) (lf 16712130775) (lf 864780749122306076))))))
set_option maxRecDepth 524288 in
private def p21216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72c71d479d8a26386a3cdc4dd1cc91aee19c86ba8f2b39844b944db89b6390a3c4c3331c811e160e28e4c8eef0d5c3bb47698062384a3afc1c50f391d761af8e288e7b00cc70f41d5838a0752113c339044d087e0e4821e843b072410e437586ae0dd21bcc35706f10a7e19b829e83df071c0f74229867208a20ecc1c503b1076e0e281da84a7072c129434986660d221a3c333068d0d161998344885b0d64216437786ae0dda214c359085110ae1ac842a892b135424a473b8e7a1cea396c73d0e591c7e39e871e8e1f1cf438746fb8e7a1bea0c2c76903091b6e3b486da8e5f1da43ae46c98ed21b2236ac7690da91bbe39786ee8d8b1cbc36240098ebe0022363c75f0d8d1d4e3af87528d731e1435c47838f0a1e0a386c7850e191c663ca87188eb31e543ac477f8f461e82392c7a30e491dae3d6876a8d7b1eb435e47578f5a1d5a391c7ad0e451c6e3d6871a82231dfc08847738efe1e22390c77f0e411b863cd86e08d5f1e6c357474d8f361d32338c7b10ce11dc63da86708edf1ebc338476d8f6619c23b5c7ab0ce113c63b784f08dc71db427846e18ed613c236fc77309e11b463b884f0830b1b8c0c246bf8dc2061235ec6df03090446368811080971af402546b98d7e012a004c6b900111ad635a80088d5f1abc004430d866a0c32187c335061d116626b845888b7135c22d442f86b210ba272c4d309c9388e0d68e68810b13740424e17839a39526f6c69b1bd902362b6808c9bff0d7c71844df8a2e1e3a264c1cf1c2d052e19a814a886f0d6c711443389ba10ca1fdc4c91bfd08be1a0822e87f313841fd436f86b60dba1e5c35f07950f161af83c487870d7c1e143f589c20fd21f9c4e107e50e2e27083f885670cfc15942b7867e0ada15cc33f05710c5619e831483f707340fd41f7839a07da0fec1cd03f9097e0e7825e84c7073c131436186c210da0fac1cd03e90d761ae838a88c7137c23142b1867e0ac215ac33f0569099e0e7826684c3073c1304265839e09921c6c35d07190e261ae8388870b0d741c2438786ba0e1a1e3c35f078d0f261af83c8894f137425344a389ba128a250c4dd0941129626e84a49bef0d7c6fb44eb89b613aa710c1cf1c41386619f8e188da71e5436941f98a7e07e237cc7950df11d6e3b4875a8e3b1e5438e4e6b8d9e1e2a058c53d0a6a18ca056c0b1015a007a1b2c35506c939a6269869b09c939467348e51128e0b1c5044e5185ba3942734c97f153a0b2c50c4e67833e051c0b54e6582b202940cc46dd8e7a1b7272dc1ad1cb516362c7858d0a0d398e19f811705611e4e3ca87929cc33984731894505922502731c2e1059e281a730c2e3059a0b7c4b64e5f80a200dc03e4a0d8cea19ec3334973941a25ca72ec99300ca243a72dc4d30d361394713834a9cb32694526806512492a862b4808709e208743b987078e5e1c1a506caa105ba0b1c5064aa1944a0b2c550497392e6254c16289889caf005403e4e5580a207ea729c53d0a721a1a128c1cb04a139464b782c512fd393e3bc86c38ebe1b0a6fcc037026e020253ec1cd0a6a07da35dc09d045114ae29585b7053213c40f786bb0ee5166e34585d30cb5165e2cd85970a0d29d60e48087043d25ae6fc896b14fa29cc1708a7494fb0b1c1678a7c92d737e44b589610592258a046c1c9011a087a39fc75f0e7d3936064803104fa384c725ce0b01dd1b3e3af86ce9c9316b42d586869c8f0f9c1f48bf29c8b13ec27e86509bfb14fc6fe43f789b602ac1fb4e438d5613aa720c691069138fe28b85690392021c3c7821d1c7b1bf43724e3b8b6a031c07782510e221b2a316c61f0c5a1a1a388c79b0e2138e60da8e378156030a71ace35041608146944e359ae608046a14e339c66146c28b8dd69c67355c2898d58853b0cdc14e4ded866637b20fcc1cd00ba08b40fc4e3182a2053c1e24e2f8e621c263d687088daf06340cb80c28c871e8c36b46418c8619042834e2d8ade167a715c1cd03f137f60e68dfc9c5315c41e383c30036191c28344338c8e10cc2514e278e721d9e3b48766829718fc0a5830c9c4b137419e864f0d0d388e01d836e9c43172406f82629c3f09d406380f08f3b14440ec46c18dce1e743604e1d8d3e199a70dc6570bad1e3e0e2802d03b51df63c7877c8d6f1adc3c485d69c33181c08e82b49c2f171c32782649c2b03240784e138a3609f40ed4e118342061427286df0f5a1d82707c3590b6603242174e0d81e2382e37586cd8efe1b32704c10b0be604b430b8e078daa1da43cb4749876a020a042c6450945020e042800b0105034e30e862b0d0d034606980d103311bd627083f68d771aec37a47438ebe1d22358c6b10e851bf63cd86fc9c0b0d3418247518d6e1d423bbc52706ed1ace35987768e2b1adc38a47458d661d12379c79d0de5380e34986128de31e6c37847138e261c063c787009c03046c08c801e822b0454089801e9bff19140a884a29bfb01740fd434b86660d2a6fdcdfb05aa0af41688a0c9bf737ec55082bf144937ee16182d9140d37e66fc8dfb05b60b0c4b64dfb9bf22a8416089889bf30b5415e82d312e537de0a781510791075e0e281d69beb2bcc20c890c9be7104420a83fd122937c6209841708022b7a6f7cdef1be2008c0138c709be337bc5fb802d17c137be012802b00622f8a6f6c1ad0691) (ReplayFast.packedGroup 6 0x2e645a04b8f806a2e3a5ccc33d067e0d045cc81f4974700d41c98b8f899e07621bcc33d067e0d041bc8b41171e2e6600a826709fa07da5c7c33f068207d25a0cba516770f745d341fd867a0cfc1a0826104be13f400a81fc96730cf419f8bc11e322e921bcc37917722cde5ee83eb16d5110e1f7837686f30de42218f011669110e22187419e022d12221c7410ad2110a3a0c3d5166e00fc2de8740966f3c0459c4741867e0d040fa81f71e02004c27d8b3b0792125c1f38b40807f0f541aa874103961b8c3a28f31067e0d040fa81f71e0200fc00984fb166e2ce41e3839307de1dda3a0cf31067e0d04292852703fa014459b44439e022cc21bcc1cb1e620cfc1a08379041e07d40fb8b8717122e645ca803f002613ec2928355073e2e042b483d517160f1c1f787770e8a110c37143799e620de43a08bb117122e361cf8b21806a133c0eb47418e822e1c5ca852706ae072c5c0856916421b44221c5bd171a0f9c2218b8e964300a41cc873f06c91d0629383990086009c0eb86e50dda1b9c35886c30d661ddc037840f0a9d16ee013874086f30cc45e08bc916422e645ef8355006a0e7c5d185270086072c2b481d70dca1bb437386b10dc21b0c359877706f216f42dd85b700e2153c2a885831dd21a4c3ad876c831b2d540c68341067e13cc0fb4df38ad21b825e5c00b06dd06360c68b548ea31d443a34bab8a223a8c3af4adf89b2028c0c246d78dca1bb435786cf012a03c21e7c7530dd9065e00486ec831b065c3428f31071619e40c683cf00720da436b867f088a13aa33fced31be62b7c201890a879f0dbc79583cf1e5a19fc0c9843b088a128a1e7c36f067e0cec2228bcb079e11f423f879506062eaa798c33f068214fc02e81fc97972f2c1e88bd49e5f0cfc1a08a7c9e5b0cfc1a083c3078a13ec00981fc9e571a140cb833f06820e2c1be837f03f93ca6755816a86eb149c1ba4f2780a60d72792c3af0ac53c8e1cd8364973b04e41814b55973a2d52790c33d067e037e06f85c904cd2e761f28b9c9e3f0ecc78ec03906dd3c6e3be857c8e1f1c3c3b84e6b81de39ac2ea4f198b7e098278bc56914e93c5601880ef1c160762789c53306b93c462de80cf08593c3e3b986ea9e0b3c1417f46cd8d9a1bac0ed4f0d8b6a1752785c51b0b6a1e362ea878d0dde076a754c0b91d513c2678482c50596258a784c93f058e27ea783c48105f93c1633c833f0d060cec319813905f93c0e31482fe9e030cfc1a08eff80a207d277ec3350c7a1daa77dcefb1dfa2b7c207890a9dfb108c20589049df72434570840d15e51d063a081d68b87171c2e14ef98c7a197277bc097033a05b277ac6a71cc93bce03886c18d820762778c15b0c9e128a777c07700e6007a776c1470c7a0c3226dc1bf09b53bae30282b8821f17f4087829e9dd3042c2f9845884af380400f825705693b6676c841d08162b8a773c41d080a277a772c40b13b10b3e16781090bea0a7a771c54514a924ee256893a9dc3069c09640dd8be6184a06cc0dd01b206624f2c4b7097212ac4f24edf896e12e449d4a9b96062c5458c8b0f153627a276ec1a50d220b4c1a44edb9db624941ff89189db710642018b029d331a4431d84b11d313ace05985911d653b6657c8405160d3b5e2ce80b507153b0e0878ec29dab1c943994e6d835a39b2769c3ff083210444824ed19da2249420b89289da3106420d8b148ac7158c27985649d9f01040f74ecd81d2066c0b54ecb8c76197275ecebd02d53b2625b84bd13d13b1e158860304c93b16085818481ab035412f471f8e3e1dc2761c5fd05391afe35f812c9d8305540cc4ebf894a064437a4ebd8db61caa35fc6d30d7d0516004870481cb03940a24ebb83663a6a75cc0371c36007a714ce2909c93ade369873506913ad60de8e558d423952759c37f071513360d986a709993ac639784949d5f0d2c756c16d1d571b6c39c4ea98b420902267c74106c9041e35084ce820b041c08282510e2a1ad20a6c14d029e007a753c10902590ab60cc82ad045d3a9623d80828b87170c34342278b16089a751c5511d431acc3734e9f828e05b274ec681045d0c3e0a3863d061d3a6e35384ea9d330d2c74bc65d1d2b1dfc3994e9384860c323a0c6ef0e813a461a486d502593a3e70082b69d1b193c2534145828a05aa745c147097606843b18643012e05b273ac11705692a6e2bd868d097a052431d83b90cba39d424a4a978da604a236ec6dd0f512a1e2ee866691e32a1c54b8a9b083223c2744c117056d3a1e0288e2a9d0b164c2d74e838a6a38aa740c13f010539fe085812c9cfb1a441a544cf8366133c2754a87953611dc54344cd899a13aa543ca87082a23c273dc151094939e629f835c9cef06440614e758e5e1e9a71cc07b1c7139c60d780f702f12a6e54d8e7108262a1a739c19f1cdd39c654d8477082e2a5a737c699069539b634d834a9cd31abc36580ee8f0f1cec3c34e65837a13aa72ac4cb09d51b5636a87389c9b386c03f4e43899a05e2478c23d11e1390611c80829c77162c1144e31862e0992714c77f0ec5387e38386de8ec31dac3b04e1b809a013c0cc4e1380121b42708c59107152a86009807c92e711fc18247b58b2216ba3d9c68f0f6312ec27247af81be172413247ad8cb6144c32e47ab83922a823d1c4d31c2114ae0e3852a8f43)) (q (ReplayFast.packedGroup 6 0x3c0058359019a2fdc60281c50a36022408686e503b609a42b2827904ca098c5ff830705422fec5fc8a7503ae023438281e70011043627d856706b21d3437086af085a115c1b98b88819b132401c80cd09e207ac3cb81eb0a3609f401c80cd09e2159c2d9802106b21d5436f842d021a0dcc36b8768821b0da400584fb08ae0d74050803918aa0f5c08641eb807202840f544f1838a3082066c0a1007203340e281ea819b144c2b385b306b213c406686e089e3028401c86e50ed207ae60d83d70e01033601080a109f616cc1b4803900160d643a6842d08ae0d7406686af06e6306462a827d171a04362228c56819b022460d827d012a2e62025c6e1010e072437e8a7500960872050c039019a308401c871280970d643a686af085e10b408680a103d60dcc0a587250095033633882430016003c010803b00720db41b484f10ace16cc1ac81c50a3617e40ed80c9019a1b943758b2b164e302c5fd86fd0dc21dcc71f8a750bae17542c4863d0d1617c43b78725061919c601c803b0ea617e406780c917f917e628d800b001e008401d803906da0da427885b303b61bac3b985d50bae1a2c0e2856706b21b94370874d09f610bc21684d508ae18ec1ae8b4907da17e42228c348bf317e40e280871c7e1abc19c8589021a02840f583730d7219c25a4cc3918b6021c1b986ae8ea700e439ecc210e270fb4380c4451839094e12987131e2d13c627885658aca09cc13a8bf68acb2ff413e8c1289e309a428084fb0b660d641328263060e0cf42788bf718423044064827b0392021c78b8c150e0a0a843a98009181e10b4024845706ba3062278c5710ade13ec2b381c504fa146c13c8b2d18162fec5ff8f1705421c045fc84f10a522ee460444c986d20db401c803b0042003c006800b181a308c5a58b491746317c6378ba10dca137c39e826904e209dc6368c3f1892159426484fb0ade15c45dc44c996922d2c1e383c90b221324316856109fa14c413285ad1c492e8601c803b181a03246118c6f1746317c007800d0dfa1d345d8826904e230fc5e283c9091a10bc2d88ba0978b14045d04bb18072008401d8c0d0192308c6378bb117312e8e01c83d717452ee631685609763059c5d1c44518d115962af856509fa14bc13283130c592e8613283071e2e30ea5ccce0d09bd2e362d980c902ce123c70a842f17171d343654b8986ba300a38bc7530e2d2e0e34085ae8e7b14440ed81d704e209dc1018c3f189230c4150873d09fa07ea09ec13d026606625aac28104ca0c1c78b8bfa86ef149c1cc804306ed1d4621787510eed2d3615081fa968714a476746d984d209c461f873d04ca30c418382030db230ea39ec26904ee098c1508c488db315a40eb8e3d14e915de72584de86ab00fc19f833b0406080417e82ff026a189c5a140f196b62d4404580f10aee2d5c5a6835516e915de28e80350aed1b3628e803503b515de01f8b57169a2d640638271052e07fc0ec86e50e2209442de843d16c103c65a88b5b0a3a00d40458b57169a031c138835516ea1b34078435584e2147401a803f16de076c2da80c706aa071c37286ed0dd61c4436787730e7a175c2bb86e10a521b645aa40f1851a0cf419f833b01e203bc0af8121065e177c1804b8184a21c443724b79833e3aba5aac5b504a2094c2eb85d5052e0a6418786550c2e1e4c39346d98b6a031c37286ed0dd61c44367877304a2094c39e80ef0bae175414b82990612066c25e868b02da185c3c986d89683033c2de842e96771cec3cc4b358d2e184c598c7990e760d2258ec697069125ae1da81370105022e5a882430116147428d8b3905122f023cbc6ef0ed11d0627e84f70ac10a161ee8bae81171d1c5a6808b16b61d0401f803503fe09dc0ec86ed0dd61dcc3678f21067e0cec5b58b61019203bc090828516ea16cc73085d4850b048419f833b0c4a1e52045cb5b0e8e1d045a6803f006a3c840e38b1d16c22d641428b7504fa022c3b44285867a0cfc2df828504c1022e2d980c906b200fc0e383310dca1bb4375874d0d9e1dcc216842f1c2a03bc2ea85d70be6042c31d84b50292066c34586171c121e5c020872f030a1abc04584948ebf0104092806c8e8f0cf419f828701a91d0e11e855e8e8300fc19e833f04062d6c01a87410e8603523a0c74116991d0e13487428e832d6c3a08035007e080c3a1c75f0dda1cfc7914741867a0cfc134827d04c216fc5ba46b786820cec120468380de393c2a745e58a4e153a01fcb551e5e00fa2ddc087173d15b613c81d88a9b1adc3a3408d8ada387c046418d87d62d1201fc18d007e110e22185110a1e2e1a221cbb90a3a2e4a01fc18d007e2d521eac6790d06179431943799e1227e20fec60b12d60c045d4403f86f200fc13481fd07aa09a40fe85cd067e0cec2218b8304de09d45c28f0516f1110e13481fd04e62cea1eacb8704e62e9201fcf3106820cec01f8bb117722e1c2938f01166a010c1cc820f004e076437686e70d861acc0378ea90a9d0e4e750854c807f0de47988b410b6a2cdc1c98b89007e083c5c6403f9e622f1401f856917410e4e59b83d5172a1d0401a8393041e16ec1b243d5966e0e4c29385b503960d5419f834116623c04597804303ea07dc00984fb170215a41ea86d117161d0c22183c6966316d45d1820f1e0200fc2b48b309683) (q (ReplayFast.packedGroup 6 0x14dc1c64d4199d209d46a045bf8b7e098a796c0ab07e93cae34a869715a1340e1398d029e4710044ee4d4f8d2e353a053c0a700bd36a634b8da89e432afc57c82e113213c7e0d681a1034e24ba78dca89150612b45404f198a6e0e12787c9850336273a36bc10b0dad3c2634b869915f1389e713841708022b12782c5e716913c062b783c6919710641ff88ca816f002c00680b690df073c4378e2510b93bee17084b90bf10436170810c8dbb18ec25a81490db91d6e3ad87389de7102c4c64eef8a82185a086c10b0be6069434b87891c5e1cd43ac8793021904a60cd83490e6a1ce436986db02511b760b586dd0b353b9e16988f09dcb3bf4398411b856a0acc08d8e2a8cd71a2c0d0866a9cef07340e782b2825339dc094466b8976174c33584e49d7b3bb40a38ebc969b16645a64ed385a61b5e0d280e90dad3b3e1648c588cd3016c15c46198a2e075a30ac6190cd21852765c5f30c2d1ad612e85ca8223044435a4763834222d2335c7650ec61e4c3bf86130cd6166a714c10b1c5d17c603085f09bb338a477c4dcb8f261dfc2e98eca934303244d04bb18876118a5d6cbb11baa0e546e548db91b60ffc46e4a658832100c53240198032005405b471f84aa3862362c11d05711b065d686c10e3e3592037c6c500dd05f60be8dd89d97196433586128e3f09d413e8d3e8bfb0e446aa4337866e17f438f810e9d8306c42704eb1897617e222dc5f308b51b065d68ce680db1b040364eaf880e2b12754c5eb0a453a8e3488e2e9c0f381c0964ea1825a381c3094e99823a0ada73ecf1b0dd139e6676827319f131a606d8c6898b7067c3c44c3f8c62316a606c6310ac51596074812682fb15946068271187d05c61da808082df05bc0bd8170825f00c40eb412b825e05f40954e7782fe05aa730c6971c5d393e46988cb1c97102c4684e3d85c6261a717c1a51d21315e62b8d5707be324a713cad107fe2b1a712c15b0629387e02e8e2a9c1b2b1c2028ad09be718a41824dd98aca308a6e4c91707fe248a6d4c1a51a9f0d2459d86169a3f174c06e4d0180b6117c1ae4c698622099262fc68b0ba6184a62ec00d0026020262dc6290a45013e028804f05711e8e13a8d2481a303440804361828e1e8a06cc0d906c131662fa861698af0f741f28c8a98ab149c3d54ba3818e2c9a3d3c6910f4d2e660168b988aef00b42bb499f83522e8a3afc2050ebd1e8613a87a08e9714443a543558062267a147c28f06a92b7e19c8ade968708245a14769833e39f226ec1c50ed10fee26e83fa989f0e541cd8d4e9897021c2b4821c987714bc29886869873148478f4c07898e301a61ac5f50539306e2618eba980f10c46014c0597ba3bea601c15109452ff613b827b18452fee0c7818902f12f765ee8bfb081210845804bfb97ba2454203892297bf15bc1e54bdd883e107420289169793015c0cc4bc588221054209892297732b142048abc97470d1471786ba97432e8c5dc8ba1072a313a5dccbb917470e745d14bb99742312a5d8c391073637625d6cbad1b5209f46804bad84e609c468f4ba387420e5c6e44ba187360e4462c4b8d807e080c0ff8bac9713170c13244e189c202ac0cc4b55834a04a23f5c7e90fd6141a450c19f03520694450427f848a09fa5a6c5950a0d2d2e048849b07912d2633b867d0ccd2cfe0da879b1dde137476047a7896218ec7658e990f4e05ec7584b2d834205aa595c19f1d3d2ca634a80dc964f16d41284a758b7e17b24d0c0311c1a07623abc7570f21267e13b81d892770a347024933880228da3cbc2a105fd1cbe705872e8edf101451c4753827e0ec401c85668e97083c0ec473d9e1e0762397c03101dd1b16362874a8e4b010477947018392142c6f946d79d6e04a22eac5b30ba91ae61a682408ce304d408045f9835a1a6c1a48e271c4517c61b883b68acf014404044f185c63822264c5250dc1125627e8262891f105c4cc40898112123c4cf84bb1341123e25784b5134d089e0518226885f0adc13043d78d320d1a1ddce950cb50dce11c830486db09f40ec41eb80a60e1a0f3c5f302161a5c17083490e6a1b4c3ac8793025a043622d83990c2d033613a814a8143017473c408d9dce3b944ea4089926624ec49a4045830e39da01dc0390e7a028426480cd0076011413e85b30072008400684df17321b940b3874d085e12341e4844507b23172022c021019a132428d803b04fa07142d9803906b21da43c286e50dda1bac3a686cf0ee610bc2168e150bae175426a810b02ca05840b3868b0c7617cc32e87a50f4e1d64397845b092a02240048045030a111459f403b819a132428d80a10b6600e401d8021001a02342b2810c811b0334264851b014216cc01c803b004200340468bff04f2043608681da811b003401d803901420334264851b0b660da41b680210022003c005835b011a075c086c6e50e9a10bc24683c9180a123c0f3408d965a2ca404685070b8e2d340868bf8811b146c0e285b306b213f429281eb07923014046826903b61b943a686e1077610ba046c52509fa07141328307011a2fea0f5c5b3091a10bc3aa870716aa302a066c03b007203246058039007611141f68c068143132401c803b014203340648c0507ae079e2228c06821b080c60485610abe16ac31640cd8992028428085670b660da401c803b0042) (ReplayFast.packedGroup 6 0x1bec2228b7686eb0dd41ee843709a91d161198a9c886f11141ba83e107ca2d9a1bacbbd167a142426c8b250f1e1d543a786ef0e8a0dd45e383a3086e2dfc7708b968f1f1e3c26c4b25968e0ec45924bbd97b62ef259ec509071e0e6c1d08bbd164b0dbc78e8b25007610ec59e450989b214245e14bd18d4616ba5b8c053074e02023c7c42908762f42284c509172e0f945a945098a122dc41f0844516cd142628483e507c62f5c7da878f04fa11445bf4fb587ca0f8c5eb86e50e9a11042148bd09f6700e41d38f2a8adb08342b64fb18df62edc1f08bbc9f5f0f745eb4ee184fa1d2a5edc3df16e12f0e37d8b77977a13561f28b5c885316cc26a84d7085110ae21587550dde137237dc3df07ba2dc226cc4d90df62f0a26cc44516ee0f8c5ed437589b2135c1ba4c59841a0d52215c4d509ae032421547998d4e1ed237dc3df16ed16f62de825089e3077c62c82150df61e621c4c1a300ca13c202ec05d071138ee2ab85530a0d33fe353859109d6062c1c5453f9c7609f41398cfe871314fc1c44e3b99c209d469e478d89f613d42b047518b86098236ac51b0f1917164d98065126117062e285c10d0d16e62ad85ae89a7028c71d44918d3606b41a487350f2617cc30b810b0daa151417085f30d3606b426983330816168c2fc83490e6a1cc436987590ed62d5422d8ee90b72124406480430ea11b5617086d48c87190c399834496630bcc7444b29832a0e2a36acee10daa37b222dc10b08b52b7e36a8f308d2b1a5416a8b311651162e34e866686f70dec76b44938b160ce426a87350e721cc43ac8adf0ed6124c22c4c8798e209d46434fad80360f22230c46100b60d727d5c3851e323ea629d868694b7160c2c28a5a9f4f15145014fa5839a08ba74ece9d05713e767ce8a3480af015c1c34fa383520d2a387c4d90672162c38782289f43045c0a04e0b80620764075ce0b01d53e767ce89fc9f3f01fc026805307153e765158a3311923cdc50c4f9b86ba015c37a4f2b80a601fa6dbc69107763b72320c571078507562ab85530c81071608b830481e71474076c0c91e29000e079800301d9065e0e282010082065c0ea4dad9b5a36c41c88db68ebf00943af45158a3a145245ac1a311693a663498f2a8e97009c3a54e1f8c0e3a6254ec53f1c3d1b6601686d8855b0d04156410582120412504ca091f360b3416f8a9c9f372a9c1628ac0997b2bcc57884af13b132c61f283d119610f361e683dd07ca0f4465e4cb999720f747ccc3e5195d32e66d983df19713e5e103820d1a593e566ba8dbd0406351a7c9c00f002a02026e6c2170df21cd2664c56f07850f361e683d307be37321e6ccc3079a33227c8ca31082e28ba7c7c011002e02027c6c40b10fd3e2e209841107fa2c027c4c12d1f0b1b541a24f5d80a23d727bdc67d0d02118c0c784a29e9b3d347c24d7d9936322c1018cc09aa735f46a982031b9d24ce7bd841712653e1e16f89a49f0b275420089d8955b06f471b4a9f953e0b1416f8aac985730ac366c6cd041e08046c445398a7207da7bacf751e61282650c8a33059228227c1ca1914660b844a34f818826292a7bfc0ff00793df67bf8d4b1efa30827bfcf7f1efa07fc6174f7f988e08046bc4f7d841608146984577818e15da7bdca3907fe292a581c40116053de661b8e3f17e13d667ac8d8f1ac608046354f599eb230841018c2e9eb3083c7ac4f77945228bc2058a309eeb1e1c7a140a98152030a54fcad3059a2a7a7b9ca2114160b245264f7180d604b27b7cef313213db62a585491351079e0d281e6985730ac60e820318c93dae648820119413da610582011af5384e0248e129ecf2f941018bf09ecb32441048c828d9b357c1048d2c899f1b3428e8035099d3d8e0f883029ec314646b24f599a6208246b14deb8ee61c0a622c5111bd530b66bb8c2d183e303c1038c14985b311410681ff185931167ac8c449aef35dc1088205041634ba6bbcd771a4e08246a44d77841e08046bb45158a2a143c6b14f5f8a22145c28e8dd29ebb14e47154f5b8a7208b47154f598406309a5d5c52904062eaa7abcd551a52082460b4c25986e080c6124f558b66175a30ac5470c293d4e518840114513d46208841311293d3e18182810d8938b61ff8ae09ad335a4104820f1a4535a669b82011ad10fc61f88e2c9e7f14547194f0f9e7e3c3a7a2cf45082e104c55e4f4d88260ff44ef4f33828e2de278fc19f1e6536e665c83d31b712ec65d8848a9b5b0e6c1ca8dac9e1f3c7c78746158d2e18541a44f4b8be6353a7a4c1ad034a263a6f8cdf115e53d1e0d681a50fd93abe0d2819f12612cb60a484af165938367068abd1e8e2afa706ce0d083a3aba7a3c40b15753d1655f841115a13d0e34c85a89e8306240ca80c29e7f3c7c0d2819f12693b660d2819f127130d676c8b151606101c57a417f986a05fc1864f3d898a199a738c1511ce12cee2068aba8c2b2cec30a4e07809207ba06ec10b1c0e03723d8c68b0f613cee2bd8ef89e73100c5804f378ba61a2c0d482d50f122cec06e48b5834a066c45a4ebd81d23af279ac4171201130626086669e6717d41648d4e97732ee447f437f86fe017a543c67d0cee2a1a75ec2451d79186601686189de73ccc779898e9e67107420389969bb312ec6ec4f318d320d224d5ceb113552bae0878aea9e5f)))) (q (q (ReplayFast.packedGroup 6 0x1e4c3b585a30c1d08fe32d87df178608fc3e2880b034601941718ea08cb7073c0e6865b14ae20aa32dcba917b62f0c18b882d048a0c9411d8323107a20e43fc863d0d1a3bb4391879f17ae196a5edcba9062e20b441d817f178d049e0d18065024d2f0e5e18bd986461fe25e6c1cf19fa09cc66f4bc397862f1e192883c9787057c00e801117862f1c3ef8bcd063e04025ebc4bb17a711e441b4bcd8b9a0c5c416834d039e07345b18293105620a4160824501d233f25e3c481178720ec2e98ba9863e20a20adc15b17512f0673987fa836706cc7214bbd83363bb425d872b0ece1b8a5ddc59d1e01117622e80a08eaf3b2c3ab845a976f186c31186868a77028429d8e88976b20842bd882481d709f426e803101d5193617286490c9a38ea296c52d168d2ece0d0819f033a23fa5d4c1cf0c9e0c525d2c19f033a1f2a56fc1a515be2d525cfc601056d1b8e34784e48c6f18e431b86e28c2717d41648612972f151c6a74b918d4239925c7c2e11cc12e1e34b82e106911536286854d0eed2dfe0858b5496fb0b5c17188f087770eec3b4435f85be3ac2172c35f05c92dee2a38eca96f33b347558edc96ef3ca47d14b6d833e05240b54b698c761a4432d4b679daa3bb25b1c60105652d6e0648e0a96a714b47034b39855207ea598cf65041e3daa1c4c6930a8e0e22593c0971d3d2c862c883f2963f095402540b18c020acc058811a958b0b8c16f898a94cb3a2c4d8453b8a76181c7934a5785de398a503c40b145117fe29d85ff1e4d271e69e8b411aa1127e24f84548a7f101454a41fd8a7e07f24cbc2d30582281a46dc2db13f5231628e8b20908328e42068a4a8a2b3d7c28a8d570a163552413ca95083223ba40bc3e519351f563ea840311110a3e1478cd7051e0f74660480f8c020ae23fbc49709a119c614586708f4f100c5624791880628da3bec0ab014a0f1a3b6ca6511b51c861ef8c888dd3231c16488c48dab14745c746c78b223cba362c2cd14e507be2da826f03dd1abe30386c483fb07f46ac41b7836e3e82320c57109320f220b0c4990c8102f60b080bc8cab180459843838b220e0c1c54619858e3a9a2dec5c304cd16ee2d980c91cd516c61158e2a8afb0c44133448f891e268c2008996891f0ffc247452b8d22052425a8b788a1f180c15b82b904b20c12277c2050412185a1dcc68d1e750e962cc8f2686b713ec280826502350a461488cd907ba3312198c28306090c262f98efd0f223b2a173c1a51d6d0b961ad83cc85330f8c1f08cc2819f033c2de429187be0f946eb428f87be0f946e942518d023d7415b424f87ba2d4a0fec53f1b4e09c468a41e98a1e3d820b2c2df1c79048e4d482dd15a9037e1dc87a681ab0b744d6409b89fe13e42ae404b8c020ad2023c5210a660e942b0400786760cfc198803f163e071c5c380d504d20c9c1948b9f16b62eec2dd802d0ad2137c71f86e50dda089437e8711043e011c5e0804b000e2ea41458b7b018e2c9c14c81e903be00243fb8817104e05941a286551dc9001e2b484df0dca1bf410f86e90efa1bac39086ed0d8e1c4471f8223044a145c01681ff000d012e0238bc1170e2d6c06a82691776137c3728517173e15a401685bb007e071c19e833f174a037c5b18bb306b216cc0cb804a800f15a4184830b0b6a0a5c1288007000a032c29581fd0136067c0cd82e48137026c0d489c6808f2e7c5dd856916b616ec5c380d504d2137c37286fd043e1ba43be86eb0e421c4401f8e3f0446089428b802d0652071c58f8331067e0cec1448291051a2e945bd8ba906120c2c06381ff052e094427785b70d5e011c0fe81650246382a0fec1850e721db40fe8aa31cde15f20fec6910d160b9a06ac1fd01aa2e1c5cf8b5b17763c5c37e86e509be1864138827304d62dec5e0828f175107f606a8b87067a0cec5ad802d03fa09c41398b7b17822eec2d8832f0cca093a2d8cbbb02ee093e1f68bb483fb07f401f8b87038e2e7c5ad8bbb0b76137c71f86e5049e07a40ef880f0d5d093e5c38b5b1776137c3728b9f1c7e16ec01f81c7067e210435781e113f107f61a0833f007e2e1c06a81c7000e092c1278a57173e2d6c5dd821b0a2e137c37286e103c627e206acb87067a0cfc19d8ba51672037c04580d504c22ecc0168b7b0b621e1413e812103fa1b525b1c0c5067a0cfc06f825f050e2ecc0648b7a96bb071c02081251cd12d4e1ef83db19a515460d281a9115507be2948297040e15443ba86f10e2207bc0028250969f072404386ae968f071c7094b3d884628da39ecb6907ca2f6238dc51b0e7a3d522f0c69105aa1e2439a8dcb0e6505fe16182450bea18f40bf879118bd05fe38d872302fd17662f085d90a0d2c965f38bf504e62f8a0acc533070905560ac8154894b196c74a8b1c88c7118c1c544378852141c1de84a4804310dc010844b1f611e3e2998f268a3f147c2d7474f91a2106c52542fb85f609020aac155003d191e0d88e368a133a5c1a444d99f5a141a231c19508c5129e0c884a68857056c74644298c8e192c28343758b221bd2010c02106ea2db421b837500420f8c5e940218a12136421583db07c62d7422683af06de2d3c010843b16a62d8c28d827d08520f3e1e781da885710dc26c874f089a2df421d8b9108562f323a7c4371f5e2eda37dc0ab0715135604883c8886f) (q (ReplayFast.packedGroup 6 0x1ef443a886d03a221ca3fcc09b00020ce40e787e70fe21f943f7869907ae16142a387310ed636541858d9c8fc307340e78b631cc6005c27c84ff002201f46168f7d0aba08ec10d875796fa1f9c16887e08437073c0e68e630022005c03e83e502fd07462a386931b2a367465b8d490eae086c04381d08fbf073c0e682eb1cc5103642a87c9081a213a304c46b0c111eae0008221039e073427f87aa82e3005c00881708fab1f543f182d7107d1f5616582bf0fc11f3e0e687cd9ad2309460847c5834a3e223dcc8911d4621b22b5c8610fca21740858b8f1c5e15ac34d88628f630d3417e47ad90aa213c20588568f570ac408d818f0cf60c523d2ce5b10a91e2635783028f0f00fc5c9820717091c6664c8203196d1c1e0e781cd101d072e0d081ca8dbf191479e456d8a2215b236bc6970dad15f61768b1e870702cc1c142ef81b615f20f4c51d03d106de17781b68d1f144462c4551835a1542056c2e50442000405641cb8d1e3762082c1cb02091b667c58df08daf0b8436b46d185c236a219bc4d7066d0dfe0cd87b084ff02cc1bf42498d2e3b3a123c69104fd074e20e884c83a3074c0e88249048e2d1a35fcda507ca32a234ac0ab0de9196e0e781cd0212042c40886af1035190e15d81cf039a0b2c171884b16c621d230ac10b0d7d183e00e801108f604022fdc1b909d517d6439841710e1174673187e68b7321740a387fe85e30bc440f45a384e63c2a2cdc6350c7618f4437429b853606122c0c6911f461da43e0457990b615e430a87fa8af31fec42485a302b6214a0cbc027032d0896112876a8aeb088c35e456b90be120c43244e59e8e21c40d387e682db08f40b6447588321f2a13fc1cf039a0d2c1a38e6d034a0aec40f827f0fd911ce26b8ec4877711dc268429f839e073414f42f18f86108c410429f85e22d8a13fc2c51cc62152126c7dd1cc6204211fc6a30b7108766bc8dc30406352a0b4cf430f0e0f5a000c001046a05a20b5c16b0f9e105423b887882d7100c1fe84770f9905a6119816902d61f520f6c1cd03cb2cc47b38be282ff073464c8c8904022fa2095c017002204aa0b6c4f909fe11e42ae416b8802106c3e74169816a16747d2412b80fa121403f40f980ca04aa000c001047a05ac0bf882f02d21fe43e2809702da20f434880f906323ccc41640f9907a1fe40bf80f882db05fc41781690ff2067c18e8329105a20a459584730c8505ae0b487f9000205fc00e8011095212cc25c84bd106a20dc41e86450d4e3bd423d83290cce1f143ef8101105208fc2ef809708e60c1463b4169800208f43e284cd083220da000c00102d20cb43fc416980020ca40bf882f033e20e434c882908e60d2439c876702d203a43ef847b106e1394414816901d21f7c23d816c82d305fc4178829033e20e434c847306921cc439187390db6000418e882d028e399c0b5830d0c6a05a40b6c4b9106d05ae0bf882f1052067c41c869908e60d2439c86db039e07347338245105612e441b81690cf60ae408181171da61f7a0b4c17f105e20a40cf88390d3211cc1a487390db6399c254800104fe1a84333400182fe20f41dd87f9000203e641480f9106a056c19740f982fe20bc0cf85790e661dfc39c86db0e6a1c7423981cd029212d431d85a30b362de40b5883b0fbe09d432a847510563b0c4194001907a05fc41783bb0ff2067c07c87890e6e1e0c39887230e721b6c39a879304d209fc41c86990f72070c0e68319105a051c776830f0c1e05b43ef82eb05f2202c04d882b1076151c125824d0bea18442e881ed000216040f28b9b1df9000636886df0d9e1c1c10e8001010e03bc0b441ed8ad615d42d4416d82fe20bc0cf87890e6a1e4c34c81cf039a05b441586af05da20cc41d8b7b101505b60bf882f033e1e243988723061e3bb431e81470e661dfc39c86db0e6a1c7434c87b90386092c12681090cb6039c25e816d0cba1eb40438c4b0f561c142fd800903da0a7a32dc17f105e067c3c48a970e69183e0bf882f033e1e2439c86db039e0a4c07184bd1ccd03e613f817f105e073c0e682bb052603e43ef82e1058e196c41d43bb877611cc193882888e705fc239882e877720e441e8327105205fc41783d70af60c6c416863d02fe20bc34c87330efe196432e85d3107611e425b883684ff20e413f860f07760c9c3fc465b96c620aa1ddc27f107a17340bf882f077620d430a85a2877705fc417883904fe20f42e6869902b620b431e84bd077518563d4873b0ed1183e28284f90bda105c5e945a3896a2da22bcc17f105e073c0e687891dba0aec15e87df1cc620aa239c2d1101509fe2e6817f105e20e419687f9033e0c74194882d105215e441b827f0fbe107441885df10761a5423988328af320a40bf882f033e202c2e6817f105e005c0e6801105a2185441d86290906121c3128081185909fe2e6817f105e073c0e682d3047e37b439a86d30e322dfc13f88330d5e20aa11fc0e90bd220a20bfcbc717b22ea432d87df033608fc4158317105a05fc75e8bd7107508fe1a681cf039a1abc4198b63056617bc5e3865b0fbe20ec0858bc3062e20b428281cf003a005c27c81cd0022194c31e868b047e20e42d186590af20c7c1918239105217b4080807d1016026c16d8d4d1ed2342c59286d918d9168e26b8bc3062e20b419a87a50f3e) (ReplayFast.packedGroup 6 0xecc1ee8c9a822302e405d83df0196005c0e6801107ca34c46178d81041a01fc1d98d8e820b02e400b8011020a01fc244807c820b032c0e68c990176309a065c12b0632032c11e800103be04ac08281e30222000419c81cf039a0ca4193831f10b6219c40487d9116a21dc3578147013a0d1444884730e71078e194885b0fbe1fca082c0cb03c604ac00081df047a0414088831f04321f8c3f3847505be1fc210cc7df090a212c16f8859047e1032088c0cb05ba08ec3214105819608ec0f1847d0256032c11e8001064e078c0ef8339039e0734082811110961ffc3e585b90fce1abc5d2809d00ca21b426b8614822300040ef812b03c6032c11e8327020a0ce40e781cd0b02228439c811110b21fc43eb8865100e1abc04e814708e6223a088c12b019608f400083270b021ce43b387350f261cc40ef81e3020a1a440e781cd02221abc11187db04322002111c69104460dfc10c84771115088e39180010672141427c850309fe1fac3f284d70be618f4112830e8433042c2f98482822304ac00083270b021ce43b381e303be1fec3f1837f08ee2152082c1210fbe121442587fb10921f2442c8855048e1a445d9863d028e12ec39884a516ee3ccc391802b0f423bb2065c1e3025600040f081df04420ca4193831f06320904082828b0222026c18487df00f6212c42d87fb1092215c3e78691033e1da40a385850446086439c80cb0e610c2600081df02220aec0e781cd06061abc0f68309113a1fcc448889f0a8e06947a54309804207340e786af03da1a441a387350e621e4c18485ef0572040c7a08061092217cc3dc87e889231c8c000833910ca201c76c81470aea0c3a184c69106121fbc446889b0216120e2778e2e861300042c28efd10ca2dec43041ed800221cc43b885d10ea21b42c286930a8e135c184416d839a073c3578001067205b443988770ffe1f9c43a886d10e21614349859b09ae17cc3b0837e82db13940e681cf0d5e0d14010873102da0ae42f7848303da1f6c4018805100e12444004483913a1fcc44f85470da107b600086911d62218c44a85851df905b60818f4100c21f142fa87f30fb60d7c3f641118576120c23a88551096216c75887fa820b0004110812b063e0904193832903be13e427f81050aba05b423a88551096216c3fd84bb0f490416000822102560c7c1208319064e0ca40f18269039a30b403d847d004207346bb800103be0ce40e781110f761f8c425885b0ff6212442b88590f2a39cc34c819f028e16142a38d9d196e36546a48731010e088c0168efd0d7a16dc0824111800208840e781cd09fe1abc158811b020617bc2fa81ed02222e3c2a388728beb1fc443a82dd0f8904460f686d110ee1ffc439868d022107b63f382df0ff104460cd86d105c6382443640cb8c7a1c8c18687df0f7604840008339038607346168def05f2008442c8efd030a17cc065811083c713e4008836f025600040ef84f909fe078c2af81ed0fbe213442b856b8a920a3a0f6c4f909fe078c2af8f8f03d9078e09584f909fe114c0f6856108ea08f40f14475839e07341768b6283c700040ef884d0f92107c0f14453802e004411e807e83db07340e8cf5907ca07b2095c001044204ac1a681d108a611d4120856b08f20c122b5c6a7039e13e40e684ff022e195424282b90ac22e0a23ac45308f6114c0e8812b069a0c1438384831f1e3d02229c12b069a114c23a823d0be911d6095834d08a611d44384453839a073c0e886af02560d3415d80010442114c12080cd0fa61f1c3e88e6d0d361cd439c86d30f261d9c2b583050f7e1c1c0858b7f1da6388c07187c109522fea2b5c1cd039e045c32a82b90fae17bc33a86811dde16ba066c34d000208841208419019908fe2c8823e819b0aec0d483450e621c8c39c86db0e6a1e4c0e681cf0d5e211444580cd0fda0194238c10b0f8903360e681cf022e195415c88970bde19d433d86810d2e16bc2a086110b9a174c44c831d065a1b7c333880310c6224c25480cd1ccd114e0e8812b069a0aec22983050e0e040c11e8f4100c21f143f784170fd9114e0e881cd039e045c15c86810bde08f432a86af02560aec00b84ff08fe0d7437d8c350d2e0d1c39a879308a6152c30b445390f23e3443d41d182560d3400081df0f620bfc0e8823d10ae121c42a841d0f5a38e442641d182560d3400081df05fe1ec411081d10481078e23c885483a31f2423d8855081a107c2c8823f109904ae00081df03a220fc0f187c902561f54168884b0476215c0bfc47b08462152095c1d10002077c0f181cd02fe11c461687c90256106442a417f8f9220fc0e78017039a00443f1807d00ca3df40bf8c3d182a09cc1388c4917fe114c1f58c4088e313e427f8471090a121c2b044718002077c42a84190f91078e00081df03a213e427f823d10ae078c3f1847102da1d0c71c87ac88e30734616807b082621320f1c1d10002077c11c884b107e0b4411e88570d32073409081e31aee30b4238856b082e21522b5c011002e11b404044719c5221420f1c239109608f442b869909f213fc0b6855d0f5a078c428810b0f8a3b4c03086470ff5078e27c84ff08e21d0a0e8c00103c608840e78017039a13fc00886af1cc62d8c158811b0f56040c2f787e1047a08e404d8d77185a02041c780210eae1fe42b587c51086))) (q (ReplayFast.packedGroup 6 0x2c9a185c32504810c2604d87c285cb025c29542578136205202dc05b1791094e556825307563cb2129c0ab155a0fdc1d283f4849704440bc4247888a0f32112c0b3003d088e2078e4a84371a0433b8632843314dc7d4421785ca17620f6c2e509b1078e172843683ab0b94214415585ca05520a6c2e50299074e17281d483a30b9474741c385ca38ea0b6c2e5169904e61728b3e82570b9412b411585ca165a088c2e51d71043e172858c820b0b9470040eb85ca045200fc2e5003d033617285068197321c64a409b820a0d3404d829501960a3478140cb81360a54082834d02220c0c09082ff05160c9c13482bb019600040e781c3039a03340758cf719b633b46398ceb0ad2144c26f81e30b6a0fac37286eb19de1bf43a687731e2e175c1f6863d0d1633cc220812b19e103ae082834d01360a5418182bb019603ac43a816d0e6a1c74087846b111d03ae075809b052a04141a6830302420bfc13482bb0196073c0e68139018e074439784dc83a3031c2da8001038607346918c831a6200ac12981670ad2144c077830b1a5a1b2c367874d0f160fac2eb8d290d161104695812b86b23c443708589066d03ae04d8295020a0d34181812105fe0c64193832904d20aec06581cd0ffe201c3db87fd1012074c0018697068e173c12586cb0e6a03ac37c8d231a6208542a18700819b0734066411181360a5408280cb039a182c09583270f62048407b8111019b033467c4111839a074c0888c831a62336c015851307da07442dd83eb1a5a34ac2208d288223168c088802d18e5074e0e781cd027104ae08280cb039e00740e680110256074c10b81ed19d9085e305801d039a00440f18cdb03db0a2c240810083c700740e680110b4600b40138c730ce22f920e9c0cb039a05de65283e51b2504ae06581cf039a07440958d331ae232946c980c707d62e646c18167088a3632095c60b0196073c0e6812b0273325c1f28d6e8257032c0e68111190634c41f583ed1a52111469641118062168a066c1d1039e07346998d71194a15dc6c9409b820a0d3415d80cb0136033417982f9107e044409581d10272212c07b87fb033e0d1439c86db02ee1a7430786df10aa2cb442941778ff6212c42d8177065e195c0ad8b6d10a504ae095809a82ef212c19783070af1044604d8105019a0be4179883f0196073c0e68d311ade09c41398cf71b2604d43138f58819b026c06680cb039a328c698802d039e35bc082860b0b4618a46c940cd839a073c08280cb0136033400e801107ca320c64b811118e604041968177193e04ac652865704e6211a088c0cb039a073c64b8c830136038c138812b022107460e781cd03a234cc1388d7083a3073c0e6827d0f4504e60e781cd1cf2336a095c6290209033613484750199026e082834d0196026c42c812b07ca04e4182893b04d20a2c0884139819607340e78c97190604143ef88f104e204e4639412b8136032c08281cd039e21646988d6f02561f7c4788271027233da095c34d060a24ec134828b025505b61eb8345113606a411e87d6813704141a680cb01360bfc13480cd85160a3409582230221026e08280cb01360334134828b051a04ac1f28111839e07346418c9718e60444652412b839e07346988d6f19ee364c088c0c709ba16d45c040cd820a0d340008221048207340e78305022e0ae433a86810b5e07340e78105069a0c1408b82b90bde0aec27c84ff0a82158424280cd0f961f4c0d68d4e819b04141a6830509f213fc2b08485019a1064438409b839a08f404d811103a204fc0824111847a07340e786af020a0d3415d80cb00020c141948327063207b40b68697068e1cd439886f90f261c242698111155a018410b8547111a11c43f7411191122dec44241058196073c0e681050222349c69881e3025608f411c809b1a5e169442b889b1cc60592095c105019607340888d2703c604ac0e982e305be086418f87e1107d08660e781cd0ba2212a0e9c017039a004447888590fae1f7c03e87f100ca303a095c105019607340888d2703c609a416c87e110b1044606581cd020a04ac0e9811103c70afc16682c511e20c7c43a412b820a032c0e6823d013604ac1068ca107ca363a0e9c0cb039e005c0e6801103a6398c03e8f7d0436082c1f28be483a704140658505039e13e40e6885903a608ec18f832510ae026c41f85ed0a8e35b413982d91b89074e00087c9020a216406582210a0a073c27c81cd1096090416f81a9068a1a5c6b58c991af2267c39a82230cda15fc3c9826904e635ec30885ed0a8205fe34f85ae820b032c0008221039e005c0e6801116c604140f181d302fe082c106822507ca325c5f28219194108960008221039e005c0e680111ade30bc6c7821984d601fc41f855b063e09020e9c0cb000208f411c885710960b4416e883f0fc60c9c5e087310e12134c243884f10aa38e40e9417f8196000411081cd0f9205fc425824105a20b7441f87e30432114c4268069181d05fe11d831f10ae05fc3ea4223907e0ca4193885b0ff6088c11e857b10ad088e04b87c883c7032c095c1cd0221041606581cd020a044664c83e51af1041608282bf05960b14088823d047221cc3f3848710e2107420588691c7221aa088c7c7063e1f2a082c1050172032c00b81cd002204446418ca3041608345f28ca100fe) (q (ReplayFast.packedGroup 6 0x1942316c0450c591956339867d0b5d14a632a897f05be264a12ec50d0a51096e12d825d05f90f2e715801307951cbe0de80c282a702040a985768127063c04981048e5b12ac25c89b68dbb12dc36e472b889e03c2394c33f020a007c0cc80db057117fe2ff863289ab055426a470f81461c3a393ca2705962a8a38ccc431b7a083c6a3470d8e1a1c62392c0450bd91c664b8847115511c3608487c4858f253c51082c714151c063e28966823f10a408f45d784aa175a373ca47096626e236ec4bd137100ce0198c708d072df434182d105b22622341c68311e11b1601c8b708d3735cc6a182031b611a1e103820d1a511a0e17182df12c50f6e1ed83df196919c638c8c88848b042c5c7406d9bf60912013c02700d919be33c86850b5d198e33a8b8281d7041407583028a5308242944289851229d232fcf4f06090076012801c8cab0b8c16e8ac08ca315c4328464f878e0f32326c33f019a16e421b811a8a5b0d5c296464b9f0e2612324ccb11b71190e5418e5b14ed18b62228178870f24fc4a282d512a50e161c2838709e62f2a122c24511e20b7c362462795ea2a9478f89d6856b16e415a46218b720ae20e5c813104a207c0e587f48c2f285431e8a4e8a33146428e8f3f1acd1856140828b01c116362c68c46862b192418a45738cf615ca180c28b060104b65688f0f025a1b4c3b287b313a115ce2b985b88c23193c71245fd989e17f46ad460f81d21b722fbc05b06b917d602c81f48bdb06c40bc45e38cf60c4c15c45bb8cc216ea13acd4d1a7609d466f445f88be06622edc2b70572176614083048857134421c842a8baf0bac73a45d1858e283a2e1c9bf144e255452a8efb149d170621381fa8b7b0aa420642a783820c0c153819883fb1b041cd81fc834f069c45245bb8cc610322dcc6050c0603322d1c4170b4516de2b8840c8b4710646e4459b8d4a13aa2cbc6210c5e10322c6c39d1b6507be306850d03dd117e22f83b68b13180431945818a7a2ce22bfcbb9080a23f208fc11f033114a602085290d0515e620f8a788aef04c409d8198879707541e5457582aa128a2b2c29516a50db628d803106d9157632b871a82b7056c66c4263886e098a29fc40713b9102e205855d080e14fa2aec40b151a107454543cb8ae20f2a2a1c23b05fd141e24080828a0b37341a44503967623ea277c33d0c9a1032272cc891a8e059c66f440b950a29fc2058a8282af12042b1415382ae054c00f44df867e045c0cc44a7894e137c4648a2f0df6281a26fc41d080e234437d8a36894f28c452588d3080a1bec51c43f9877a192c25383f8860f09bc183405980b201540cc44dd832237fc6fb85950715136613a8ba281a300dc06844c393ca17e2252c0b51c21127e0cf82d30ac90b261e383c50ae2128a122cdfb13f223c416489fa80b7091402d4219848a0862125c245049512461228bb6890f09143a840d1848a0342069c24501a504f6122813c890709142de4475848a2e22239c2450b8111661228faa88a709147264451848a30ea21ec2451c9110de12285c28223091408842ad848a0ab2214c2451c35109e1228e52881f0914316440d848a1a1a0ccc2450331036612285c101b1091612283df07ba2dca1fbc4270bee11621d9c0511d050e9611e867e86ff13f427b855e848b0dfc1228b5e86ff0f941228bbe868f1b9c35985e486730d34181433789ee1572184c02704021c92122c245088a1cf2183c297019d0bc611e808285cb0b9416b82d112fd0b964a382d314310b0e18a832e858314d42af429f8c622e7214ec8bf117212b445d429b88fa11fc18142579e0e0bfa123ca4f0ba62932122c3e107c62dca0e7c2b705720bac13241c58932127a0b4c2df0a8e05a20c1cb8d0f0d05ae6a0827d1a05056e63f827d192504062f185db0199007613d81250b75005e25b84b11521000604d87c3000220341938329063e0c643fa8825102a204c3b487390db60c3a008c1c50571000600880010576026c11d8257057a0b4c00e40018136004400d850300021f0c20c881f1d76130c1e482468003026c00880170476095c3e187f503520d1439c80011026056c18e881d05ca2092000c6db0352000404e809b0fea09a419c81cf039a0c1c0a3832f02022044357881b09ae061408182b9141a12a477b4101828e073c12280971dee0f8465540118002088404d830902020044408824102d6208418b8323104a161440987f50d1a18f41228147033a060a126c27d19f9060e000809d06720c34393872b0e521cb438e870d0d7609340c1866f0539093614d87708023004404d80010442208c14f82408203004404d81cf039a0aec0808b631045040604d810105822042080c09b0fba11ec17840118136004415d82c305b600760e781cd0499004600082210d72073c008801d191200446a581cf1a7609d45e683ed1a8e0fac2288d42803b09cc6cf83e5194d004600b80010442073c6d08d4d04e2342c120809b04d2073c00e81cd00220c8c0808e63062e2044122881282d70004110830a802f05ac00b809b08f20bc20b5c017013605ac35187b50ab60cdc23c881e802f026c134816b0a0a005c27c801b0a0613fc2f68347103e10643e143478cbe199472a8465087a11dc0c3818b06ba128c1e483f4866f1f0c20f881882d70c240b584030832221a187c19d097a) (ReplayFast.packedGroup 6 0x151c55f4033809e0c1418180330106030405f8f9318ba3e3c18c80d1064e036c3628039003e159c39484290cea057408f84bf1cc9047e18180eb0ead036e08280330106013c18280d106060c6406d86af091608f42b18523064e030405f8f9318ba3e3c25f815d03320aac1e68641078a139c21c87430b961f5a06dc033010608cc62e8a9d1eba3a1c37d80d989f6193a068c5d9009f18a40198083018202fc7c98c5d1f1e047c02780d102e60442027c033010611e408f82fd0c02030405f823d1f2631747c782bb00c218bc23480db0dbe0cb418e82a302ba013c0cc8081020600e461f87f903d611545a480d883d716ec33084390a7d036e0198083023e0bf430080c1017e3e4c62e8f8f01b600e43a9801f0e5210a4188826509ee3c7206dc4690c5e18c40198479023e0bf43008c3f01b60cbc0828469010611e430080bf18ba3e3c21c84d1085607ac141860481b70bf401980830466030405f823d0576018418d85ed0756013c06d82b902062fec254822303fa200c2b582988447020c11e806104461f7c3608f450b4a3d242fc87c50f590eae3d785c308a90a8e15181990622057214cc061127e27ec23889fe85071bec3eb867d0d69047e01982ed057618bc23c8469023d093e224844d0209047e04180c1017e3e4c08f8c5d064e0c640ae86df049d07ae04180530d8a07ac1ae81c50431093e041823d00c2093c7a2841108261c344d1424f847a3d1412785f9082e12dc57d424f8e1a263a046ce0d080a02343e2847102121c347588aaa84473c6c321403380660456314893a806700cc3ee4105849e041201bc41b1e7100ce1da803708fa00cc08a41d183a210641ff88fc83a31e9c47f411587620c0c33181d1052a09a41c7828118ae133c35f8439020b0a646e883e5197d02b62d787b51e0100de1da84770066090423e83030c261f2c0008037007201f408280ad00a2143c1b38114806f00cc23e80370652088a01bc241006e0c0a111c47d0d5a0eac01982411dae0c0c14a82690f960e3c1408319064e315c1e686bf099e2eec3fb847305521ff41114115822a08ba01bc6130f96000401b8e5f050604140568e9c806700cc3ee45c385461f8c0cc403388fa0c0c1408269100e01d411e83ab071e0aec0308329064e0ec41da880b0cb61bec3408f5b0572040c23b84390066315c14784cf0b4a1ff42e18dd08cb7030405f807900ea08f423b80610cb620243fd819890170ec423e828b050209a41c78303052a1afe62b82910fb6133c28d81db0dca04b6388812d019e1afa096cda309b2343a019c12d0066268a0e5c09b039520260aa87a48fbb11f4182465b80c2026c40a87dd0cb61f121e9c3d31bbd201e1d883cc900b105c2008a8a900725a43e28a7a90030a8c18881988fff1f6c0ed47fd9aa60f8c6be47fb82061fe671387c5091d1fce2088f808b030fd437d8595169515ce340857283972ed40e540db8b023a1c7ae8e450819035e06b80da8fe3208c3ee82e110290af64a082bd128917b60a885ec8fc70c440ba832e8f671ecc3f145ed898e17b23f7c9fd05b6251a3f6c2d7132d1fae2db83c28fd323c43f489fd0a8e2a123f4c54b1f4d1ee62db83c8857f0b5c16882bf12d918ce34e86328b6f15bc2db44059ede3bcc4cc840513451ede3db841b080223a23dbc8ef08062a323a7c74f0832105c4694217842e086a34ac3911a2d1a0e54a83ff15190b963db82e50f7229da0f5c1eb1e4e166434a43878d060e1c3f482e11dcd1fa646d8a2487a30f941e88cc68b871b742e147db806a1f6a3f3c4b913b51f9620983fd14711ece2a587b315a91f8e3d98a228fab0b7416289748c0b3c04320840c8ba3174439341658c0a3a1a091c12312a21f54511412382ca048a3f0c4fb09ea157a06ac0d515b11f7e55f85f915e500ce49b89ab130d00be01780328fb700b40188c788fb31a0433e853f8b9605b2296c5690a590cde27e8336811b02344eb853f13cd088e72788411c9e088c59e47d782da0e2a3eac2e114a11f4e2948f828f6715242a28a24825b1f140968ad68c27003c72b43318a8e272a0e8ce5f0f9600dc03e81d10662013a277c6a309dd073e08b81ce8b8f1a5c30942618b8e09820d0c1a10f650fe62ca83f88f1f0eb43c7442783ba109a3e8c02516b913c616684f0825739dc09547cf85c6240a3e5c00d15410bbe17782928f930adc31885da8c1f066c3074729809e1ca23e3c7c3130a29e416b8a208f871f0c16982d1129d1f0e4b382dd14011ee616e89648e2f2d0438b80ce8c97192c3dc42b5856a073415847c187860f1427d87bf802638aa3dec2df05ba25723ddc2df05ba266a325c64b05ba0b8c56947b994422934170894e8e431c846a147b785ca27f20e8ce7703a10f6e1ed87b707c632ba06dc0db03311ede1ed8dae8e4f1c9c4c545d18ba22552313c62715791eb64d3898512f618f4284c6910a1105be755816e83a7074c20745e1834a1782130c31304c11e9604883c48f47016471547a1953a0eda3c5c2d105be23c23c3c10b1d211d8601f8761040a07fc5974153867a054a3b2cc2903fe305a3b0c03f166608045c247578916181c5d8462d836218b23a8ce7d03b5043e782810e884f00fc213410f950e043a334ca9d0a6619a41ae4743843217da39ec4c7078919462d787b517bd11ce2068473038a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7427c84f509e608f403b807308d611ec2bb8f2709aa1b62253c23d0172129a131c2631f29172e0da848d1e82050622681408a17142c6b185131ac9142e288850d0a16359a2e1c9c509722a622dcc8050d050f661ec8cd08aa3276425e8afa87b3379c1ec8ddc8a9f1fcc7c8448d88fe04fc22cc47b036a0eee11e8e370db103463d980d086cb28c42bd8a3484c7357c0ff8d8883d31b4c3ac8e7f0be2116a0d3c551034d03362a880cd034623fa0efca4b0af6293a0aec19501c20892049c47d08fe024c11d830481d723dc0ef88d0819b15440d38984816b0f745f94093819a1564194854108fa11fc11d85dd060611dc15d80010f4e0a040e080930bde16e42b9810509a20ef42e14093863215642aa833f046a08ec23f80b5087a1d740ea815d01250336140845904c607a4291847d08fe08ec2ee830304d2000401e8def06521e9c3318655076e0a3c08283cd0b3a03341dd85db078203aa131c47d08fe08ec2ee81d90b3a0eda0eccf5907ca07920d5ccf707d631ca066c5a1071e10e41dd85cb091a0334292854f0eea1de43bd874d0e7e1bbc1b281d9138d02d61d48eb31c2202d40ca8e830f91069e0d581a684bf097c13142c9859212822e1c1d10b863b6a3e2ccd117de083c647467f914224ba00bc0170cfd1eee45d84b7117d1e9e19183270609005e00b84ab15251b7636e87a7137d0fd61fa89e513d612c44f047a18f42247c25889268f5f3b244f784b916311eb625b84bd13851e9e25c8a4e8f4312dc255892088bf117c632820d18390df61be87d68f230edc54e80b08f173b7c49a40718d86001403843cb98720f2a36ccf8b0db10fd625c83f487a30f841e84435898e10d2316c4a902091746000823d10fd0f2e226862c839b07341e544ad953e3dca07dc5d113d227bc25689e281f30b8c07c40f581f603d400f45d18ba212ec2578b128ecb106479a460389fa180c08d47638f4230b23adc93d13ee0b844f844eb83561d8a166c2df059a23ca1fac4bd0ec90fce1f983f50cee13aa2eec5dd06051b1e5f18be104fa2fd226ac19109aa0fd2360c9131152079c47e417d8d820e840be4695978a1d6a1cdc39b0d2907a636381e91ab214346aa472788260ff420a8916867b1c9c20b84191255097e19e825e82bb057471544eb831613aa3b2c4b3162117462e88b188eb737d420d841712151d5e25e8b168db31b6420b8e2c8b47256403289f4806f168c01b475398da08046c84743841e080c618472d88f211dc2b141df83be2372394c9ad097624e201bc037122a10046e4419781920d640cb4727924e106c58b409381260ae2213c4270819089605782248e1b276420b89d68dcf035c24142ff8e5a1b9a008c01105fd167e69f8d250412304a213c4270b3d065e04381968dd3104c20a88d28dc7232420d8a308d8f07a428d85111ba91b163ad845a8d7f3b8c52946b592de019447a467f802e2a62337cc231aca08246994661871e181609f85e79c8200ca2eec2eb05d200ca08fc11f104d17665f1821119210de63dd8ac905c60de22bcce4718a20fb45f5445f841608446af4429877a16e2058c0b108f610a222cc449020910a6214823d19721764188c605062110a623f80b0880b12fc27540b1816211e42028cb901621a9c214845f04761e5470f845888bf08ec3e94459871e19543da866f08b22e82214c1050cde1a9c274845e880b10a423c80b0857f101415f4429816208ec23b878d08ca16ac1e6810519722d2c27484bf0f2a0f241e1833f011e10a2239c387197110de2bc88e4816302c461685dd0d4608f43da84e6858f1a8c11e800109de11d2058c5dd0ab6155c2a986a3047a00042d58625046a0b1c19f80b1173e10dc0ca8d010fae19fa049c1951efe024a142c285000d0b1e11d82c7053232e2163c23b0bba16ac11e80010c3a13bc1948661197211cc11d8cb90ec20b1c1938f0f0dba08f472d86e30bce231a330c5dd0aae08f400085530b561a8c30e840d03aa0ca4193804e8cb70fac6264613811e0f22302c41508222342281c5031579117e3318105079a1ed43f586050936184c047845e8c530d6406487d0886b10d460146138b5e0edc02d86c68bef0c9c1c345dd847608f465c85dd0c95179e5328a108bbb176420c82be8bb33df41ee8e350ec9174625a8b0e8b8715446a7459d846a2a722b5c5dd0bce033229fc39f1189143e624827d17fd101620282dd0f9d101645282df115d0de63dd89808547101450c89fd05aa28ca14cc29905460de20accf9b02b113de5268a2105aa2802273c8cb0f2223420aec01502b911ce39387d50ba102a60de80a8885310a41c5442b8dd22352214c5330bed10163c58ac105b229da1d5cbe9196e083c644435b871602cc74142cb8b3a0b2a188c8c9083228ba165c0b5045d0afe45188d505c2231a0aec01302ba016215ec5b905650aae4c8854713250a8e3f682bc85330afc14c8963058a258214cc2dd059629ca141c1ff17f1046608c8b9e84473a0c00a835a83fb12d448f41eb83d62df44c982d912c907ae3f78a3282e7035c132411f8836105c476408d9e620d2474c8b14809f1344082403380660cfc17e83030d0a0a2c1938329009e036c36286fb047a0aec03083b108d211e404640db800e0f7c078404f8d0a19e41a0808304820ed42d74033809e24ec01940d19582) (q (ReplayFast.packedGroup 6 0xdb478a80710dd9001678a8005004d0e161d1838489831a8426041a780aa16c2017c363005d033606684e3034d180e081808289d7040c3a441ad835a138c787804f09d502366f6808c8447088c53e41598a6605622f8c41b08062b82260c64509810ffe0d08e8b155d04e609c841707fe277a2e1c19b033a067c45245bd809e0bf22c1c44509b514fe11e80750db1101e29f8583080e28da2c1c23d149514fe11e841d0edd127e0d28f85093d135e4c788a70846264203bc0771aa912ee13e8dd4828306bc0a041e38866078a213c4271a410dce0278372884f0f946404379807201fa1b0c2090a7d0cd619a84bd096e275a19ac7e715ed0cae05d825c85f712fc245422f8322062c0bc405781420b2c02b822e83fb12ec0fe429f807e077419f833b0b7a113414f80b08567013c17d414d895612c4527411d8d0e1a6a06ac04f0609028e027823d0c96105c0914075809e170c03a83b1197101e662b820d051d01d611c8075047a013c23e8123017e035430e83870f2a0aec11985f11d0e13cc1be840106f101d6027807900ea02fc060847d056618741c3823d02461e5408882bb01462514195894b0c0e386408e812b048606643cd8143029a2534496863f1ce63b54186432b8466013c23e80a312a617cc26b823d02461a4c4a280bf01aa077430e83870f2a0aec2f8875b1d0e13cc1be89490c4a134c1958709125a1cc473940a3809e01e403a80bf08fa0354159833503ba18741c3823d02461e5408882bb0b06289434982330be21d6c74384f309f614f41be8a1b0146134c385875908ce28742f9810b1dd21c3c21286350c7a18fc2138a27143e0cac3508155010a26c432584a906c1160e0d282e1047a013c23e81230d3202fc06a81dd0c3a0e1c3ca82bb046617c43ad8e8709e60df451d84d30e121cc41a542b3809e160c1598a1714220b844a14583809e05ec159c04f06320e1a06ac04f08fa0e1c18c862b01aa05ee0bd82dd05c62ac20bdc97d05be25da06ac62b0576013c23e87950c06387c11e8123066a0354349854705c60b7c5628021130618f42f9817b0ed61e042bd85a882f70b7c17185830b0a0de4165895681ab18ac301847d009e0354119823d009e11f4091817b14b216141c382b3077212f431642b38576013c3ca8e1f159e135c11e81230d1a0e1c3cf87231dfa17bc15982431dda18b619389d282f7013c31e823d08fa048c346862b05761e5470f82dd0f7a26742c284d70c5a1e7c3d487231dfa1cec2f7834b056605ec749462d809e11f431582dd0c060e1c31683270e5211dc325462d847a013c23e83b9024518ae027847d070e0c64301862b14aa285c1198a25047a013c091868d12a606941a5873105761e5470f8a4309ae0e1c3ad85851dfa17bc15982430a760c9c4de462b8576013c23e8795070e180c70f823d024618ac50e8a2709ae17cc11983190eb628442c2857b0c7a1a4c77e87810f3e16a430686588c5708f4027847d02461a4c15d87950c06387c170894b09ae17cc312c04f12aa0e1c11e812304660c643ad89430b0a3bf43988e73064e24b230ec09b0fe1180e027847d06520e1a2f8c2590c05131626289328a233b6c0e882df09cd0d1e3188f24825f14441a3812e8bd3180431945818b0232b2040c2ed009501fe03f804f010116f6081896a8007059c001458187ca36aa008c6750d520042160c5210581098e7ca8f9704c5024e11e80928ae706942f982e116690eb60858f70820708f408183ad0f1e11a42b144e1902e3602262c04f047a123c16e8e2682e308e43ca411186760cfc3ca4103847a0ed43f085630c4a013c61c81930182303462e80bf197218b462b8105079a0a445a583c9078e0e2c34284e1020611e42628279009e30e41da8f9318ba05c406081110ffe1bac3b98239047a158c30580610bda3c347a285bd1cb60c642c08572898b08f41da85630c561874312804f18ba02fc2f4838b1e5a1a145a484c50f7117a60278c39047a0ed43f08c5d0c9d17761a680328b030b742c0402f8fb600ba2e5c04f0b8708e401945bd9cb61f0c3804581926a269c29d897a8ae7293c50a89b90a772d9c3b445378bd21b7a28cc6910cb913e609f803289ab003c00a807e894f11e423d830282bb06440ae403b98c200ec5f7448d83ce290222fc549163511662b982b8885314841b743f18a6e0fc21c6cabf13b22bc42958afa870b11941c2435d804a097212bc4290ae5059615881651ce9086610c835c83971abc775838c836b36b40ff85fc82d705ac6d58d6704e234820c9c5191c65024604883c68307117c38c4131845a16f2027c04f030604c40ba8104826311640da804f01ee02fc098818301b606620a9c32704ad04e679189e680f712e438640738f5a170a027c459017e1164027807300f637e40c180db0aed013e23d804e80ef07fc6bf404f8472063c03b8045032606440c1823d06320ca402781cb027101de240804500f601dc0398191091a060c2358153197204141e6806d098a1e9429d858082a70cbc0a9809b0f56209440f8823101a1fd4036866a8937126c3d2422f814208bc1658f1887cf129c6608cd707ce3342253c4a71ba60fa46f344a787da0fac6e7445988fe11620a0c0f7028211145fd41838b9602fc03d8f1d09e630e4246846b08f6135479386850306129a26ac5cb00f6) (ReplayFast.packedGroup 6 0x2b7c39a80e70da61d643c98e7f08b63b2c2a3806e8043106c55f8a5f15f2264457489d906663c241708349013a042c04b87350e7202f401a87590f26008422d8ecb02c604bc647433b882a104c13a41b388ee160c23c847b08ca1c9c2f88905080209d20adc445001611340d984dd07e611dc23d832702b60f2c39280390ace047401f415b888a002c1f9844d08960f443db815b07c60f441e9815a821b104c1fe8aff160e2664584810d158d0a661c385e9053100b60168dba8447114c0b9414d829a088c524432185ce0c4c19d411186a61ab2016cd090642371a005c44500161134016843b070a112c088836d0722335c5f9820f0b850e461f1802c86db0f8c649402d88760e141d1844b19a635846f48de30b6611340058d1d1bce09f4064802d08ae10b43aa86ef0e961a3c63384751b7d00b606483591ac200b4050850f1b1630ac633804106da1b945a78d98870b0e8c225844d088a002c1c88385031a14cc34a87b50d463ecc2a9848b024216c41f283e117de31f466a8c8f074217722a9cdef08ae0f3e1f283e1191e0f3c63e453387460e140058445022208f42a7874508570f846154385874611941c2842b01561cbc287cf1d09e63c9a215c3a308ca002c215858300ae0902215c79907090e46222843b0721002e1d185210a6610a42b0800b08d23c4a1c8c3e507c2332a166cc63181631bc0188c66858b10ac16682c4868310ec6f242c591aa240c16288f8836b16fc0da43219b7e00c46a541f798ee07dc682844507c6341a0fbc3df18ed05be1168f5c82b312f40b7876882830504142850e828330545fe8bf6824f2b144aa82e1144d046615d8119024e0c843ca81591c3e13ac05883af0281056608c812706421674078823d099a1442093c11904760e1a08dc3af016104662d585ad047a000415d85530aae049c2778327046a046c0fb85ab047a000427785ad068204640ac411b857608ec11a811b0531049e300823b064e0a6205ec06503361cd439c86d30d92008405e8126836b35ac1018d9c80ef17f403b820d072206d22eec50d041e009a2e8c1a91669088e25b8a4683ef07dc111864c896b0d341408788828313340a0848a853b112c2228de8806300c425a41fd83fa0a722e1cc9318fe33646f784b5199907f60fe8921095e249a25ac36d0dda1b3c372874d04fa1c6c70784b51c2917063dd84b9097a249a142c27705090cfe223844b020907ee225866502090616157853d03f6005419f4021804206122ddc0210d7916de01087708b2f105c2e8413182620c0a1e7ccd504fa03242d983cf085903b613b812501d91386191824084c7098c270457f86ae31522bbc99505ba2b0a180c797045a0c022b6c6551c390e4e30683930ad9147633e86410de9121e2438076874b0ea41d780f1076a02c21bbc45b004a01ba02cc059074901be1bb804300dd09d64868929115a246c0f38900849b09d412684270a0709c42c0424d84e6093227cc2a104c1131623d818c836b06d46c3407780ee1a6a131c3df07ba328a08ec475098a13e4103826300ef047403b44f9898a11d434d821d04c711141f08262898b11d42434207840e07fc1068d8e892311fc26a44878c7a121c24883eb040f358c1038d30892332441038c82890f07fc1068ca107d6363a241c079197111d609f85dc800f001c7604219800e0862229c007100104c6003813088a3001c3d14443800e1b9a0b9c00702e510f600387b881af001c06b440f800e16da206c0070fd5074e00381d287ab001c2dd42a7800e0a9a1d3c0070aed0e9600385c0873f001c2cb4361800e17d202cc00700b1016e003805a8497001c125435b800e12421a0c007090d034e00380d2827b001c09e433f800e120a19dc00708e90cae00384528613001c2284307800e10f2180c007081d0b9e003840c8333001c0cc42c7800e1a7c3228450853f0a7c2bf8502853f140c20f8bb8850b09e4213426b834a18620f7c23d0989075e6fb837481a303443d98a18831b0e9436c4159800e16ac16341359bd63c32088c039074d03c62c88ed706b5036e2c881591641022e16d8d1e807f1f947a9403585ce2d52011c0230b4a0caa013c27d004d001e01a8445000d00d601a8bd507c62dba01ac3e507c22d92001c125000500a62e188b50cfd001e19d803509f200fc014818d000d00fe01a8029067603c406d8b22806b0a1401f804f006a1a1433c85af0d6d00fe01a833f0676075c0884029800e00a401a803f067e0cec221813501161cac5a880f116d62dd45ab839f04e607bc1848bab16b204843058300826b001c01a8b37026a193a0ebc3d5053104d61b0803e81b704d40194035800e197428e803501b60a7c33583410ec2075c372871104d60fac3a3803f0e562dd45ab8b59060e10fc5b0434186820cec08182408cd70cfc14587b1009e1ada135c00701b6197414f851d006a19ac0eb86e50e221d1c01f8ba7175e0a5c13580cf087e2f3a335c03f04021adc0818b44853f0a7c06d465d800e2d44327c3eb1729001609280048c7f040c34d863d87be19c2319c23d009e2542316c6bf146918ae032898e8c4b067c58e407d80ea01f230ec8c9080628a22e2c5c5116d0cae1d0832a866326bc19889c88c0f0f9463a43a780a60e9c03f45b187ca11141f08cd0879f145c1e74071811e08941e340278062))) (q (ReplayFast.packedGroup 6 0x71602788ff08fe105455e41c388be2bf20ddc4bd1d5a316a0d9c57917de196c63341959d8e3a220c2c28b051a11520b4c675030900be2798168805700bc015408589fe0212010c6990041008e2ef8022831f07ec1444187834a2e1a046c343011905fe103821c82e70b4c24f4165822e05920b4c4fd06f9058e12a82b082b7097c1578320827309bc13d8cdc825f109c2c0826d049903d63e98413024503ae18880ab847a153a03dc23d0a0d016e11e80ae800f138c097823d000e104403d4007825e08f402d84e3031a02ac07584a902a205a41df80070df619f421a813880b7138c7a88596800f03ac271818d095204bc0558169077e0544003805b0c8a0fec21a846109fe04e202dc4e3031a12a4075812f015605a40d8815100b60efc11e815b1ea203d20adc4a909c60634075812f015605a40ad816282d31bd433e8e7a82c706c40a8805b031a0efc07ac0f50bd9056e25b8882827306c41258646825f03ac271818d09521a5409780af8c8a164475f8e1d077a00042b582c7015d04be20c84b708222442094c1510b220e0c2188c07094219ec33983bf08c603d41c081d50a3e002c0e240eb8822106420b84ab121208f457840e7831206540b940df869a32da066c0df14a203342098a32819b033423b8a4c81bf08f446a80cd149a105423b8a32819b033420c88d4819b08f420b8a50817b25444a98545128d02ee7b682aa817301ac45640b384b60c52057c10f02fd029e0c686fb0d2902760d481a3130d026e3528588810b13cc27d81f3057901f637d853e80571f6c645802b19c101ce2c9858f0b221efc780406f87ba310202fc53f180900ee03e807e806b06b45d989ce80471a7436f40218d2e1a4458d401f8b6a031c296401b8876111400d823d002e003c0c6846508f611e42c18e9b0d4e061c00f8021082a0ff436089188043063475d87d3047a020c014861d0042008c4828909121e241c4538697163a17cc0858493046a2362011c40313aa2b744c68097096601945f740219576100c47d401f8592128c006867d085216ba007c01700361114226843b0896002c2c88cff1dae0e2c0c880b3003e0fe421984a30ce61ed40c884a30cf60214778818b02f2065411e80010016150461c84291d06070c0078bb1039e08ec01085c1082a0cd2010c03b062200840118411072e03ac6c24023921e244448588fb06be22da010c0690832189a00fc00b003616441c58b21002e184c27d84f50ae2007c0698560803f112c00b801b00162c842c8838b0c2613d478e836f088a10ec0c8844d031605e467f85711c3a0fd401d84fb047a069c3668310802f006c11e8001088a113421d844b00160ec41d7847706d211f423f80171c222c842528eb30322062c0ca80af044a05e400f86130ca213ec2b686630d520fd401186150609007e759823d000219542ba40178016112c21d844500360ec41d7847708fa11fc1b480171de208f476d8001046a08ec2b686550eda033428881d11806128c2ba8b1d031e064439c873100be1b6c38481dd09a6007c2fc84190b81007e58289dd122a0c3c55b401788fa006c11e84770896113422283b1075e11fc2b682350476139c28880170f4e0fd461587c50f82007a00bc18307560fd43d083270176050400b401f87a20f4a00dc00b0036008434a844b089a11141d883af08fa11fc3a78ed1006e3b5c00f803505b20b8c08f832706521e2c25e833c806b00dc76b806f061600d2037ced709c100d62e08241069a0c7c1d580730176050200fc241069a060a00dc021088a113421d844b0016013c01a83b1075e0da41b3847d1e820114392801b0df6123c09c819b00de0aec6f78933013608e4713829b060a023439a87310f261c24119861505020ca400f81dd013a396c05c86991606151c05340b99602134c53540a79bce3b2c1e78de0813b066c3d7809d172e19b41f08168813b3bec3ab401f814e30ac22c8621003e0f041fa406f84721c9409c81ef126607dc0c181670755006e222844d006a0ec402283af004210ec005867d0946006c796806f04721c9409c804f091e07bc49981f701d216e40c1832907e901be0108445089a00d41d8800b00363cb41d7843b069a24cc15d80450cfa128c392847d009e389c182832907ea130c1ec87c51536151c5808b0d162e0f9406f401b888a10ec01a83b1008a19f425186770d0211343928f4108fa0d9c1d780210896002c206856f087a3b5c71b8599003606ec0f687d900de035412c829a80df004c33e86770d02013c33383f5004738ac15b87951b8236fc65a8dbd1886008c6ba4035847200840c6800b0df616543408f2d009e111421d8035087611140058021031a3cb437d86810cee19f403785990b2a3b5c225821b013a0114251854f0792004c715842b1eb10276027803280df30e42148045001a128c21e403589162ec47bd8f4118ba0f22010c4450016119423d84790b0611dc0ad80211cca3ad434486770df63d3405c810d006a2afc5708af913222ba42a88eaf05c20d242b9810b0be638bc36881290e620184012825d0e1202a42698a5e806b10045728adb131a2aec57184bd0ed2042c2f9819b05c21cd471786d102522e5c3ac83768043056c23b858308f211ec2328445001600a40d983ef1dae0cec0108275116e243c453890711f61a4c08582e10692) (q (ReplayFast.packedGroup 6 0x23ec0e88abd053e058c1948327031e2b0a0e7c1d10fa6013c0e781e908322bd20f4c1d103c70b7c07541df946a14ec4d94163822e175c38f81630cc6028407841d188f61f4a0e7c8c905be243a0ddc01b0161066e2328aec825f04bc26b419188f20632094c51b0251063e1ff89cc800f001c72d4033809e00cc556418b89fa14d421741878a8a1524066417f867e064a0b8c04f1ca1059e3798b4282bf14842b0414783aa15d20a2c5bd1e820ae209dc34d05020a843cb82fd14fa14e45e882b28273021c0a28c4a821b1a8c09c87b48213051c09d40b982120eaa01dc0b90049004e0868994801b004c006803a82bb145c3a841578352067c45e41519696184c09e41138da61d643c9804380ee39fc02181128277025c0dd41138d220ccc765845b0ae617cc28685e50a4e173c3ba86b30d621b8431b87770b0e16da088c62f022104364bf853b12f1014e029821881c311ec26840d982260382057c6a90f6901f627583b502ad009603e80250e9d01f601288d3082a11dc5184025815e0d0c012847908ee01f2012ca4b004a396a057c239144501f60668a3108ca02ba03bc1a50d8a2c72015c05f071e2e84041847b0056017c03b82411dae2f72015c38f1742017c7408dad00ee01f42c8879917a200ac06c82c480572e841c7805f010604ec03e8ed70b220e2c0c886631d023a24228852509e639d42fe8137005636b45e885a1031e2eb428a848307260a3a03ecba1071e017c041813b00fa0cac1d38235016d036620f84ac80ef04346d6823b0bfa2e841c7805f010604dc06c827709aa0aec118815100ee05bc0798eff055e1a5418f86ab0641054618f8a030842230a086c661174103661cd8d0d072a344203ec10509360f3202fcba1071e08f42e580d900be2e842e580d908f208e403e40d9809e2e841c78f8f0df616542cc821701b101f603e804f047a119475a810c81b308e45d0804f047a36b409180d91b5a01dc0668545051d03661c7804f18ba05bc37d823301b23a1a03ecdad00fa013c0b8407d809e0e3c2458ba11c3e05bc03e414d953a03c209cc23d0002187c277412f825e107c21089a2825f22b420e88aa81e7059477f40519ace0a440978379029a109c0288d9300a6376c0268cd90272048409f83a71b8e07fc14280f3053a30e40b3812916b60d02079cdc7050a07fc21381931bae0d5407986e51bca1bc45a98295052e16042e482ef1c4104e6028813908ea13ac0bf413999b20534213812f02a2375c14e81670272371c142843b1bca2684301812882a30d8c148414d889237a42268dd707d2336209cc5e7025f33641ef83b11bad04a628b8c44824f153c556803e821f2be41708abe82131764106820b17e102d605a8bea81fb0b8408482490b8e09ac167835d16a902ae15082610601023601e815c80cf093409782790271016e3a9866e804b016c196805b06460092017c2db01990096254805b004a023425b8067029a1d3c51088d10352054400084e706220f84094823f147e00bc2aa855903c500be23f894f14421a440a880ab01fa0d9c0c5802f03c502ae0668a21129e192c0c381e90e69019e046802500b611ec23c810f024e02ac2328327019a251450e88c703461a2c4fd85d301ba11dc0338f9c815711e423d832702be02ac20d88a2815711e40af857b08ca11e406685e108ee1fa4055415f819a234c50184651e6e2902093c47908f617da087c4cd00b50236012805b0952235c087808d1d76294a046c4210119043e01288d70832293a012c23d004a043c527841714a5043e012814d00b612a425b823d0a9e0c8c11e8a4b0d1a013c4a781df0362288423e80fd82a203340c387350e661d643bf82071de2185c32c8247140203f40bc4025847a11dc0128a53082628d2012c05b08f2033423b8239009e08f40af84b1021e02f406882e108ca061c39a86d30eb21e4c0938365145628c42f0810b0be609147748e0316aa009470a8b8b1c1d049e0c387350eb2151452082450732116a087c479019a11dc11c804f047a119408780ab128e104c31940ab815628ac2098a40821f08f450c8413144502ae2f986d080b7016c36e80ab047a11dc08784bd1376104c4d9410f80b61b7405584770472013c11e89bf12aa289c0cd81cf08f203342f981270c5a353a055c05b0dba12a405584db136211ec496847903a2033423b81e7136502ae02d86dd095212f40558a0509b6043c23d8954821f289c0e786d703f502ae18f805b097a1b7423d81cf12aa289c46b8479019a0914033808d88ee28d202dc05b03da0c9425481ef05fe02341948a2111a2191440f84a90046033427b874f0d3e043c70e82e70b9a17bc2e8408d8472013c4a7819b015601d402780230c960334510894f047a191404687350eb2081c02284a2840f10942188ee9147d016e2548b9100b502be11e8633091a288a02dc325095207bc259847700b61b8c0f78477095212cc374805b840e016c4638a19081202bc50d405b840e11ec02d88a308ca11ec4a58479019a17cc1948387098217342e8405b840e119423c80cd00b623340f388c880b7105402d861c840f28b4467847b129a019c26d847908ca287c0668245147907ee23c80cc83df07b44dc8eb508ee26cc20a88b083db12e40f7823d03d907be20b89ba83db106445841d188ca26d20e7c4651489) (ReplayFast.packedGroup 6 0x8f405f89328017004c011805305023d040e580130046148c0298f4105020ae40058077047a02fc012804b020a095c268402380a6004c00580451e82013c1a687b1065e035438380b30466008c0508523153a178c045816d073d022e11980a1153a02fc03b847d0115008e009834d01aa11340118233027611f403ac0bf00e9008e0098053069a035402787b10c02002c0228f4100ee0ae416187450cfa1bec23e8053047a008c0be840a8017028c2ef80a308fa01dc06b80a9169208f400580a681af0414054c0a3002618c422280a30026013c19487b10c020f54119823d01420fc41e6400f80261bec22e800f0309028e009832906e50286029802b076e008e11e802280ef01dc04fc01b0209008e011800680ef014c556872f014a12fc1e2803380360f32011c0230af602a2011c0330142027c01180130576013c4ca80a308f22bf425f84651cca2bb433b80768153008c23c84010142008c00982bb00a6013c55680a9131a2b8c52d81a51eea151c51440778df60dc403b4033813e00cc051857b0142004c15d804f0802263456e81a5096218ec28440a388022b92019c013004608e401940a18046004c11c840100662aea04fceb5004706340298647082e004c15d804f04723c3c55e8f310e621c8c39c86db13ae263c04f826901d20dcc17e86010146008c2ef8aef063a2db455984690952052c5a482430df602840a240a380a6105c009804f0472027c13483730c8e275c4c780e9046629742c28a2f05763c3c55e8f310e6e1e0c39887090e721b6c34c8af708d22b9c0858159066a0f940b98ecd0b5206041048228813f105c029864700260aec02782391e1e2af479887330efe275c541832906322bdc25e83b91565026604c82050416336a04cc28317ed022e11e84071eed012e20b881e802708e4009804b0036014c11e804f0826022c20889a3071e03ac0358c4107ba1632025c23d009e08e40098413011610444d1838f00963d1204bcd4304fa36d2009c01300f1025602986468027004c23e808b0145012e16e854e802701e40298f410116013c3e9817105ca012c2be8243064e0ca4009809505ba063a04acabd139a2b0c5de8aae8117022c029872f034e13ec11c8479009e02541c3877d0c910256045823300a61cbc0d381bd008a0d8427d84f31e820ad429e8055014a04ac143801b0079022e045847700e9022e029823d0e5a30b2041c28109f1018e029808280bf024c2454043957a106447d403f85a20b54066400998fa32d40928bee800f025401f800700122afc021804f1322009416e805e8087014c00481b1077500fe34a800980122bec265800915f61a84732890d08f22be401f89d901162afc004847b039e189439a87930eb21b4c3988991033e001c57881491e120ccc2328ae9021615cc36b80771cfe0fdc76585bb00c6027c2a6400981162afc01f800903a100fe0458abf08f626440038af1020e2bec31d847915f212c41938a850ba636da003c03f08f2025455f803f000e2bec08389d90d4202644c8846515d22be436b85371509001e04c803f08ca2ba4003809708f2010c1918abe80870d0c0214097812e026623d803e812f025455f80091321025601f808b88f206fa021caf90d1626440d1887d11022afc0e78fa3048a1cd439d8065022500fe003841915e5001e4868239157e001c57d8eb5007d001e486804f1322002400383271509001e02789910d223b7439a8793000e119423c8ae901162be201fc239157e001e0038af280130694348834b0e721d9c4ec80d713b2002429583430ca60e340d2869106961cc439187350f261c743ac86d30e7621f44408465097e2ba423c8af9021e091402186d71dd2019421280fd1de21c5c7768ab4801303d40d286910ca60d2c399877f0e621c2439c86db13b221f444083e50aa2025c04a80990a323be44868639156a014c1198aad14be2b8401f822709a6078410f83190e0a2a14072800881eb0694348834b0e721d9c4ec80d783422bca05fc05303b1026e0298017076d01d6029823d024d017e65e87de80a7040c03a80530b96006c05f809b00be035c35285fe81af006c081809b00be013c03a8e410b9608f407a811d0183104c012409b809e040c03a80530b96390405f80790fa6026c72840bf8036172c06b4079803632e2009c0131261014e225810302de01e40b78075009e3e3c0068e41018202fc2258103047a03d4075803f0c36188c2cd846f0a3a094c1ad8053081e1664015810105c905be22585cb197104763a2863e81eb01d4027823d01e9035e03a8103047a32e41478c57041a153a036c8b70846276200cc01903da08f40b7818d0b223e7c01c8cb88033047400c848900f5006618d811d064e08f400c823501e63a1c27e849104c9006600c811d064e08f411b806d022e3a240ca867509aa0ed47424019823a06bc193823d03de045c7318e89032a19d426a80d700320ed43da41ef847601b20b7c47f023b0bc419383b10476047411f8472823b0bc40f6823d09ce08ec1da83b1064e04745e88472823b05bc08e41ed88ee08f475241e9875e024a08cc47b0231077e11a83b2837f06fc0ef832515f5077e57881df064627620efcaf903be0c7c54241df8c1e074623d8990837f06fc3558404839f058c790418f83be284a0b1c2a30fa608f450482bb039e)))) (q (q (ReplayFast.packedGroup 6 0x158a070c00d0abd03660068102816f003435640b3801a03f2058c00d157102be006895a815b00344d44093801a268a047c00d14cd0206006808080ef003403b408d801a2b5203fc00d15a101ce0068a6e808b00340224023801a008a038c00d1615017e0068a6a80b700344c34059801a2b32026c00d13d9010e0068ad6807300345384033801a047a00cc00d02b100563158094802319bc3a1805a801b00cc006805f007200440dd859d002a03c40064015803600343da8011001a017c01c80b10b3a1a8c354802b02c632e2008c01b001a00443cc805f007203ac14780b5041e315a008c00d0b22017c00a823b00220064076812d05f20cba00cc01b0b5a00541278105001a017c3a0878d00722d2c0a8813d0932125c046830706120a9430440158476150415d800d00be00e42c88235029a18c418282690f4e0a0401480150bde14c40af80b504c6315c1008043019a1054026400b8166002a00ac3390cbe176c3348b28801b00640068015051a024a026cd4f01a900660c686a70032003400a82810476013417680590cc616bc20680730d5e176c0c482fb1d3501660068015009a0bb40c6801b0f1a0f0c25f8104809b0064006819106710066006801505160a0411a8329064e0be400c818d0d4e06e42fd813301c2126c24b819901b2023c05b80710f1a02b200cc23b002a0034175829a801b006c00c847f00b200341e384fb03da013411a8e87090e052202cc04d016201cc093401980720064026c04d015e00e40dd404d83be005402c8559075e013202cc18d067e006c00a824f05260164274810480b31a9c74d816109360c1c1578058802b03a403f8039021e006c00a80b0821f03a403f80390033049c03981ba802b0cfc2d5823500fe063411d86a700321f0474184c1002a0cbc0ad8610812314f4743407f823203a403f812700e630b423b814880ff046433180e900f2043c351840f078e0244047807e823303a42ad814b021f08ec0b98485070d00660748019021e156c0a58119047605ca0a5c3af1971043e0c681191972111475d401981d2006408781278b5e1a9c0c6823500361e42087c0e9003201cc6648c2d18360522074c18504760c1423c847d031901fe1d3800c80f703a41f3404d867e08d4058853514fa073418382af049e0a4a01cc04d0072181465c823b03da01ec0b1807f0167104420a801280ff01ec0b1841103da01ec0b181e3082a02ca026c07f03da06342c8810f009a0e2a049c0170125043600d8f991b6501be037801b188101be623836300dd03a60d9821107b5003e23c800e80a70aec14c400f865211f4192810d001e03a453c8a0100d2120423489670f8e11c4547400f88fa0ca4192810d065a177c029800f0b1612a4093400f8c8a003c25781279cb6052a029c41f00a5003e20f800e821b0cb42ef869d0c86270454184a9095e199c3228a80807701a401d40bd822e065205dc0bb017903de2d180be81db164408640db8d0205a2028c05118dd012e10580ec80230c9c00884c708f6063409f8481002205d407b81af08d6150c07584df003610e4025808d05420762025c78d02a2036a008c23501ee06bc0bc822f064e11ec0938011044614040eb818c802311ec0c6812701ee08bc193804b0b220e2c1798a9d00221ed2093c23b02a5012e23d81af01ee05e41178e71029e18c43c6818d07920dd201ac127035a012c01a418186a20c82054c41b0151046e0f98102815f0ed408d405f88fe017c0c083a480bf005c3cc823f08ce02bc49d805e815f02bc3cc823f1972192c20c813a83030cfc0f440b5830202d41f28c50833b26540c7ca3500ca029a0c2c47f098906061ef80b482af08b4081404b8352012a084c2e9046207d203ac415082601d2021c0a5136627f40ce8319063e0ca45098a19021228d2005c00b008501b6005806c825f002c09741478016055a000c001028d00ee005803a82ff002c35c408d8002023201ac00b006905f600581fc8053002c014417380161442038c00100e105c600585c482df002c26a416d80161d920acc00b0d29047e005811e82ab002c35a414b801610da0a4c00b09cd05160058e5c8277002c15f4037801600da096c00103a504ae00582a6824f002c5d9411d8002075208ac00b0e9d044e0008154821f002c79540b7801602da085c00b1789041e0058e588207002c12041018016070207ec00b115903d600588e681d3002c47640e58016233206bc00b1181035600588c68187002c47140bf80162372059c00b124902a600588fa814f002c48840a580162322051c00b114d028600589048137002c46c40958016242a045c00b12390206005892280ef002c4804075801623ba02ec00b11c1014e00588b2809f002c455404b801622ea022c00b1251008e00588de8027002c47f400f801623aa000c0010017002c04a801b001606c402980c3020a0f34052873c8017004c11e800b068e18c40bf8c0d071e0cfc027823906e60c0c134828105160a540828c57052210e43ff86e5099e04b2005c00b0026013c08a400b80a63d04009802305020d3400580810536006c0228074801701dc011800b008a005c00740458e8a0282007c01300a6013c7a0834d06060aa45d881f900ba1114007400b8026013c0118077096a122c04d83a30026013c029834d06063d04005827f00ee) (q (ReplayFast.packedGroup 6 0x1866c1827d19dd017e0098c0104fa314a002c005050a07dc13e809707be32ea02ccbeb18a2312c6194005800a009e028820b1971001600286d500b200140c9801319720a4405a8125004d0016002805d80260e7405a4005800a016663c83e51a2500160288193197210540024051802602d2018c27d0a05004e01280310026052a018c03101b211d4005801b00c20e3c0a7820d05a201f42678221008d00c60a5813f028e05bc03b8269029601442a08203041a04dc0fb827d04e200c402c81b51af501660a5807704d200c40a3816f00b2125470b4059829608c40794051829604dc0a3807704d201440fb827d04e2016419f858080b304340b78059020a38c202cc0df07d6370a028c077067e0a12023cdd300b23302022c00d099d00e61a283d7025900c61188030805b0f747ab402581da11e401281230089009620d8024804708c4004401d80c6263c04a8a2f00ca0b74037401988f211f400c40098012008c00e841b08f200e200ec01d005a29b400e800d08ee2982016c023003a108c0394023803a017423c80bf0046107423e809a803b011c00e8051083600b2028c01d008e00b4035809b082e11dc07b4047808e105c305805100be003404d405f80a2121405f40518836011e00e802300d2001c023848500bd011e20c8022803b0074023801d082e106c05f4047804600e620c805e803b027c023804b00660b6400e85d308f600e401180af03460374047846d0c160034003403988f60074305854708ee018c074857b18d5007604f803912be007424280a68073027c01c80c30c160e24534846d001a298a025c31f01b1011e349868b007101066738cf504023022018c117049e06dc0b28251028e05bc0188091030100c618b80bc805b008c03280ae803b11e40064009801227d423b800913ea11e400689f28013054406b4003875e1134078833f00e209a408a8c390876000c2138009003a325465d8bf5199e145c025401d822a0cfc0388269089a10ec001842707ca00260288cd91ace366c6f281971b25000e08a80f1089a0cfc03a8071063210ec61c8def04d2007428d81db0dca1bb437586f10d9e1dcc22280091efa00b416680310006346c67b8cfb06b21754020860b169e011c3a080c51a3215941334003824a000c3c28de2806331fc666803119a50026222811501e21134038843b003a30e46f7826907ca01fc0458ccb00121e12045c51b03b61bac3b986ed0d86195c3ce8f5509da32746598bed02ba106c3af407f9bde07dc04c8c7b0aba31f200ec0f1089a01c41348115187200746a58c21192634c46748d391aba021c314401d987200743898be2803b144c61c844d1bde03c4038826907ca32246388c85191a007409281c90ad20d642d980c90c1603bc0af84c90d9501c629080e101e2113419f807509fa14bc027831301a603a2027c53101ce062a026c5470289011600680a480873b5c01b402f88fe004a006c0eb08f603ac017804300d6033418f800b008a00340214045809e079c23280e48087010c18f802e8087010c066802f071e018c075809f0016008403f81a505ba01bc1a487390db601c40c38119008a1e9c18c804d061e02c2038c38f00c6010c066800b01d601fc16e806f005e069404f80210a0a077425a82dd034a0d2439a86d3075a022c210807080ff013c21080ac808700bc134838f00c603a40598c6b183e010c06c82211ef1010e1c7806300860d340374043805e03ac02183430206108409d4043863e010a017c07f071e018c0178e0500dd01fe03580c0805f00cc1c7806301d200bc05d804f00fe0036210800c80ff307c13c827718da113c6044077863e00ca035c06900d6013a006c00d0049016e0288c0b04fa3082009c47b0031002e009804308fa002a009c0430026042c03f40138216010c0e2804300262b4c06a810f00b626141c48acb06f6036202dc0430015016671f8d968087010c23b84130151010e23d847900b601dc04e847701aa001c034809f0086023408180d10d163824232805881ab04f4510847701a9054e193803281ab03540128421143105462118024827b009421180d481eb1454225850a8167182c09e40a39d5217ac22680758526019c019402f80662df4017404f8166013c05984770826028a027c417009d00ce01980f508ee01d4003414f828e01ba0a6c06f0297051c03140f5883600cc03a847701e9049e1658126827b152c09e409f8996027a0a4c4bb1a21051e091847507620ed4241412388ee03b208cc0a70232152c091412184420362053c14715ee029c23d8994814f029c0908149014e0c7c54482d71469029e05381a3028e2bdc003818f02960d340c780a70346051c57b814d000d052e037814b029b2b0c34c87870335052e0908e40829315dc51a4147814e108c003413d830e0092036c06d13ad00ee60f85a518410036006803a80eb003403a4133801a055a08dc00d023501b6006806c800f0034003412f801a04ba096c00d028d0446006811080fb003403e4127801a05fa012c00d0049048e00681c28177003405d409d801a0272010c00d0041047e0068330823300343164115801a0b02068c00d01a1043e0068e26821700340b640c1801a0302082c00d06fd00de00680368207003409140fd801a0cda078c00d181903b6006811481d7003408540e9801a) (ReplayFast.packedGroup 5 0x139200ac0050a1608843ca8dfd1a92352c69a8d4d1a7635142da857e80230d34008801b003e00540938036803f11e40088269060a006e06c801308d611ec02b8042802b0014134824f1be601840b583e50195004e1a6847d002209a44b94011800a00cc23a801105ee003401282e905ea004c0038231001200547ac803b0b4a169c0a284f102a9005617b800d000e08c40048585004a0ba417a82bb03ba37f408485390062015437b838b0e12134c35d80a0802700140198475002200941748017076e37f40168f588023009400280d90442002c01982bb05020a34194832701ea00e439a86f9004e004c00d860b05da00540ee8f5903ca1f342cf8011026a312a00ac00500160aec109806b02e2067475884a70029006e15d8327001600e439a86f9051637bc146828101b208840068303052a00c40ee8f5903ca1f3425a8c4b00ae1bfc00f8167003500c600280070426013410a401388fa0014019832901b211dc0888027064e0a34145828104420c0c14a80131eb207943e6859f0022312c381871507d6136406783ed1eae33942208ce28027001418182bb001600e439a86f901b207741158013025604c408d8213042a00ac089811d06d600f2015c02b00ca05f42fc81070a8e0202015c0890bf2024c2a389a4804f0aec0198327001600e439a828d05160a0406c82eb05f2003423f846b0df237bc1108057003e009c0ee820900360792013c005000e1c7437c82150a8e2bac553401b800a142c6b18d37010e006a00fc0051bde2f8c1098c2118262fdc6088c19038e012406383570271006e00282151aca34fc6738d37003e356a002c00500ba009400d8003000a009a00dc0050066012c11080590049004e7b180d8800b0d3406c800500a203c2002c34d01b2088400280330516004c6f7828d004a04a40ed86e50dfa016c00d804700620bb46fe802b099d00c6019828b051a004c6f7812903b61b9437e834d01b208840228046800b093c19f8005006205ac21382730c0d016e00987cd1eb2312c0f24059802602e402d805900dd01761278005067e019a02dc013041a082c61b8e3f18d5001600d800480b3004c05c820f1b8638fc6ca405187523b5c23b8036808f004c02c820f008d010607e847d02090016127833f00be00141408033069a01741c7804101b2016c46282010156014202ec00501e20102028c1ab04fa0f7c652404180ba00141408033002601840288063041e0102031c8c500bd017602e805e80b7004c02d83eb0d8d0106020827d0021017e002805f004901861a6828100c5017e1a682810066017c107820101b20524055806080c704cc3cb8083073d))) (q (ReplayFast.packedGroup 3 0x11dc1d48009006d00060a38001004a008c0098017004100ae134804e804f0884228402184421d8a00fc26903d5006e1348c6880133b5c0044005800a336a00ac0051a9100060a3800100220ca403c80150912177c029401580020ca400a8032800311f400080158022005c002800b007e1c82000c47d006600440008025002e111c03d400180160084193831901b2004423b803506961cd439886d30e4611fc0128c2d017208b4115801b01c60a1c00a808503e2028c07f8449087e060c000817d01f603e4044401b800a00946168101016e002c03a82430886036c15682e7028618d4186817b00de3524015811f093a) (q (ReplayFast.packedGroup 2 0x54c0148005000e029c73787390ece11e4005806d03420072002c479005e0094005800300d6053416e8001025d000e00080f1002100060a3833f049e004c00b80010006009403a8009004601040a08317069e006c102802b004e001413d81768007004c00080031971005e03b800880270d34004c0010242) (ReplayFast.packedGroup 1 0xc000802f000a0064006801f000d001601780250002000c002800d000e01dc2944007800e03a4012814d009a0052002c0770016003c01780030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21216 : (runProg 6 (evenMask 217) (s21216,get4 s21216 0) p21216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h94 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4166,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R Z5231 u84 84),Z973,Z973⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6738,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z191 u84 84),Z4579,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u94 Z1315 94),Z5546,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6900 u70 70),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z506,Z4856,Z506,Z506⟩,⟨Z1443,Z5832,Z1443,Z1443⟩,⟨(R u113 Z2534 113),Z7104,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3521⟩,⟨⟨(R u15 Z732 15),Z5004,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R (R Z6174 u82 82) u85 85),Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R Z7360 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3826⟩⟩,⟨⟨⟨Z35,(R Z4242 u84 84),Z35,Z35⟩,⟨Z1129,(R Z5264 u84 84),Z1129,Z1129⟩,⟨(R u40 Z2049 40),(R (R Z6762 u82 82) u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u15 Z317 15),Z4733,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,Z5606,Z1369,Z1369⟩,⟨Z2343,(R Z6929 u70 70),Z2343,Z2343⟩,(R u127 Z3293 127)⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨(R u94 Z1538 94),Z5951,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2570 113),(R Z7172 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3585⟩,⟨⟨(R u15 Z762 15),Z5050,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1837 40),(R Z6314 u85 85),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2859,Z7577,Z2859,Z2859⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4371,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5300 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2167 106),Z6819,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u88 Z396 88),(R Z4769 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1397,Z5715,Z1397,Z1397⟩,⟨Z2377,(R Z6998 u70 70),Z2377,Z2377⟩,Z3352⟩,⟨⟨Z612,(R Z4924 u84 84),Z612,Z612⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6014,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R (R Z7225 u82 82) u118 118),Z2647,Z2647⟩,Z3641⟩,⟨⟨Z810,Z5105,Z810,Z810⟩,⟨Z1917,Z6566,Z1917,Z1917⟩,⟨(R u113 Z2952 113),Z7684,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3978⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨Z1283,Z5471,Z1283,Z1283⟩,⟨Z2230,Z6870,Z2230,Z2230⟩,(R u94 Z3213 94)⟩,⟨⟨Z455,Z4811,Z455,Z455⟩,⟨Z1413,Z5765,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7043 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3463⟩,⟨⟨Z676,Z4966,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6078 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2697 u84 84),(R (R Z7288 u82 82) u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3758⟩,⟨⟨Z923,Z5183,Z923,Z923⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6713 u70 70),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u106 Z3005 106),Z7837,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4186,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5237 u84 84),Z980,Z980⟩,⟨(R u40 Z2037 40),Z6745,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3068⟩,⟨⟨(R u1 Z201 1),Z4638,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1321 94),Z5550,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 Z2288 108),(R (R Z6905 u70 70) u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3264⟩,⟨⟨(R u15 Z518 15),Z4863,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,Z5836,Z1464,Z1464⟩,⟨Z2541,(R Z7116 u118 118),Z2541,Z2541⟩,Z3536⟩,⟨⟨(R u79 Z743 79),Z5010,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,(R Z6198 u82 82),Z1814,Z1814⟩,⟨(R u63 Z2824 63),Z7392,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4314,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z5269 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z6769,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z334 79),Z4743,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1376,Z5639,Z1376,Z1376⟩,⟨Z2348,(R Z6961 u70 70),Z2348,Z2348⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z588 u44 44),Z4901,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5958,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2598 49),(R Z7178 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3594⟩,⟨⟨(R u15 Z766 15),Z5054,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z1852 108),Z6454,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2881 u24 24),Z7631,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,(R Z5306 u84 84),Z1242,Z1242⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6828,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z415 1),(R Z4774 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,Z5730,Z1401,Z1401⟩,⟨Z2384,(R (R Z7014 u70 70) u118 118),Z2384,Z2384⟩,Z3397⟩,⟨⟨(R u15 Z622 15),(R Z4929 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1629 u30 30),Z6026,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2666,(R Z7235 u82 82),Z2666,Z2666⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5135,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z6598,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),Z7738,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3998⟩⟩,⟨⟨⟨Z160,Z4514,Z160,Z160⟩,⟨Z1288,Z5498,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6880,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3233 63)⟩,⟨⟨Z471,Z4818,Z471,Z471⟩,⟨Z1421,Z5776,Z1421,Z1421⟩,⟨(R u108 Z2493 108),(R (R Z7051 u82 82) u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3491⟩,⟨⟨(R Z692 u30 30),Z4976,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u106 Z1753 106),(R Z6088 u70 70),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2707 49),(R Z7304 u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨Z934,Z5188,Z934,Z934⟩,⟨(R u38 Z1942 38),(R Z6719 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u106 Z3010 106),(R Z7851 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4202 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R Z5247 u84 84),Z990,Z990⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R Z6749 u82 82) u85 85),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,Z3093⟩,⟨⟨(R u65 Z238 65),Z4690,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1333 94),Z5577,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2301,(R (R Z6914 u70 70) u82 82),Z2301,Z2301⟩,(R u63 Z3268 63)⟩,⟨⟨Z536,Z4867,Z536,Z536⟩,⟨(R u94 Z1479 94),Z5865,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2545 49),Z7134,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨(R u79 Z748 79),Z5018,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1819 40),(R Z6219 u82 82),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2840 127),Z7396,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5274 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2110 106),Z6778,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z343 79),(R Z4751 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,Z5661,Z1388,Z1388⟩,⟨(R u38 Z2356 38),(R Z6974 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3318⟩,⟨⟨(R u108 Z600 108),Z4911,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1553,(R Z5970 u85 85),Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3614⟩,⟨⟨(R u79 Z786 79),(R Z5062 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1859 108),Z6534,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2912,Z7649,Z2912,Z2912⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4446,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1259,(R Z5310 u84 84),Z1259,Z1259⟩,⟨(R u106 Z2180 106),(R Z6846 u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3175⟩,⟨⟨(R u65 Z434 65),(R Z4780 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,Z5747,Z1405,Z1405⟩,⟨(R Z2398 u102 102),(R Z7031 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3427⟩,⟨⟨(R u79 Z648 79),(R Z4934 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z6034 u70 70) u82 82),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2671,(R Z7251 u82 82),Z2671,Z2671⟩,Z3703⟩,⟨⟨Z878,Z5145,Z878,Z878⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z6667 u118 118),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2976,(R Z7764 u118 118),Z2976,Z2976⟩,Z4026⟩⟩,⟨⟨⟨Z165,Z4538,Z165,Z165⟩,⟨Z1296,Z5507,Z1296,Z1296⟩,⟨(R u108 Z2276 108),(R (R Z6884 u70 70) u82 82),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z484 u42 42),Z4824,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1427,Z5780,Z1427,Z1427⟩,⟨(R u49 Z2524 49),Z7062,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R Z697 u30 30),Z4987,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1765,(R (R Z6095 u70 70) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z7331,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩,⟨⟨Z960,(R Z5211 u84 84),Z960,Z960⟩,⟨Z2015,(R Z6728 u70 70),Z2015,Z2015⟩,(R u63 Z3023 63),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4214 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R Z5258 u84 84),Z1037,Z1037⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6755 u82 82),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u38 Z265 38),Z4718,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1356,Z5583,Z1356,Z1356⟩,⟨Z2329,(R Z6920 u70 70),Z2329,Z2329⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z550 79),Z4881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5871,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2549 49),(R Z7143 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3566⟩,⟨⟨(R u79 Z757 79),Z5033,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,(R Z6230 u82 82),Z1828,Z1828⟩,⟨(R u127 Z2849 127),(R (R Z7484 u85 85) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4358,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5289 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z6791 u85 85) u118 118),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u63 Z3126 63)⟩,⟨⟨Z353,Z4763,Z353,Z353⟩,⟨Z1393,Z5705,Z1393,Z1393⟩,⟨(R u38 Z2363 38),(R (R Z6980 u70 70) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3325⟩,⟨⟨(R u108 Z607 108),Z4919,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5998,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R (R (R Z7200 u82 82) u85 85) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R u79 Z791 79),(R Z5069 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1873 38),Z6558,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2929 49),(R Z7665 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1265,Z5462,Z1265,Z1265⟩,⟨(R Z2212 u44 44),Z6853,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z447 65),Z4803,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5752,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7036 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3454⟩,⟨⟨(R u79 Z659 79),Z4962,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6054 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2685,(R Z7256 u82 82),Z2685,Z2685⟩,Z3719⟩,⟨⟨Z888,Z5154,Z888,Z888⟩,⟨(R u38 Z1934 38),(R Z6696 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u106 Z2994 106),Z7795,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4046⟩⟩,⟨⟨⟨Z180,Z4558,Z180,Z180⟩,⟨Z1303,Z5538,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6891 u70 70),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u106 Z501 106),Z4836,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1436,Z5786,Z1436,Z1436⟩,⟨(R u113 Z2529 113),Z7067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3510⟩,⟨⟨(R Z719 u70 70),Z4992,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1789,(R Z6102 u82 82),Z1789,Z1789⟩,⟨Z2764,(R Z7341 u118 118),Z2764,Z2764⟩,Z3799⟩,⟨⟨(R Z966 u84 84),(R Z5222 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),Z6732,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3035 63),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4174,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R Z5232 u84 84),Z974,Z974⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6739,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z192 u84 84),Z4586,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1317,Z5547,Z1317,Z1317⟩,⟨(R u108 Z2285 108),(R (R Z6901 u70 70) u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u127 Z3259 127)⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨(R Z1445 u84 84),Z5833,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2536 113),(R Z7105 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3522⟩,⟨⟨(R u15 Z737 15),Z5006,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R Z6182 u82 82),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z7361,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4246 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R Z5265 u84 84),Z1141,Z1141⟩,⟨(R u40 Z2050 40),(R Z6763 u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u108 Z3109 108)⟩,⟨⟨(R u15 Z320 15),(R Z4734 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1370,Z5607,Z1370,Z1370⟩,⟨Z2344,(R (R Z6930 u70 70) u118 118),Z2344,Z2344⟩,(R u127 Z3295 127)⟩,⟨⟨Z577,Z4898,Z577,Z577⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5954 u70 70),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7173 u82 82) u85 85),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3589⟩,⟨⟨(R u15 Z763 15),Z5051,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z1846 108),(R Z6346 u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u40 Z2865 40),Z7591,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5301 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2168 106),Z6825,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4770 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1398,Z5716,Z1398,Z1398⟩,⟨Z2378,(R (R Z6999 u70 70) u118 118),Z2378,Z2378⟩,Z3357⟩,⟨⟨Z618,(R Z4925 u84 84),Z618,Z618⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨Z2656,(R Z7228 u82 82),Z2656,Z2656⟩,Z3642⟩,⟨⟨Z811,Z5111,Z811,Z811⟩,⟨(R Z1918 u102 102),Z6567,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7685 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z146,Z4498,Z146,Z146⟩,⟨Z1285,Z5472,Z1285,Z1285⟩,⟨Z2241,(R Z6872 u118 118),Z2241,Z2241⟩,(R u94 Z3219 94)⟩,⟨⟨Z459,Z4812,Z459,Z459⟩,⟨Z1414,Z5766,Z1414,Z1414⟩,⟨Z2454,(R Z7047 u82 82),Z2454,Z2454⟩,Z3465⟩,⟨⟨Z678,Z4968,Z678,Z678⟩,⟨Z1712,(R Z6079 u70 70),Z1712,Z1712⟩,⟨(R Z2698 u84 84),(R (R Z7290 u82 82) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3759⟩,⟨⟨Z924,Z5185,Z924,Z924⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z6714 u70 70) u82 82),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z3006,(R Z7838 u118 118),Z3006,Z3006⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4194 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R Z5243 u84 84),Z984,Z984⟩,⟨(R u40 Z2038 40),(R Z6746 u118 118),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3071⟩,⟨⟨(R u1 Z207 1),Z4678,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 Z1326 94),Z5562,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u108 Z2293 108),(R (R Z6907 u70 70) u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z519 15),Z4864,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z5860,Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z7117,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3539⟩,⟨⟨(R u79 Z744 79),Z5011,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z6202 u82 82),Z1815,Z1815⟩,⟨(R u63 Z2826 63),(R Z7393 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1161 88),(R Z5271 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),Z6775,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z335 79),Z4747,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1377,Z5642,Z1377,Z1377⟩,⟨(R u38 Z2350 38),(R (R Z6969 u70 70) u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z589 u44 44),Z4902,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1545 94),Z5959,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2609 49),(R Z7182 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3595⟩,⟨⟨(R u15 Z767 15),Z5055,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z1853 108),Z6462,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u88 Z2892 88),(R Z7632 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3880⟩⟩,⟨⟨⟨Z113,Z4426,Z113,Z113⟩,⟨Z1247,(R Z5307 u84 84),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6839,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z420 1),(R Z4776 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1402,Z5739,Z1402,Z1402⟩,⟨(R u106 Z2386 106),(R Z7023 u70 70),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3412⟩,⟨⟨(R u15 Z634 15),(R Z4931 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6028,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2667,(R (R Z7236 u82 82) u118 118),Z2667,Z2667⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5136,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z6614,Z1923,Z1923⟩,⟨Z2961,Z7740,Z2961,Z2961⟩,Z4006⟩⟩,⟨⟨⟨Z161,Z4522,Z161,Z161⟩,⟨Z1290,Z5503,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6881 u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3237 63)⟩,⟨⟨Z480,Z4821,Z480,Z480⟩,⟨Z1423,Z5777,Z1423,Z1423⟩,⟨(R Z2504 u104 104),(R Z7053 u85 85),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3493⟩,⟨⟨(R Z694 u30 30),Z4977,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1754,(R Z6090 u70 70),Z1754,Z1754⟩,⟨(R u49 Z2713 49),Z7320,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3765⟩,⟨⟨Z936,Z5189,Z936,Z936⟩,⟨(R u38 Z1943 38),(R Z6721 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u106 Z3011 106),(R Z7852 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4206 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z991 u24 24),(R Z5248 u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6751 u82 82),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,(R Z3094 u44 44)⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4694,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1338 u82 82),Z5580,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2314,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2314,Z2314⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z539 79),Z4877,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1480 94),Z5868,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2546 49),(R Z7135 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3557⟩,⟨⟨(R u79 Z749 79),Z5019,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1821,(R Z6222 u82 82),Z1821,Z1821⟩,⟨(R u127 Z2841 127),(R Z7397 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4346,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5275 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2115 106),(R Z6783 u85 85),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3119⟩,⟨⟨(R u79 Z344 79),Z4754,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,Z5668,Z1389,Z1389⟩,⟨(R u38 Z2357 38),(R Z6976 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3320⟩,⟨⟨(R u108 Z601 108),Z4916,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5982,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z7187 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3615⟩,⟨⟨(R u79 Z788 79),(R Z5063 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1860,Z6546,Z1860,Z1860⟩,⟨(R u49 Z2920 49),(R Z7650 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1260,(R Z5311 u84 84),Z1260,Z1260⟩,⟨(R u106 Z2182 106),Z6847,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3177⟩,⟨⟨(R u65 Z437 65),(R Z4781 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1406,Z5748,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7032 u70 70) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3434⟩,⟨⟨(R u79 Z656 79),(R Z4935 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),(R (R Z6035 u70 70) u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2678,(R Z7253 u82 82),Z2678,Z2678⟩,Z3704⟩,⟨⟨Z879,Z5146,Z879,Z879⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6691,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2978,(R Z7766 u118 118),Z2978,Z2978⟩,Z4034⟩⟩,⟨⟨⟨Z172,Z4542,Z172,Z172⟩,⟨Z1297,Z5510,Z1297,Z1297⟩,⟨(R u108 Z2277 108),(R Z6885 u70 70),(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z485 u42 42),Z4827,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1430,Z5783,Z1430,Z1430⟩,⟨(R u113 Z2525 113),Z7064,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3500⟩,⟨⟨(R u94 Z703 94),Z4989,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1785,(R (R Z6096 u70 70) u118 118),Z1785,Z1785⟩,⟨(R (R Z2750 u85 85) u118 118),Z7333,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3774⟩,⟨⟨Z961,(R Z5212 u84 84),Z961,Z961⟩,⟨(R Z2024 u104 104),(R (R Z6729 u70 70) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3024 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4230 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R Z5260 u84 84),Z1038,Z1038⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6756 u82 82),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R u108 Z3100 108)⟩,⟨⟨(R Z268 u22 22),Z4722,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1361,Z5584,Z1361,Z1361⟩,⟨Z2330,(R Z6922 u70 70),Z2330,Z2330⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z555 79),Z4891,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5872,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2550 49),(R Z7161 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3572⟩,⟨⟨(R u15 Z759 15),Z5034,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1830 40),Z6283,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2850 127),(R (R Z7488 u85 85) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5290 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6792 u85 85),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u40 Z366 40),Z4764,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1394,Z5709,Z1394,Z1394⟩,⟨Z2364,(R Z6981 u70 70),Z2364,Z2364⟩,Z3328⟩,⟨⟨(R u108 Z609 108),Z4920,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6006,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z7215 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨(R u79 Z792 79),(R Z5070 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1879 38),(R Z6562 u118 118),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2930 49),(R Z7676 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4466,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1268,Z5465,Z1268,Z1268⟩,⟨(R Z2214 u44 44),(R Z6854 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z449 65),Z4805,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,Z5762,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7037 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3456⟩,⟨⟨(R u79 Z660 79),Z4963,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6062 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2690,(R Z7262 u82 82),Z2690,Z2690⟩,Z3722⟩,⟨⟨(R Z889 u22 22),Z5156,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6699,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2995,(R Z7796 u118 118),Z2995,Z2995⟩,Z4050⟩⟩,⟨⟨⟨Z185,Z4574,Z185,Z185⟩,⟨Z1304,Z5539,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6895 u70 70),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u106 Z503 106),Z4849,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1439,Z5787,Z1439,Z1439⟩,⟨(R u113 Z2530 113),(R (R Z7080 u85 85) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3515⟩,⟨⟨(R u15 Z726 15),Z4998,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1796,Z6130,Z1796,Z1796⟩,⟨(R u38 Z2767 38),Z7342,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3800⟩,⟨⟨(R Z967 u84 84),(R Z5224 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z6733 u85 85),Z2029,Z2029⟩,(R u63 Z3036 63),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4178,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,(R Z5234 u84 84),Z978,Z978⟩,⟨(R u40 Z2035 40),Z6740,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z193 u84 84),Z4626,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1318,Z5548,Z1318,Z1318⟩,⟨(R u108 Z2286 108),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z513 15),Z4860,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1446 u84 84),Z5834,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2538 113),Z7108,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3524⟩,⟨⟨(R u15 Z741 15),Z5008,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,(R Z6186 u82 82),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z7366,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4250 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R Z5266 u84 84),Z1142,Z1142⟩,⟨Z2083,(R Z6764 u85 85),Z2083,Z2083⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z328 79),Z4740,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1371,Z5613,Z1371,Z1371⟩,⟨Z2345,(R Z6931 u70 70),Z2345,Z2345⟩,(R u127 Z3296 127)⟩,⟨⟨Z579,Z4899,Z579,Z579⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5955 u70 70),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2594,(R Z7175 u82 82),Z2594,Z2594⟩,Z3591⟩,⟨⟨(R u15 Z764 15),Z5052,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1847,Z6410,Z1847,Z1847⟩,⟨(R u40 Z2871 40),(R Z7595 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4406,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1236,(R Z5302 u84 84),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6826,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z406,(R Z4771 u84 84),Z406,Z406⟩,⟨Z1399,Z5728,Z1399,Z1399⟩,⟨(R u106 Z2380 106),(R Z7000 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3359⟩,⟨⟨(R u15 Z619 15),(R Z4926 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6022 u118 118),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2664,(R Z7229 u82 82),Z2664,Z2664⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5114,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6594 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),Z7686,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3990⟩⟩,⟨⟨⟨Z158,Z4506,Z158,Z158⟩,⟨Z1286,Z5484,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6878,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u94 Z3222 94)⟩,⟨⟨Z465,Z4815,Z465,Z465⟩,⟨Z1415,Z5767,Z1415,Z1415⟩,⟨(R Z2477 u44 44),(R Z7049 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3488⟩,⟨⟨Z682,Z4969,Z682,Z682⟩,⟨(R Z1736 u42 42),(R Z6086 u70 70),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2699 u84 84),(R Z7291 u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3760⟩,⟨⟨Z926,Z5186,Z926,Z926⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6715 u70 70),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u106 Z3007 106),(R Z7842 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4198 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R Z5245 u84 84),Z985,Z985⟩,⟨(R u40 Z2039 40),Z6747,(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3086⟩,⟨⟨(R u1 Z213 1),Z4682,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1327 94),Z5563,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2295,(R (R Z6911 u70 70) u82 82),Z2295,Z2295⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z530 15),Z4865,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1470 u30 30),Z5863,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2543 49),Z7128,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3540⟩,⟨⟨(R u79 Z745 79),Z5013,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z6210 u82 82),Z1817,Z1817⟩,⟨(R u127 Z2834 127),Z7394,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1162 88),(R Z5272 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),Z6776,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3115⟩,⟨⟨(R u79 Z340 79),Z4748,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,Z5648,Z1381,Z1381⟩,⟨Z2351,(R Z6970 u70 70),Z2351,Z2351⟩,Z3316⟩,⟨⟨(R Z590 u44 44),(R Z4904 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5960,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2610 49),(R Z7184 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩,⟨⟨(R u15 Z768 15),Z5056,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,Z6482,Z1854,Z1854⟩,⟨(R u88 Z2903 88),Z7643,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4430,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1248,(R Z5308 u84 84),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6844,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z424 1),(R Z4778 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1403,Z5740,Z1403,Z1403⟩,⟨(R u106 Z2387 106),(R (R Z7025 u70 70) u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3417⟩,⟨⟨(R u79 Z645 79),(R Z4932 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6030 u70 70),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2669,(R Z7237 u82 82),Z2669,Z2669⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5138,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6659,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2965,(R Z7746 u118 118),Z2965,Z2965⟩,Z4010⟩⟩,⟨⟨⟨Z162,Z4530,Z162,Z162⟩,⟨Z1291,Z5504,Z1291,Z1291⟩,⟨(R u108 Z2273 108),Z6882,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z482 u42 42),Z4822,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1424,Z5778,Z1424,Z1424⟩,⟨(R u49 Z2518 49),Z7055,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R Z695 u30 30),Z4980,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u106 Z1758 106),(R Z6091 u70 70),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2719 49),Z7329,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3767⟩,⟨⟨Z937,Z5190,Z937,Z937⟩,⟨(R u38 Z1944 38),(R Z6725 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3013,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4210 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z992 u24 24),(R Z5254 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z6752 u82 82),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u38 Z256 38),Z4710,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1341,Z5581,Z1341,Z1341⟩,⟨Z2319,(R (R Z6916 u70 70) u82 82),Z2319,Z2319⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z543 79),Z4879,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1499 u85 85),Z5869,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2547 49),Z7136,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨(R u79 Z751 79),Z5020,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1824 40),(R (R Z6226 u82 82) u118 118),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2846 127),(R Z7431 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5276 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2116 106),(R Z6789 u85 85),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3124⟩,⟨⟨(R u79 Z346 79),Z4757,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,Z5669,Z1390,Z1390⟩,⟨Z2358,(R Z6978 u70 70),Z2358,Z2358⟩,Z3323⟩,⟨⟨Z605,Z4917,Z605,Z605⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5990,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7190 u82 82) u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3616⟩,⟨⟨(R u79 Z789 79),(R Z5067 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1864 108),Z6554,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2921 49),Z7651,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4454,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1262,(R Z5312 u84 84),Z1262,Z1262⟩,⟨(R u106 Z2187 106),Z6848,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3188⟩,⟨⟨(R u65 Z440 65),(R Z4782 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5750,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7033 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),(R Z4936 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6038 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,(R Z7254 u82 82),Z2679,Z2679⟩,Z3706⟩,⟨⟨(R Z885 u22 22),Z5149,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u38 Z1930 38),(R Z6694 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2989 u42 42),Z7767,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4038⟩⟩,⟨⟨⟨Z174,Z4546,Z174,Z174⟩,⟨Z1298,Z5519,Z1298,Z1298⟩,⟨(R u108 Z2278 108),(R Z6888 u70 70),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u106 Z492 106),Z4828,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1432,Z5784,Z1432,Z1432⟩,⟨(R u113 Z2526 113),Z7065,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3506⟩,⟨⟨(R u94 Z707 94),Z4990,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1786,(R Z6098 u70 70),Z1786,Z1786⟩,⟨Z2755,Z7339,Z2755,Z2755⟩,Z3793⟩,⟨⟨(R Z964 u84 84),(R Z5218 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),(R Z6730 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3025 63),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4234 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R Z5262 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2047 40),(R Z6760 u82 82),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u15 Z308 15),Z4726,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,Z5598,Z1364,Z1364⟩,⟨Z2331,(R Z6926 u70 70),Z2331,Z2331⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z557 79),Z4892,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5879 u70 70),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2551 49),(R Z7168 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨(R u15 Z760 15),Z5045,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1831 40),(R Z6286 u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2852 127),Z7575,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4366,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5298 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6806,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z374 u24 24),Z4765,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1395,Z5713,Z1395,Z1395⟩,⟨(R u38 Z2368 38),(R Z6993 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3342⟩,⟨⟨(R u108 Z610 108),(R Z4922 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6007,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7217 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R u79 Z793 79),(R Z5071 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R Z6563 u118 118),Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z7682,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1274,Z5469,Z1274,Z1274⟩,⟨(R u108 Z2217 108),Z6859,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z450 65),Z4809,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,Z5763,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7040 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3458⟩,⟨⟨Z669,Z4964,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6063 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u84 84),(R (R Z7281 u82 82) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3739⟩,⟨⟨Z917,Z5168,Z917,Z917⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6702 u118 118),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u106 Z2997 106),Z7812,(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4577,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1308,Z5540,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6897 u70 70),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z504 106),Z4851,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1441 u84 84),Z5788,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2531 113),Z7095,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R u15 Z727 15),Z5000,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1797,Z6155,Z1797,Z1797⟩,⟨(R Z2775 u22 22),Z7358,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3813⟩,⟨⟨Z969,(R Z5225 u84 84),Z969,Z969⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6735,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,(R u63 Z3037 63),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4182,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,(R Z5236 u84 84),Z979,Z979⟩,⟨(R u40 Z2036 40),Z6744,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z200 1),Z4634,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1320 94),Z5549,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 Z2287 108),(R (R Z6904 u70 70) u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z517 15),Z4862,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z5835,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z7114,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3525⟩,⟨⟨(R u79 Z742 79),Z5009,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,(R Z6194 u82 82),Z1813,Z1813⟩,⟨(R u63 Z2820 63),Z7367,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4251 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),(R Z5267 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,Z6767,Z2095,Z2095⟩,Z3112⟩,⟨⟨(R u79 Z331 79),Z4741,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1375,Z5615,Z1375,Z1375⟩,⟨Z2347,(R Z6959 u70 70),Z2347,Z2347⟩,(R u127 Z3298 127)⟩,⟨⟨Z586,Z4900,Z586,Z586⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5957,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2597 49),(R Z7176 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3593⟩,⟨⟨(R u15 Z765 15),Z5053,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1848,(R Z6442 u118 118),Z1848,Z1848⟩,⟨(R u40 Z2873 40),Z7596,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4418,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1241,(R Z5303 u84 84),Z1241,Z1241⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6827 u118 118),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z414 1),(R Z4773 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z5729,Z1400,Z1400⟩,⟨(R u106 Z2381 106),(R Z7012 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3378⟩,⟨⟨(R u15 Z621 15),(R Z4927 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6023 u118 118),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2665,(R Z7234 u82 82),Z2665,Z2665⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5116,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6595 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),(R Z7687 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3994⟩⟩,⟨⟨⟨Z159,Z4510,Z159,Z159⟩,⟨Z1287,Z5496,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6879 u118 118),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R Z3224 u118 118)⟩,⟨⟨Z470,Z4816,Z470,Z470⟩,⟨Z1416,Z5775,Z1416,Z1416⟩,⟨(R u108 Z2492 108),(R Z7050 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3489⟩,⟨⟨Z689,Z4975,Z689,Z689⟩,⟨(R u106 Z1752 106),(R Z6087 u70 70),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2700,(R (R Z7292 u82 82) u118 118),Z2700,Z2700⟩,Z3762⟩,⟨⟨Z927,Z5187,Z927,Z927⟩,⟨(R u38 Z1941 38),(R Z6718 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u106 Z3008 106),(R Z7849 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4199 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z5246 u84 84),Z986,Z986⟩,⟨(R u40 Z2040 40),(R Z6748 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z233 65),Z4686,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5573,Z1330,Z1330⟩,⟨Z2300,(R (R Z6913 u70 70) u82 82),Z2300,Z2300⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z531 15),Z4866,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),Z5864,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2544 49),Z7131,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3543⟩,⟨⟨(R u79 Z747 79),Z5017,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R Z6218 u82 82),Z1818,Z1818⟩,⟨(R u127 Z2837 127),(R Z7395 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1181 u85 85),(R Z5273 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2108 u42 42),(R Z6777 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u79 Z341 79),Z4749,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z5653,Z1382,Z1382⟩,⟨Z2352,(R Z6972 u70 70),Z2352,Z2352⟩,Z3317⟩,⟨⟨(R Z591 u44 44),Z4910,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1549 94),(R Z5962 u82 82),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2621 113),(R Z7185 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3613⟩,⟨⟨(R u79 Z785 79),(R Z5061 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1858 108),(R Z6486 u118 118),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7648,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4438,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z5309 u84 84),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6845,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z426 1),(R Z4779 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5741,Z1404,Z1404⟩,⟨Z2390,(R Z7026 u70 70),Z2390,Z2390⟩,Z3418⟩,⟨⟨(R u79 Z646 79),(R Z4933 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6031 u70 70),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2670,(R Z7248 u82 82),Z2670,Z2670⟩,Z3699⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5144,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z6666 u118 118),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2966,Z7763,Z2966,Z2966⟩,Z4018⟩⟩,⟨⟨⟨Z164,Z4534,Z164,Z164⟩,⟨Z1292,Z5506,Z1292,Z1292⟩,⟨(R u108 Z2274 108),(R Z6883 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z483 u42 42),Z4823,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1426,Z5779,Z1426,Z1426⟩,⟨(R u49 Z2521 49),Z7058,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3496⟩,⟨⟨(R Z696 u30 30),Z4981,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1761 u102 102),(R (R Z6094 u70 70) u118 118),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2738 113),(R Z7330 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3769⟩,⟨⟨Z941,Z5192,Z941,Z941⟩,⟨Z1977,(R Z6727 u70 70),Z1977,Z1977⟩,Z3018,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4211 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z995 u24 24),(R Z5256 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6754 u82 82),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u38 Z262 38),Z4714,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1343,Z5582,Z1343,Z1343⟩,⟨Z2326,(R Z6919 u70 70),Z2326,Z2326⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z544 79),Z4880,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5870,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2548 49),Z7142,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3560⟩,⟨⟨(R u79 Z754 79),Z5032,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1825 40),(R (R Z6227 u82 82) u118 118),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2847 127),(R Z7450 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4354,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1217 88),(R Z5288 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2135,(R Z6790 u85 85),Z2135,Z2135⟩,(R u63 Z3125 63)⟩,⟨⟨Z349,Z4758,Z349,Z349⟩,⟨Z1392,Z5683,Z1392,Z1392⟩,⟨(R u38 Z2362 38),(R Z6979 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3324⟩,⟨⟨(R u108 Z606 108),Z4918,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5994,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7199 u82 82) u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨(R u79 Z790 79),(R Z5068 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1867 u104 104),Z6555,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2927 49),Z7657,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4458,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1264,Z5418,Z1264,Z1264⟩,⟨Z2189,Z6852,Z2189,Z2189⟩,Z3194⟩,⟨⟨(R u65 Z446 65),(R Z4783 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5751,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7034 u70 70) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3452⟩,⟨⟨(R u79 Z658 79),Z4955,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6050 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,(R (R Z7255 u82 82) u118 118),Z2684,Z2684⟩,Z3716⟩,⟨⟨(R Z887 u22 22),Z5153,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1933 38),(R Z6695 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2990 u42 42),(R Z7768 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4042⟩⟩,⟨⟨⟨Z178,Z4550,Z178,Z178⟩,⟨Z1302,Z5532,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6889 u70 70),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u106 Z498 106),Z4834,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1433,Z5785,Z1433,Z1433⟩,⟨(R u113 Z2527 113),(R Z7066 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3508⟩,⟨⟨(R u94 Z716 94),Z4991,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1788,(R Z6099 u70 70),Z1788,Z1788⟩,⟨(R u38 Z2761 38),Z7340,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3794⟩,⟨⟨(R Z965 u84 84),(R Z5220 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),(R Z6731 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3030 63),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4238 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R Z5263 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2048 40),(R Z6761 u82 82),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3106⟩,⟨⟨(R u15 Z309 15),Z4730,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,Z5604,Z1366,Z1366⟩,⟨Z2338,(R Z6928 u70 70),Z2338,Z2338⟩,(R u127 Z3292 127)⟩,⟨⟨Z562,Z4894,Z562,Z562⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5915,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2569 113),Z7171,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3579⟩,⟨⟨(R u15 Z761 15),Z5047,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R Z6310 u85 85),Z1834,Z1834⟩,⟨Z2855,(R Z7576 u118 118),Z2855,Z2855⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4370,Z88,Z88⟩,⟨(R u88 Z1228 88),(R Z5299 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6817,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u88 Z385 88),Z4767,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1396,Z5714,Z1396,Z1396⟩,⟨(R u106 Z2375 106),(R Z6997 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3345⟩,⟨⟨(R u108 Z611 108),(R Z4923 u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6013,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7224 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨(R u79 Z794 79),(R Z5072 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1912,(R Z6564 u118 118),Z1912,Z1912⟩,⟨(R u113 Z2947 113),(R Z7683 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3974⟩⟩,⟨⟨⟨Z139,Z4474,Z139,Z139⟩,⟨Z1282,Z5470,Z1282,Z1282⟩,⟨(R u108 Z2224 108),Z6862,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u94 Z3210 94)⟩,⟨⟨(R u65 Z452 65),Z4810,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z5764,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7041 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3460⟩,⟨⟨Z671,Z4965,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6064 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2696 u84 84),(R Z7287 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3756⟩,⟨⟨Z922,Z5169,Z922,Z922⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6710 u118 118),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u106 Z3003 106),(R Z7813 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4062⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4578,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1311 u30 30),Z5543,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6899 u70 70) u118 118),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u106 Z505 106),Z4855,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1442 u84 84),Z5825,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2533 113),Z7097,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3519⟩,⟨⟨(R u15 Z731 15),Z5002,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R Z6163 u118 118),Z1798,Z1798⟩,⟨Z2806,Z7359,Z2806,Z2806⟩,Z3823⟩,⟨⟨Z972,(R Z5229 u84 84),Z972,Z972⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6736,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,(R u127 Z3050 127),Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21216 ok21216)
