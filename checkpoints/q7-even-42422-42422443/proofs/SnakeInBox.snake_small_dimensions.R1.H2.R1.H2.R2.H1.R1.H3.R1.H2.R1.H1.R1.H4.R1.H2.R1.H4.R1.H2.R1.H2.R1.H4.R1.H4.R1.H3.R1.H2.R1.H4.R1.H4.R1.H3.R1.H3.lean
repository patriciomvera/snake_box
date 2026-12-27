import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s25141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7516741678) (lf 7748569367438147846212) (lf 57349)) (node (lf 31339772698647) (lf 981870486713909276) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 981897975981359182) (lf 136904298930377) (lf 136904298930377)) (node (lf 8658034785) (lf 7248609375) (lf 8658034785) (lf 8658034785))) (node (node (lf 5301739535) (lf 963882483530252364) (lf 5301739535) (lf 5301739535)) (node (lf 1630403) (lf 123151745187886) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 107758515421196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 7248101388) (lf 3359023) (lf 3359023))) (node (node (lf 12282159251) (lf 117653515960336) (lf 12282159251) (lf 12282159251)) (node (lf 59928820162573) (lf 113254932676660) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 14966161446) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277145) (lf 882786895388966932) (lf 3277145) (lf 3277145))) (node (node (lf 1269903) (lf 927825091356950552) (lf 1269903) (lf 1269903)) (node (lf 8929206034056095482002) (lf 117661166649408) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 134155384815676) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 13086654499) (lf 9002920932959310135346) (lf 13086654499) (lf 13086654499)))) (node (node (node (lf 106662426919046) (lf 123151745310772) (lf 114356457898064) (lf 106662426919046)) (node (lf 66524279136281) (lf 1134992876326256668) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 1117015860944175200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 3758440456) (lf 3318163) (lf 3318163))) (node (node (lf 10035389081661512728584) (lf 1008926176385433690) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12027664488512300269574) (lf 112155286831150) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 134153237331980) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 6979813388) (lf 3408193) (lf 3408193))) (node (node (lf 972865490711134356) (lf 7516717072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100949364644900102929432590) (lf 1008918473160097844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 14966161450) (lf 16443662515) (lf 16443662515)) (node (lf 3162467) (lf 9002983966861419020308) (lf 3162467) (lf 3162467))) (node (node (lf 4362346513) (lf 109961363849240) (lf 4362346513) (lf 4362346513)) (node (lf 1613973) (lf 1008923970718318656) (lf 1613973) (lf 1613973)) (node (lf 16980598971) (lf 122608700719172) (lf 16980598971) (lf 16980598971)) (node (lf 107212584632344) (lf 7248248888) (lf 107212584632344) (lf 107212584632344)))) (node (node (node (lf 13355901063) (lf 963877535123947578) (lf 13355901063) (lf 13355901063)) (node (lf 137451705688242) (lf 85769423683612) (lf 137451705688242) (lf 137451705688242)) (node (lf 16980385949) (lf 12818251784) (lf 16980385949) (lf 16980385949)) (node (lf 3440913) (lf 107756703416328) (lf 3440913) (lf 3440913))) (node (node (lf 14161207443) (lf 927825091356721168) (lf 14161207443) (lf 14161207443)) (node (lf 119311039013061) (lf 1008919572671741998) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742795) (lf 936830092729516052) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 111057922768908) (lf 3293511) (lf 3293511))) (node (node (lf 12550643867) (lf 981902372551442448) (lf 12550643867) (lf 12550643867)) (node (lf 44535523155985) (lf 1135030259721961524) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980549875) (lf 122608700391480) (lf 16980549875) (lf 16980549875)) (node (lf 3375473) (lf 882803388063301674) (lf 3375473) (lf 3375473))) (node (node (lf 10994736874783047434250) (lf 7896125281440327368728) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 1008919579651211342) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599029) (lf 122609103339594) (lf 16980599029) (lf 16980599029)) (node (lf 1134990677303123992) (lf 118754504278072) (lf 1134990677303123992) (lf 1134990677303123992)))) (node (node (node (lf 5033517067) (lf 136352529055808) (lf 5033517067) (lf 5033517067)) (node (lf 532543) (lf 8043708243428550230044) (lf 532543) (lf 532543)) (node (lf 12987084341976450662480) (lf 7248535560) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3522845) (lf 909808493555515404) (lf 3522845) (lf 3522845))) (node (node (lf 10537312403) (lf 102258474074128) (lf 10537312403) (lf 10537312403)) (node (lf 113813212455051) (lf 100059853537332) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788191944845590604) (lf 122607492284454) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244369) (lf 7305712375291212873748) (lf 3244369) (lf 3244369))) (node (node (lf 270351) (lf 9150287705672744402968) (lf 270351) (lf 270351)) (node (lf 114912791199944) (lf 9150503894947532996662) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577880279) (lf 134148203995192) (lf 16577880279) (lf 16577880279)) (node (lf 3539321) (lf 945853783786094642) (lf 3539321) (lf 3539321))) (node (node (lf 133053122240658) (lf 9150566928849641881624) (lf 133053122240658) (lf 133053122240658)) (node (lf 1549304248956297240) (lf 8265069198701746569292) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2105567) (lf 1004421478253002834) (lf 2105567) (lf 2105567)) (node (lf 1116999920441557020) (lf 111057922768956) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 548869) (lf 107214866432052) (lf 9002947964452679057476) (lf 548869)) (node (lf 65424633258023) (lf 1134992876326207516) (lf 65424633258023) (lf 65424633258023)) (node (lf 9150593986187843141784) (lf 8265123247394833252438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8657838145) (lf 134155384815720) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301723143) (lf 1117004870861127756) (lf 5301723143) (lf 5301723143)) (node (lf 1459221259950268482) (lf 100059853537326) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1990891) (lf 114355585286156) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 4026990604) (lf 3522863) (lf 3522863))) (node (node (lf 1253401) (lf 136347495333904) (lf 1253401) (lf 1253401)) (node (lf 114912724082885) (lf 7516717108) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161132323209296) (lf 12818284586) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3440987) (lf 972858889278554132) (lf 3440987) (lf 3440987))) (node (node (lf 1564823) (lf 1116976278525083672) (lf 1564823) (lf 1564823)) (node (lf 1728709) (lf 136352864600128) (lf 1728709) (lf 1728709)) (node (lf 1153058410315284696) (lf 1004413780731969604) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 107214597963792) (lf 9002947954557074407474) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 1409392645) (lf 136347495456820) (lf 1409392645) (lf 1409392645)) (node (lf 66524816023577) (lf 837755296893321244) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101288605) (lf 14965792806) (lf 15101288605) (lf 15101288605)) (node (lf 3383707) (lf 909824986230177800) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 123158389456992) (lf 1812111379) (lf 1812111379)) (node (lf 118211393167559) (lf 123151745286190) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 122605478920212) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 936856480001851404) (lf 3522881) (lf 3522881))) (node (node (lf 118757994471572) (lf 113263120072720) (lf 118757994471572) (lf 118757994471572)) (node (lf 131405666967751) (lf 1008919572671742004) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 882810542271004722) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 882803388063301670) (lf 3309923) (lf 3309923))) (node (node (lf 15100813469) (lf 981868287690801176) (lf 15100813469) (lf 15100813469)) (node (lf 1761367) (lf 1117012562409111616) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 909835982755938374) (lf 16846250171) (lf 16846250171)) (node (lf 107212584779800) (lf 107759387836472) (lf 107212584779800) (lf 107212584779800)))) (node (node (node (lf 9739988966106397196292) (lf 13422321728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35738222026805) (lf 981894680399265820) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980222109) (lf 107758515421192) (lf 16980222109) (lf 16980222109)) (node (lf 3391763) (lf 115454224334856) (lf 3391763) (lf 3391763))) (node (node (lf 1220629) (lf 83570400100368) (lf 1220629) (lf 1220629)) (node (lf 118760746303684) (lf 117655261069358) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266859) (lf 972882532805312532) (lf 8255266859) (lf 8255266859)) (node (lf 3244363) (lf 114356189265932) (lf 3244363) (lf 3244363))) (node (node (lf 1286173) (lf 1008926169741606928) (lf 1286173) (lf 1286173)) (node (lf 62128917192781) (lf 837769590544482358) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147507) (lf 114362027737144) (lf 8121147507) (lf 8121147507)) (node (lf 3506545) (lf 118753161838634) (lf 3506545) (lf 3506545))) (node (node (lf 11142328850567594819598) (lf 9150503878454858579992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 1117010368754810966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056879) (lf 1099000918181838922) (lf 1056879) (lf 1056879)) (node (lf 107212853116956) (lf 891820483057057852) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 15944059559947) (lf 117661166649379) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564859) (lf 8043744272225569259548) (lf 1564859) (lf 1564859)) (node (lf 15101272273) (lf 105013292728332) (lf 15101272273) (lf 15101272273)) (node (lf 3490079) (lf 1098959680723648524) (lf 3490079) (lf 3490079))) (node (node (lf 1677910035) (lf 113254932529168) (lf 1677910035) (lf 1677910035)) (node (lf 8634058124478226456770) (lf 100063074762804) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 12818284582) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 801722104512135188) (lf 3195219) (lf 3195219))) (node (node (lf 221199) (lf 83567179055128) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 9298276005921082507318) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 122608700391484) (lf 16577650871) (lf 16577650871)) (node (lf 3391869) (lf 7969876243231931924530) (lf 3391869) (lf 3391869))) (node (node (lf 31339638579221) (lf 9298167903037351002136) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384921) (lf 9150548943038434689100) (lf 14564384921) (lf 14564384921)) (node (lf 2056415) (lf 122609640243282) (lf 2056415) (lf 2056415)) (node (lf 4295344163) (lf 115455700910140) (lf 4295344163) (lf 4295344163))))) (node (node (node (node (lf 286739) (lf 13423370292) (lf 909835983628353606) (lf 286739)) (node (lf 135252682399922) (lf 109961632186396) (lf 135252682399922) (lf 135252682399922)) (node (lf 67626072629275) (lf 1008923971792142422) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162371) (lf 3758194696) (lf 3162371) (lf 3162371))) (node (node (lf 113259295359110) (lf 113262784806990) (lf 113259295359110) (lf 113259295359110)) (node (lf 11953940561512599404548) (lf 1135007169977434158) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 118760074313740) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 7248216076) (lf 3424567) (lf 3424567))) (node (node (lf 18143619751945) (lf 100063074762768) (lf 18143619751945) (lf 18143619751945)) (node (lf 114362968260804) (lf 117661166649396) (lf 114362968260804) (lf 114362968260804)) (node (lf 7852679219) (lf 122608700391466) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 7527091320773662916632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16443400341) (lf 981896874993221696) (lf 16443400341) (lf 16443400341)) (node (lf 2056315) (lf 945863680263340100) (lf 2056315) (lf 2056315)) (node (lf 113262784528400) (lf 972875383026942002) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 1543577607) (lf 107214598045750) (lf 1543577607) (lf 1543577607)) (node (lf 33539064422427) (lf 8264979100320919928860) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980336845) (lf 134155384815679) (lf 16980336845) (lf 16980336845)) (node (lf 3293449) (lf 97863514603528) (lf 3293449) (lf 3293449))) (node (node (lf 5570256915) (lf 1135043458626453624) (lf 5570256915) (lf 5570256915)) (node (lf 118211393151111) (lf 112163608428590) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642341) (lf 122605479100436) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 107759387836428) (lf 3227973) (lf 3227973))) (node (node (lf 6107144219) (lf 138551887888400) (lf 6107144219) (lf 6107144219)) (node (lf 8781650092566125297862) (lf 117655261069364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867061) (lf 122607492726834) (lf 68727597867061) (lf 68727597867061)) (node (lf 3260777) (lf 115454224302118) (lf 3260777) (lf 3260777))) (node (node (lf 352291) (lf 1134990677303099416) (lf 352291) (lf 352291)) (node (lf 65426915254295) (lf 1135043453861691456) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926889558125) (lf 122608834904134) (lf 70926889558125) (lf 70926889558125)) (node (lf 918841536568459288) (lf 972888576092618808) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 1188963496839159812) (lf 112163272884288) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 68723570860085) (lf 7600977378459460927516) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 115455096930312) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 134148203708424) (lf 3293461) (lf 3293461))) (node (node (lf 29139004465157) (lf 85765396856848) (lf 29139004465157) (lf 29139004465157)) (node (lf 50033081294923) (lf 1117012562409111598) (lf 50033081294923) (lf 50033081294923)) (node (lf 137454927306954) (lf 122605479460884) (lf 137454927306954) (lf 137454927306954)) (node (lf 3391821) (lf 118754504278028) (lf 3391821) (lf 3391821))) (node (node (lf 85835946946058649289785356) (lf 702645107840745496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12396716473473078771788) (lf 1008906378532094006) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986896951) (lf 118760074313784) (lf 7986896951) (lf 7986896951)) (node (lf 3277173) (lf 936856480001851434) (lf 3277173) (lf 3277173))) (node (node (lf 63225878454323) (lf 927825093638864920) (lf 63225878454323) (lf 63225878454323)) (node (lf 1777753) (lf 1135026966287581274) (lf 1777753) (lf 1777753)) (node (lf 1007711) (lf 114362027933776) (lf 1007711) (lf 1007711)) (node (lf 918820090991108124) (lf 972885277557686332) (lf 918820090991108124) (lf 918820090991108124)))) (node (node (node (lf 42333143965709) (lf 123158725681248) (lf 42333143965709) (lf 42333143965709)) (node (lf 11806492703664705601568) (lf 9298167905236374257692) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 14965587980) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 107756703236108) (lf 3227943) (lf 3227943))) (node (node (lf 3691175955) (lf 7516569616) (lf 3691175955) (lf 3691175955)) (node (lf 8634058124478159274122) (lf 109963645501492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 122608700391462) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 891794094777892884) (lf 3359063) (lf 3359063))) (node (node (lf 778255) (lf 83570400280600) (lf 778255) (lf 778255)) (node (lf 63228026183699) (lf 1008908577555349562) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926621122665) (lf 118760074313788) (lf 70926621122665) (lf 70926621122665)) (node (lf 3506557) (lf 7748524321546269409330) (lf 3506557) (lf 3506557))) (node (node (lf 64324987412501) (lf 85765397004316) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441666201) (lf 1008918474234003532) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023615) (lf 118754504278079) (lf 2023615) (lf 2023615)) (node (lf 112163272884270) (lf 1098997064119550012) (lf 112163272884270) (lf 112163272884270))))) (node (node (node (node (lf 1597575) (lf 113262784528436) (lf 945870278205522000) (lf 1597575)) (node (lf 31339772813337) (lf 981870486713958428) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698569931) (lf 9298276023513268551766) (lf 14698569931) (lf 14698569931)) (node (lf 3227907) (lf 81367887151112) (lf 3227907) (lf 3227907))) (node (node (lf 18143082815497) (lf 1008923977362178134) (lf 18143082815497) (lf 18143082815497)) (node (lf 56630687948871) (lf 102262098051118) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 14966128652) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 111055640952844) (lf 3522875) (lf 3522875))) (node (node (lf 48932092846089) (lf 13422297104) (lf 48932092846089) (lf 48932092846089)) (node (lf 61028197556295) (lf 138551887888436) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 122610042732586) (lf 7718199347) (lf 7718199347)) (node (lf 3473761) (lf 9002902902068126203924) (lf 3473761) (lf 3473761))) (node (node (lf 6509830173) (lf 9150404799263056248856) (lf 6509830173) (lf 6509830173)) (node (lf 16443449541) (lf 1135019264605519936) (lf 16443449541) (lf 16443449541)) (node (lf 8389615675) (lf 1004421477313478724) (lf 8389615675) (lf 8389615675)) (node (lf 13087146000) (lf 114354578489400) (lf 13087146000) (lf 13087146000)))) (node (node (node (lf 4764852231) (lf 107214598438966) (lf 4764852231) (lf 4764852231)) (node (lf 67623924883483) (lf 109961632284700) (lf 67623924883483) (lf 67623924883483)) (node (lf 2072801) (lf 12818104328) (lf 2072801) (lf 2072801)) (node (lf 3293453) (lf 115454224302088) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 819738698689216528) (lf 10403094675) (lf 10403094675)) (node (lf 8486466157489704943750) (lf 1008918473160097838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361844068098150) (lf 891794096455729172) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162439) (lf 108858899480588) (lf 3162439) (lf 3162439))) (node (node (lf 6107389979) (lf 963883575726948368) (lf 6107389979) (lf 6107389979)) (node (lf 8781650092016033906830) (lf 1117012562409111604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 12818284600) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3195245) (lf 118753161871398) (lf 3195245) (lf 3195245))) (node (node (lf 56628003266567) (lf 109961364242456) (lf 56628003266567) (lf 56628003266567)) (node (lf 103366625961301253300994070) (lf 1117004871196672076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672658419772) (lf 1004418179181199434) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 1008913529116033048) (lf 1098992666072973368) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 5033271307) (lf 123158389325888) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311901) (lf 918820093407363100) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 12818645000) (lf 1827035) (lf 1827035)) (node (lf 3244315) (lf 81367618715660) (lf 3244315) (lf 3244315))) (node (node (lf 10182836929063844724740) (lf 1008892084880637968) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99740291179273090748661770) (lf 136347495825454) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662989) (lf 1099000914557960212) (lf 62129722662989) (lf 62129722662989)) (node (lf 3457359) (lf 81367887298580) (lf 3457359) (lf 3457359))) (node (node (lf 10478020865789331144716) (lf 7526974227183351070744) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 123709085573321) (lf 1008916279908368438) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130803) (lf 14966128696) (lf 16712130803) (lf 16712130803)) (node (lf 3408249) (lf 936846584397103154) (lf 3408249) (lf 3408249))) (node (node (lf 102816619585683) (lf 963853890657894424) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769369) (lf 138551887888496) (lf 66526963769369) (lf 66526963769369)) (node (lf 115457138689183988937637950) (lf 122609506025552) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 963877533110681628) (lf 909835981346619452) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 1171471) (lf 138551887888419) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 102258474123310) (lf 581699) (lf 581699)) (node (lf 942183) (lf 12818251788) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 134148203528204) (lf 3244331) (lf 3244331))) (node (node (lf 10268893331) (lf 4295393296) (lf 10268893331) (lf 10268893331)) (node (lf 42336231399437) (lf 1116994970222805044) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 122609640030246) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490135) (lf 972858889278521364) (lf 3490135) (lf 3490135))) (node (node (lf 1319055) (lf 837753097467363352) (lf 1319055) (lf 1319055)) (node (lf 12470512453668770955282) (lf 1135017069743407162) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024345) (lf 14966128700) (lf 70926621024345) (lf 70926621024345)) (node (lf 3441023) (lf 7674755359649806499890) (lf 3441023) (lf 3441023))) (node (node (lf 64325524299797) (lf 109961632137244) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101272217) (lf 8265105228598277226574) (lf 15101272217) (lf 15101272217)) (node (lf 8658067569) (lf 1098997069152944216) (lf 8658067569) (lf 8658067569)) (node (lf 123151745138723) (lf 7453376426261984362564) (lf 123151745138723) (lf 123151745138723)))))) (node (node (node (node (node (lf 90117) (lf 136352529055790) (lf 7969930296323065118788) (lf 90117)) (node (lf 65424767508519) (lf 1008892084880785436) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622395033) (lf 9150566958536455831630) (lf 123709622395033) (lf 123709622395033)) (node (lf 8658034753) (lf 14966161512) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154239499) (lf 981896882039767116) (lf 3154239499) (lf 3154239499)) (node (lf 1663171) (lf 7516618798) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 122608700391436) (lf 1925351) (lf 1925351)) (node (lf 3440943) (lf 134148203560972) (lf 3440943) (lf 3440943))) (node (node (lf 14429642899) (lf 119852807651344) (lf 14429642899) (lf 14429642899)) (node (lf 59928551661581) (lf 117653516058676) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 134153237332006) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342681) (lf 891794094777925652) (lf 3342681) (lf 3342681))) (node (node (lf 1564827) (lf 963853888912785432) (lf 1564827) (lf 1564827)) (node (lf 1777875) (lf 119860189937728) (lf 1777875) (lf 1777875)) (node (lf 113643749955258445145505848) (lf 891820484734795844) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 136352529055779) (lf 7748569357542543196210) (lf 136352529055779) (lf 136352529055779)))) (node (node (node (lf 872488965) (lf 123158389325876) (lf 1098992666073170000) (lf 872488965)) (node (lf 35737953542169) (lf 819740898383806492) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843419) (lf 9298276029010826690656) (lf 1843419) (lf 1843419)) (node (lf 3326211) (lf 4026875912) (lf 3326211) (lf 3326211))) (node (node (lf 10035389081661512712200) (lf 119859854573658) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12027736546106338197510) (lf 113254932676654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 134148203995148) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 7248248844) (lf 3440961) (lf 3440961))) (node (node (lf 972865490711134356) (lf 136347495432208) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 114912858300615) (lf 112157702848564) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 134148203995178) (lf 16577880275) (lf 16577880275)) (node (lf 3195235) (lf 1098959680724336660) (lf 3195235) (lf 3195235))) (node (node (lf 6509830161) (lf 918817891968090136) (lf 6509830161) (lf 6509830161)) (node (lf 2007189) (lf 117655261069376) (lf 2007189) (lf 2007189)) (node (lf 16846315739) (lf 1098986074036666436) (lf 16846315739) (lf 16846315739)) (node (lf 107212584681496) (lf 134148203708472) (lf 107212584681496) (lf 107212584681496)))) (node (node (node (lf 108861718642823) (lf 1008913531397734458) (lf 108861718642823) (lf 108861718642823)) (node (lf 1126004372998078618) (lf 1116978477548437532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2072781) (lf 14965735432) (lf 2072781) (lf 2072781)) (node (lf 3457297) (lf 108856349261832) (lf 3457297) (lf 3457297))) (node (node (lf 12013756563) (lf 963853888912556048) (lf 12013756563) (lf 12013756563)) (node (lf 972891882211819716) (lf 113257214492718) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315742763) (lf 1004417076045676564) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 1098989367538040844) (lf 3342663) (lf 3342663))) (node (node (lf 12550627475) (lf 1008923970718318608) (lf 12550627475) (lf 12550627475)) (node (lf 62128917192783) (lf 136347495825460) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980582645) (lf 108864469516344) (lf 16980582645) (lf 16980582645)) (node (lf 3441009) (lf 972875381952888874) (lf 3441009) (lf 3441009))) (node (node (lf 10994736881380117200906) (lf 8043699234030272217112) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804116164759) (lf 113263120351310) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050869) (lf 111057922941002) (lf 17249050869) (lf 17249050869)) (node (lf 1135014318682636312) (lf 1098997064119550008) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 13624270987) (lf 138551552344128) (lf 13624270987) (lf 13624270987)) (node (lf 516155) (lf 8265069172313467502620) (lf 516155) (lf 516155)) (node (lf 12987084341976450662432) (lf 14966161416) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3359007) (lf 936830091722391564) (lf 3359007) (lf 3359007))) (node (node (lf 10537345173) (lf 4295344144) (lf 10537345173) (lf 10537345173)) (node (lf 129207314784459) (lf 109963377033268) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 12818251814) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 7674647256766074994708) (lf 3293521) (lf 3293521))) (node (node (lf 516129) (lf 9297861658262689251352) (lf 516129) (lf 516129)) (node (lf 123159329751244) (lf 8265123229802647207990) (lf 123159329751244) (lf 123159329751244)) (node (lf 16577880247) (lf 134155384815672) (lf 16577880247) (lf 16577880247)) (node (lf 3187075) (lf 972875381952970802) (lf 3187075) (lf 3187075))) (node (node (lf 133053390676114) (lf 9298140881439586730008) (lf 133053390676114) (lf 133053390676114)) (node (lf 15101272279) (lf 927853680941187148) (lf 15101272279) (lf 15101272279)) (node (lf 2105535) (lf 115455701016658) (lf 2105535) (lf 2105535)) (node (lf 1135014318951071772) (lf 114356189265980) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 90119) (lf 4295393315) (lf 945863681135755332) (lf 90119)) (node (lf 93696104730989123407855638) (lf 819740897712701468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 981902374027870294) (lf 1794139) (lf 1794139)) (node (lf 17249050873) (lf 134153237332076) (lf 17249050873) (lf 17249050873))) (node (node (lf 5301985295) (lf 1135019269370642508) (lf 5301985295) (lf 5301985295)) (node (lf 1459208065340948484) (lf 1008906378532012078) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1925315) (lf 115455096930316) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 107756703383564) (lf 3162419) (lf 3162419))) (node (node (lf 13745439023113) (lf 138546787024912) (lf 13745439023113) (lf 13745439023113)) (node (lf 14027432139) (lf 136347495432244) (lf 14027432139) (lf 14027432139)) (node (lf 13577380161132188991568) (lf 14965768234) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3473755) (lf 81370840268820) (lf 3473755) (lf 3473755))) (node (node (lf 1826967) (lf 1134990677303001112) (lf 1826967) (lf 1826967)) (node (lf 2007251) (lf 138551887888448) (lf 2007251) (lf 2007251)) (node (lf 136905708437720) (lf 936856481008582724) (lf 136905708437720) (lf 136905708437720)) (node (lf 13086752784) (lf 7969939293626715226162) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 4630618117) (lf 138546787024931) (lf 4630618117) (lf 4630618117)) (node (lf 11511308765289750364184) (lf 900822190524940316) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1794253) (lf 14965792824) (lf 1794253) (lf 1794253)) (node (lf 3178761) (lf 936846584397053960) (lf 3178761) (lf 3178761))) (node (node (lf 3422724115) (lf 1117015865977405536) (lf 3422724115) (lf 3422724115)) (node (lf 127007486189767) (lf 7516717102) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 122605478952980) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 945863679390810124) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 119860189937680) (lf 1269787) (lf 1269787)) (node (lf 114912858267791) (lf 113257214492724) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 882803389875388466) (lf 16309182643) (lf 16309182643)) (node (lf 3178857) (lf 4026990630) (lf 3178857) (lf 3178857))) (node (node (lf 15100813465) (lf 1008889885857677336) (lf 15100813465) (lf 15100813465)) (node (lf 48934106587207) (lf 1117015860944044096) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 945864779774967878) (lf 16846119099) (lf 16846119099)) (node (lf 109964250251288) (lf 1098986069003108408) (lf 109964250251288) (lf 109964250251288)))) (node (node (node (lf 1188959098322862084) (lf 13423370304) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35738222026781) (lf 1008916278163537948) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266031079580) (lf 122608700391432) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3178773) (lf 118753161871368) (lf 3178773) (lf 3178773))) (node (node (lf 29138736029715) (lf 1116976278524854288) (lf 29138736029715) (lf 29138736029715)) (node (lf 118761216090310) (lf 1135024762163740718) (lf 118761216090310) (lf 118761216090310)) (node (lf 7181262891) (lf 972858889748545556) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 114356457701388) (lf 3260747) (lf 3260747))) (node (node (lf 15944730714125) (lf 119854284357648) (lf 15944730714125) (lf 15944730714125)) (node (lf 53331750395921) (lf 109963377115190) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147479) (lf 114355585286200) (lf 8121147479) (lf 8121147479)) (node (lf 3539313) (lf 134148203675690) (lf 3539313) (lf 3539313))) (node (node (lf 1466419) (lf 9298077831044803428376) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1135024767264325718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056863) (lf 945870277333106768) (lf 1056863) (lf 1056863)) (node (lf 878301993364799516) (lf 909834881834975292) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 42332338626571) (lf 117661167542358) (lf 42332338626571) (lf 42332338626571)) (node (lf 1564855) (lf 8265105201110486532124) (lf 1564855) (lf 1564855)) (node (lf 17248821457) (lf 81370235961356) (lf 17248821457) (lf 17248821457)) (node (lf 3522847) (lf 2818883596) (lf 3522847) (lf 3522847))) (node (node (lf 1677910023) (lf 117653515911184) (lf 1677910023) (lf 1677910023)) (node (lf 8043708269824413548682) (lf 1116992771199516724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 14965768230) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 9002812830075578630164) (lf 3227987) (lf 3227987))) (node (node (lf 778267) (lf 109961363701784) (lf 778267) (lf 778267)) (node (lf 63228026216531) (lf 109963645550650) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 108856349286460) (lf 2039929) (lf 2039929)) (node (lf 3416479) (lf 882803390479368242) (lf 3416479) (lf 3416479))) (node (node (lf 64325255864371) (lf 1116976278525575192) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709622509769) (lf 8265123241897275113548) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056383) (lf 1098993765584724050) (lf 2056383) (lf 2056383)) (node (lf 4496818222) (lf 115455969345596) (lf 4496818222) (lf 4496818222))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286732835) (lf 9002983994349209714758) (lf 77978150488493595035746308)) (node (lf 1107989974220161174) (lf 918820090991247388) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765696389844703002698) (lf 9150593984532266614870) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3187075) (lf 4026630152) (lf 3187075) (lf 3187075))) (node (node (lf 9346855575561) (lf 1117005970372755534) (lf 9346855575561) (lf 9346855575561)) (node (lf 13758963909) (lf 102258876825646) (lf 13758963909) (lf 13758963909)) (node (lf 7852597349) (lf 118753631862796) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 134148203675660) (lf 3506487) (lf 3506487))) (node (node (lf 31337759285257) (lf 1116992771199516688) (lf 31337759285257) (lf 31337759285257)) (node (lf 1695823) (lf 123158724870196) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 115461539381290) (lf 7986896979) (lf 7986896979)) (node (lf 3375457) (lf 7674728321559367811092) (lf 3375457) (lf 3375457))) (node (node (lf 2214830105) (lf 8043600154838469885976) (lf 2214830105) (lf 2214830105)) (node (lf 1777861) (lf 1008918473160097856) (lf 1777861) (lf 1777861)) (node (lf 8389615731) (lf 1004418178778546244) (lf 8389615731) (lf 8389615731)) (node (lf 117660831105040) (lf 9002983983354093436978) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 2617319431) (lf 109964250497078) (lf 2617319431) (lf 2617319431)) (node (lf 67624059232299) (lf 837755300114546716) (lf 67624059232299) (lf 67624059232299)) (node (lf 14698520733) (lf 12817891336) (lf 14698520733) (lf 14698520733)) (node (lf 3326217) (lf 1098976173398310920) (lf 3326217) (lf 3326217))) (node (node (lf 5570453523) (lf 702645106632753168) (lf 5570453523) (lf 5570453523)) (node (lf 8486466157489772093634) (lf 123158724870190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044900) (lf 882810540257738772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260741) (lf 1098986069003108364) (lf 3260741) (lf 3260741))) (node (node (lf 3959644179) (lf 927853678659469328) (lf 3959644179) (lf 3959644179)) (node (lf 8191291231262545068174) (lf 1135024762163740724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681444) (lf 105015306715186) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3309929) (lf 118753161838630) (lf 3309929) (lf 3309929))) (node (node (lf 417827) (lf 918844285347528728) (lf 417827) (lf 417827)) (node (lf 65426781003847) (lf 981896882375311436) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889492541) (lf 108858899685446) (lf 70926889492541) (lf 70926889492541)) (node (lf 927848735823216664) (lf 972891874627551288) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 1138699) (lf 113262784528448) (lf 1138699) (lf 1138699)) (node (lf 68723570860061) (lf 7896125283639350624284) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 122609640030216) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 936856480001851400) (lf 3326229) (lf 3326229))) (node (node (lf 83417800140907063963435012) (lf 837755296490422288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 58829979639883) (lf 123152819290158) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930667) (lf 81371108990996) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359055) (lf 7248609292) (lf 3359055) (lf 3359055))) (node (node (lf 10477894764999764770828) (lf 702645108243398680) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12396644407632502292496) (lf 100063074844726) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 118753631862840) (lf 7986798679) (lf 7986798679)) (node (lf 3309941) (lf 97860561862706) (lf 3309941) (lf 3309941))) (node (node (lf 63225878437907) (lf 9150512885654113337368) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769431) (lf 123158725001312) (lf 66526963769431) (lf 66526963769431)) (node (lf 974959) (lf 122609505992784) (lf 974959) (lf 974959)) (node (lf 918820090991370268) (lf 107759119401020) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 81000833945388945089052676) (lf 13423370352) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11806492703664705568800) (lf 1134992876326748188) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 12818137100) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 114354578309132) (lf 3309863) (lf 3309863))) (node (node (lf 3691175943) (lf 136347495284752) (lf 3691175943) (lf 3691175943)) (node (lf 1679437) (lf 918836583665713204) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 122608834625574) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 909808493555810324) (lf 3408215) (lf 3408215))) (node (node (lf 86441664369572614215221262) (lf 1116976278525034520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470512453668972421186) (lf 102262098100282) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 118753631862844) (lf 66528306077785) (lf 66528306077785)) (node (lf 3539325) (lf 7969885250431186681906) (lf 3539325) (lf 3539325))) (node (node (lf 33538930286613) (lf 819740897712652316) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043033) (lf 9150593979034708475980) (lf 136903762043033) (lf 136903762043033)) (node (lf 1958079) (lf 118760074477656) (lf 1958079) (lf 1958079)) (node (lf 113262784528430) (lf 7248609340) (lf 113262784528430) (lf 113262784528430))))) (node (node (node (node (lf 1204363) (lf 117660831105076) (lf 972891875701358672) (lf 1204363)) (node (lf 66524279136309) (lf 1008892084880834588) (lf 66524279136309) (lf 66524279136309)) (node (lf 16846119115) (lf 1008926170815397978) (lf 16846119115) (lf 16846119115)) (node (lf 3252619) (lf 1098959680723648520) (lf 3252619) (lf 3252619))) (node (node (lf 44531361882121) (lf 117660831318102) (lf 44531361882121) (lf 44531361882121)) (node (lf 47834057990151) (lf 1116994970222805038) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 12818677772) (lf 7852564549) (lf 7852564549)) (node (lf 3277117) (lf 114354578489356) (lf 3277117) (lf 3277117))) (node (node (lf 84628054252200188107210772) (lf 112155286831120) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 43435743043599) (lf 927853678659469364) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 12818645034) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 909808495837659156) (lf 3490145) (lf 3490145))) (node (node (lf 2214797329) (lf 837753097870065688) (lf 2214797329) (lf 2214797329)) (node (lf 14564237461) (lf 981897974504865856) (lf 14564237461) (lf 14564237461)) (node (lf 8255332443) (lf 107759119622212) (lf 8255332443) (lf 8255332443)) (node (lf 136352529055760) (lf 115454224334904) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 4764917767) (lf 1116999922186387510) (lf 4764917767) (lf 4764917767)) (node (lf 94905178124558541550665754) (lf 918820090991345692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843357) (lf 14965587976) (lf 1843357) (lf 1843357)) (node (lf 3326221) (lf 118753161838600) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 83567178874896) (lf 12013707411) (lf 12013707411)) (node (lf 114912455614661) (lf 112157702848558) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098148) (lf 1004411578487455764) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3211591) (lf 1098987168514752524) (lf 3211591) (lf 3211591))) (node (node (lf 85232590957988797898440714) (lf 981897974504865808) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1712209) (lf 1135026961187029044) (lf 1712209) (lf 1712209)) (node (lf 13724936101522781798452) (lf 14965768248) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3244397) (lf 6979813414) (lf 3244397) (lf 3244397))) (node (node (lf 10847144912193109418018) (lf 1117002668952191000) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 103367511432038939215151126) (lf 1135019269706186828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619388) (lf 972888576562495562) (lf 14020102025499227619388) (lf 14020102025499227619388)) (node (lf 107212585173016) (lf 972892974139195448) (lf 107212585173016) (lf 107212585173016)))) (node (node (node (lf 2885804043) (lf 13087146048) (lf 2885804043) (lf 2885804043)) (node (lf 68723570810909) (lf 9150503880653881835548) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 6980100104) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 81367887151116) (lf 3375389) (lf 3375389))) (node (node (lf 10182836931262867980292) (lf 1134992876326060048) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99740291233316286277107722) (lf 138546787516462) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 12818137126) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490127) (lf 81367618895892) (lf 3490127) (lf 3490127))) (node (node (lf 10478020867438799912972) (lf 7600761203478323494936) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 123709085556937) (lf 1117002670965456950) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 12818677816) (lf 16712130791) (lf 16712130791)) (node (lf 3424633) (lf 97863783088178) (lf 3424633) (lf 3424633))) (node (node (lf 133602945163411) (lf 9150548914451132366872) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248956297302) (lf 1135043458961997944) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2105595) (lf 1098992666073096272) (lf 2105595) (lf 2105595)) (node (lf 981891931620196380) (lf 108858631045180) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 1140973579) (lf 138551887888451) (lf 1140973579) (lf 1140973579)) (node (lf 614467) (lf 4295393326) (lf 614467) (lf 614467)) (node (lf 942187) (lf 14965735436) (lf 942187) (lf 942187)) (node (lf 3260715) (lf 107756703268876) (lf 3260715) (lf 3260715))) (node (node (lf 10268893319) (lf 13422198800) (lf 10268893319) (lf 10268893319)) (node (lf 59928551710733) (lf 1135009369000722484) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946257) (lf 122610042732582) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539287) (lf 81370840236052) (lf 3539287) (lf 3539287))) (node (node (lf 1564833) (lf 83567179104280) (lf 1564833) (lf 1564833)) (node (lf 14698602707) (lf 9150566947541339553850) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 12818677820) (lf 66527500640313) (lf 66527500640313)) (node (lf 3473791) (lf 7748542335944778924082) (lf 3473791) (lf 3473791))) (node (node (lf 11363716799950966136852) (lf 918820090991198236) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711885001) (lf 963883577471844430) (lf 16711885001) (lf 16711885001)) (node (lf 8658067553) (lf 1098997064119607384) (lf 8658067553) (lf 8658067553)) (node (lf 123151745310766) (lf 891820485607211076) (lf 123151745310766) (lf 123151745310766)))))) (node (node (node (node (node (lf 155653) (lf 138546786975779) (lf 936856481612562500) (lf 155653)) (node (lf 65424767508503) (lf 85769423536156) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930329) (lf 9298140911126400680014) (lf 136904298930329) (lf 136904298930329)) (node (lf 8657969249) (lf 134153237332072) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301723147) (lf 1008918479804039244) (lf 5301723147) (lf 5301723147)) (node (lf 1728707) (lf 136347495333934) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 111057050353676) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 97860293378060) (lf 3457327) (lf 3457327))) (node (node (lf 12282159239) (lf 123151745187856) (lf 12282159239) (lf 12282159239)) (node (lf 12249124497688531386380) (lf 119852807749684) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992464) (lf 134155384815654) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359067) (lf 936830091722719252) (lf 3359067) (lf 3359067))) (node (node (lf 1826971) (lf 1008889885857579032) (lf 1826971) (lf 1826971)) (node (lf 14564352197) (lf 123158724870208) (lf 14564352197) (lf 14564352197)) (node (lf 1153058410315284696) (lf 1004411581708681284) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 107212584452112) (lf 7969930286427460468786) (lf 107212584452112) (lf 107212584452112)))) (node (node (node (lf 1409359877) (lf 13087146036) (lf 1098992666073202768) (lf 1409359877)) (node (lf 66524816023605) (lf 7527091322972686172188) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101288653) (lf 1135043453861691504) (lf 15101288653) (lf 15101288653)) (node (lf 3350935) (lf 882803388063301640) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 1117012567442522202) (lf 1204243) (lf 1204243)) (node (lf 12027736550504384708614) (lf 117653516058670) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 134155384815628) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 134148203708428) (lf 3473729) (lf 3473729))) (node (node (lf 118757524684948) (lf 138546787123216) (lf 118757524684948) (lf 118757524684948)) (node (lf 131405666967755) (lf 1117004865827602484) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 134155384815658) (lf 16577880243) (lf 16577880243)) (node (lf 3228003) (lf 1098959680724369428) (lf 3228003) (lf 3228003))) (node (node (lf 6510092321) (lf 927825091357048856) (lf 6510092321) (lf 6510092321)) (node (lf 16443285653) (lf 1117010363385823296) (lf 16443285653) (lf 16443285653)) (node (lf 16846315707) (lf 1098986069003329604) (lf 16846315707) (lf 16846315707)) (node (lf 878301993096364056) (lf 936856480001851448) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 13745036271623) (lf 1116999922454822970) (lf 13745036271623) (lf 13745036271623)) (node (lf 137451705688218) (lf 1134992876326354972) (lf 137451705688218) (lf 137451705688218)) (node (lf 1679517) (lf 12818284552) (lf 1679517) (lf 1679517)) (node (lf 3490065) (lf 111055640952840) (lf 3490065) (lf 3490065))) (node (node (lf 14161240211) (lf 981868287690473488) (lf 14161240211) (lf 14161240211)) (node (lf 972891882211819716) (lf 1135020364117164078) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449960523) (lf 945837291984273428) (lf 7449960523) (lf 7449960523)) (node (lf 3162443) (lf 945870276460675084) (lf 3162443) (lf 3162443))) (node (node (lf 12550627467) (lf 117655261069328) (lf 12550627467) (lf 12550627467)) (node (lf 53331750412305) (lf 138546787516468) (lf 53331750412305) (lf 53331750412305)) (node (lf 138555110105330) (lf 122608834625592) (lf 138555110105330) (lf 138555110105330)) (node (lf 3457393) (lf 4026990634) (lf 3457393) (lf 3457393))) (node (node (lf 11142328850567594852390) (lf 8265060162915189489688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116066455) (lf 981902379933450326) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468946164) (lf 122609103372362) (lf 140754468946164) (lf 140754468946164)) (node (lf 85765396914204) (lf 134148204068920) (lf 85765396914204) (lf 85765396914204)))) (node (node (node (lf 13624369291) (lf 112163609403468) (lf 13624369291) (lf 13624369291)) (node (lf 516151) (lf 927827292662120476) (lf 516151) (lf 516151)) (node (lf 12987084341976450596896) (lf 134153237331976) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408159) (lf 81370839941132) (lf 3408159) (lf 3408159))) (node (node (lf 85772108734610) (lf 13422149648) (lf 85772108734610) (lf 85772108734610)) (node (lf 129207314800843) (lf 918834384642424884) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 14965735462) (lf 7584211051) (lf 7584211051)) (node (lf 3342673) (lf 7748434233061047418900) (lf 3342673) (lf 3342673))) (node (node (lf 778273) (lf 83566373748760) (lf 778273) (lf 778273)) (node (lf 123159329751240) (lf 9150593966940080570422) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781975) (lf 107764957872188) (lf 16577781975) (lf 16577781975)) (node (lf 3219847) (lf 7674728338052042227762) (lf 3219847) (lf 3219847))) (node (node (lf 1089973376620322962) (lf 1008889886931681304) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14564384969) (lf 8043744298613848326220) (lf 14564384969) (lf 14564384969)) (node (lf 2056439) (lf 122609640210514) (lf 2056439) (lf 2056439)) (node (lf 13086654510) (lf 114356457701436) (lf 13086654510) (lf 13086654510))))) (node (node (node (node (lf 155655) (lf 4496818228) (lf 972885278900027460) (lf 155655)) (node (lf 93696104730989123407757334) (lf 837755296490618908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 9150566962934502342742) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 134148204101727) (lf 17249018081) (lf 17249018081))) (node (node (lf 13892706443) (lf 963883583041880142) (lf 13892706443) (lf 13892706443)) (node (lf 11953940561512599404548) (lf 100063074762798) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 122609640030220) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 114354578456588) (lf 3424565) (lf 3424565))) (node (node (lf 31337759301641) (lf 100059853537296) (lf 31337759301641) (lf 31337759301641)) (node (lf 13758980293) (lf 138546787123252) (lf 13758980293) (lf 13758980293)) (node (lf 1990771) (lf 107764957872170) (lf 1990771) (lf 1990771)) (node (lf 3490139) (lf 81371108704276) (lf 3490139) (lf 3490139))) (node (node (lf 1564815) (lf 819738699360550936) (lf 1564815) (lf 1564815)) (node (lf 1728661) (lf 927853678659469376) (lf 1728661) (lf 1728661)) (node (lf 140754200477912) (lf 1004417079266902084) (lf 140754200477912) (lf 140754200477912)) (node (lf 13423370256) (lf 945853785262669874) (lf 13423370256) (lf 13423370256)))) (node (node (node (lf 4630683653) (lf 138546787147828) (lf 4630683653) (lf 4630683653)) (node (lf 1531963) (lf 7527109337371195686940) (lf 1531963) (lf 1531963)) (node (lf 2072795) (lf 118760074371160) (lf 2072795) (lf 2072795)) (node (lf 3211529) (lf 945853783786012680) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 1135030264486920288) (lf 5570207763) (lf 5570207763)) (node (lf 113812943986823) (lf 136347495432238) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 972885277557686284) (lf 3178821) (lf 3178821))) (node (node (lf 1946378259) (lf 123158724870160) (lf 1946378259) (lf 1946378259)) (node (lf 131405532717255) (lf 1135020364117164084) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 972882534818578482) (lf 2007157) (lf 2007157)) (node (lf 3211625) (lf 111055640920102) (lf 3211625) (lf 3211625))) (node (node (lf 123156108116120) (lf 83570400428056) (lf 123156108116120) (lf 123156108116120)) (node (lf 65426915254355) (lf 1135030259721961536) (lf 65426915254355) (lf 65426915254355)) (node (lf 2072701) (lf 972886377539240006) (lf 2072701) (lf 2072701)) (node (lf 918817891967852568) (lf 972886377069330488) (lf 918817891967852568) (lf 918817891967852568)))) (node (node (node (lf 1188963496369373188) (lf 112155286831139) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 68723839311931) (lf 109961632677916) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 114362027737096) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 6979813384) (lf 3195157) (lf 3195157))) (node (node (lf 29139004465171) (lf 1134990677302771728) (lf 29139004465171) (lf 29139004465171)) (node (lf 118761216090308) (lf 1008926169741606958) (lf 118761216090308) (lf 118761216090308)) (node (lf 16040943819) (lf 1004421474092253204) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 1098992666072973324) (lf 3293515) (lf 3293515))) (node (node (lf 18143888187405) (lf 123152819290128) (lf 18143888187405) (lf 18143888187405)) (node (lf 62127843418129) (lf 918834384642506806) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 122609640030264) (lf 8121147447) (lf 8121147447)) (node (lf 3178869) (lf 118753161871402) (lf 3178869) (lf 3178869))) (node (node (lf 32439284441139) (lf 8043708241229526974488) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 1008926176720978010) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007735) (lf 1004418179583852624) (lf 1007735) (lf 1007735)) (node (lf 107212853215260) (lf 936856480001851452) (lf 107212853215260) (lf 107212853215260)))) (node (node (node (lf 15944059559941) (lf 119860190797914) (lf 15944059559941) (lf 15944059559941)) (node (lf 11806492703664705601592) (lf 8265123215508996046876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101206689) (lf 122605478772748) (lf 15101206689) (lf 15101206689)) (node (lf 3162407) (lf 3758407692) (lf 3162407) (lf 3162407))) (node (node (lf 3691192343) (lf 119852807602192) (lf 3691192343) (lf 3691192343)) (node (lf 8634004080183119200394) (lf 1135007169977434164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 107764957872166) (lf 7449960527) (lf 7449960527)) (node (lf 3277139) (lf 81367887446036) (lf 3277139) (lf 3277139))) (node (node (lf 188431) (lf 918817891967942680) (lf 188431) (lf 188431)) (node (lf 50033618214931) (lf 918836583665762362) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393833) (lf 111057050353724) (lf 66528440393833) (lf 66528440393833)) (node (lf 3441021) (lf 9002893911361545863218) (lf 3441021) (lf 3441021))) (node (node (lf 33538661834773) (lf 1134990677303492632) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709622509721) (lf 981896876469731404) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023663) (lf 118754235899992) (lf 2023663) (lf 2023663)) (node (lf 13086752814) (lf 118754235842620) (lf 13086752814) (lf 13086752814))))) (node (node (node (node (lf 1138823) (lf 112155286855732) (lf 945866979670638666) (lf 1138823)) (node (lf 135252682399894) (lf 927827290380206108) (lf 135252682399894) (lf 135252682399894)) (node (lf 12765696389844703002650) (lf 9298167937122211463254) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195139) (lf 114354578096136) (lf 3195139) (lf 3195139))) (node (node (lf 44531361898509) (lf 1135020368882270286) (lf 44531361898509) (lf 44531361898509)) (node (lf 112163609419970) (lf 918836583665713198) (lf 112163609419970) (lf 112163609419970)) (node (lf 7047258181) (lf 12818645004) (lf 7047258181) (lf 7047258181)) (node (lf 3178809) (lf 107756703416332) (lf 3178809) (lf 3178809))) (node (node (lf 48929945329673) (lf 102258876825616) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535523139655) (lf 13422690356) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 122609640030250) (lf 8255332435) (lf 8255332435)) (node (lf 3408225) (lf 882786898073387028) (lf 3408225) (lf 3408225))) (node (node (lf 2214830097) (lf 8264961083723387158552) (lf 2214830097) (lf 2214830097)) (node (lf 2007257) (lf 112157702848576) (lf 2007257) (lf 2007257)) (node (lf 8389615723) (lf 972885277557686335) (lf 8389615723) (lf 8389615723)) (node (lf 119859854393360) (lf 107756703416376) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 4764803079) (lf 918841538581725238) (lf 4764803079) (lf 4764803079)) (node (lf 32439015923739) (lf 9150422815860589019164) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980336797) (lf 6375440392) (lf 16980336797) (lf 16980336797)) (node (lf 3178765) (lf 4026990600) (lf 3178765) (lf 3178765))) (node (node (lf 82814444134824463330082835) (lf 83565970915344) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7896134315035445444742) (lf 138551887888430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621357445551800420) (lf 882786897200971796) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293509) (lf 909835981346619404) (lf 3293509) (lf 3293509))) (node (node (lf 6107127827) (lf 1008918473160097808) (lf 6107127827) (lf 6107127827)) (node (lf 8781650092566125297806) (lf 1008926169741606964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676557187077582389300) (lf 122607492759602) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3342697) (lf 134148203675686) (lf 3342697) (lf 3342697))) (node (node (lf 30239724199943) (lf 963880281621315608) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834326425623) (lf 1008918480139583564) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366077) (lf 1098987168514957382) (lf 68727329366077) (lf 68727329366077)) (node (lf 963877532842246168) (lf 114356189265976) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 1812045835) (lf 117660831105088) (lf 1812045835) (lf 1812045835)) (node (lf 35738221977629) (lf 8043699236229295472668) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 118753631862792) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 114356457701384) (lf 3424537) (lf 3424537))) (node (node (lf 10182728842672787832836) (lf 85766202163216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99740291233317385855918146) (lf 1117015860944044078) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 122605479493652) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408207) (lf 134148204101644) (lf 3408207) (lf 3408207))) (node (node (lf 10478020867438799962132) (lf 6715317487938654404632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12396716473473078755344) (lf 1116992771199598646) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986798647) (lf 122610042732600) (lf 7986798647) (lf 7986798647)) (node (lf 3252619) (lf 882803388063350834) (lf 3252619) (lf 3252619))) (node (node (lf 92487031301390908245950482) (lf 9298086838244058185752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348761) (lf 1117015866312949856) (lf 53332287348761) (lf 53332287348761)) (node (lf 974943) (lf 114362027966544) (lf 974943) (lf 974943)) (node (lf 918841536836894748) (lf 107759387836476) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 9887797105876965343236) (lf 136352864600099) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1597507) (lf 9298275991627431346204) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 14965620748) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 6979633164) (lf 3162411) (lf 3162411))) (node (node (lf 5838659591) (lf 138546786975760) (lf 5838659591) (lf 5838659591)) (node (lf 59928820162635) (lf 1008908577555300404) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 122609103093798) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 936830091722686484) (lf 3424599) (lf 3424599))) (node (node (lf 1319067) (lf 1134990677302951960) (lf 1319067) (lf 1319067)) (node (lf 12470404365078690807826) (lf 1116994970222854202) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 6979838012) (lf 66528306077753) (lf 66528306077753)) (node (lf 3359103) (lf 891810589734125618) (lf 3359103) (lf 3359103))) (node (node (lf 64325524332597) (lf 837755296490569756) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101272265) (lf 1135019264605814860) (lf 15101272265) (lf 15101272265)) (node (lf 9445859000902036996286) (lf 118754504335448) (lf 9445859000902036996286) (lf 9445859000902036996286)) (node (lf 117660831105070) (lf 134148204068924) (lf 117660831105070) (lf 117660831105070))))) (node (node (node (node (lf 1597579) (lf 119859854393396) (lf 972891875969794128) (lf 1597579)) (node (lf 35737953558553) (lf 85769423585308) (lf 35737953558553) (lf 35737953558553)) (node (lf 14698504347) (lf 9150593986731289870426) (lf 14698504347) (lf 14698504347)) (node (lf 3285391) (lf 4026843144) (lf 3285391) (lf 3285391))) (node (node (lf 10035389073414974177288) (lf 1117010368419266646) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 56630687883271) (lf 1135009369000722478) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 7248535564) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 115454224334860) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210760) (lf 113254932676624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 61028197556239) (lf 963882476215304244) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 14966128682) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 936830093601931284) (lf 3514795) (lf 3514795))) (node (node (lf 4362346521) (lf 7527109335172172431384) (lf 4362346521) (lf 4362346521)) (node (lf 16443449493) (lf 1117005965339246656) (lf 16443449493) (lf 16443449493)) (node (lf 8255332411) (lf 122608700686404) (lf 8255332411) (lf 8255332411)) (node (lf 138551552344080) (lf 118753161871416) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 4765048839) (lf 1135014320695902262) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558541550600218) (lf 963856087936139292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980385997) (lf 12818137096) (lf 16980385997) (lf 16980385997)) (node (lf 3375377) (lf 7248216072) (lf 3375377) (lf 3375377))) (node (node (lf 14161191059) (lf 109961363521552) (lf 14161191059) (lf 14161191059)) (node (lf 119310502125765) (lf 1117004865827602478) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 945866977925742604) (lf 3227975) (lf 3227975))) (node (node (lf 10537361555) (lf 1008919572671741968) (lf 10537361555) (lf 10537361555)) (node (lf 53331750412365) (lf 123152819290164) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724936103172250566708) (lf 107764957872184) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3342701) (lf 134148203708454) (lf 3342701) (lf 3342701))) (node (node (lf 10847144907794593103878) (lf 1135017067461705752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215052822) (lf 963883583377424462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227553852) (lf 1004421477716131914) (lf 14020102025499227553852) (lf 14020102025499227553852)) (node (lf 1116999920173121560) (lf 1098993765584617528) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 5033287691) (lf 136347495432227) (lf 5033287691) (lf 5033287691)) (node (lf 11658900734477227950108) (lf 9298077833243826683932) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827023) (lf 14966128648) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 882786895388639244) (lf 3391773) (lf 3391773))) (node (node (lf 10182836931263069331460) (lf 3490037776) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 99740291233317385788735498) (lf 1135043453861691438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 14965620774) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539279) (lf 1098959680723828756) (lf 3539279) (lf 3539279))) (node (node (lf 87971467575444) (lf 8264843990133075312664) (lf 87971467575444) (lf 87971467575444)) (node (lf 1008921229322191048) (lf 1135017069474971702) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130775) (lf 14966161464) (lf 16712130775) (lf 16712130775)) (node (lf 3449251) (lf 882803388063383602) (lf 3449251) (lf 3449251))) (node (node (lf 102266796662930) (lf 9298122867041077215256) (lf 102266796662930) (lf 102266796662930)) (node (lf 1549291054346977304) (lf 7896134317226884448332) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2105591) (lf 972892981051457618) (lf 2105591) (lf 2105591)) (node (lf 1008913529384468508) (lf 1098987168514752572) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 1140973575) (lf 138551888470140) (lf 1140973575) (lf 1140973575)) (node (lf 680003) (lf 13422198830) (lf 680003) (lf 680003)) (node (lf 876611) (lf 12818284556) (lf 876611) (lf 876611)) (node (lf 3309867) (lf 118753161723916) (lf 3309867) (lf 3309867))) (node (node (lf 12282175639) (lf 112155286732816) (lf 12282175639) (lf 12282175639)) (node (lf 59928820162629) (lf 13422297140) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913489) (lf 14966128678) (lf 62129856913489) (lf 62129856913489)) (node (lf 3178841) (lf 81371108671508) (lf 3178841) (lf 3178841))) (node (node (lf 1826977) (lf 109961363750936) (lf 1826977) (lf 1826977)) (node (lf 16309215443) (lf 9298167921729048674362) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943320) (lf 14966161468) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3506559) (lf 7969903264829696196658) (lf 3506559) (lf 3506559))) (node (node (lf 1499191) (lf 927827290380156956) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 9150548944137946316878) (lf 14564270233) (lf 14564270233)) (node (lf 8658067521) (lf 1099000919121363032) (lf 8658067521) (lf 8658067521)) (node (lf 123158389325870) (lf 7748542345840383574084) (lf 123158389325870) (lf 123158389325870)))))) (node (node (node (node (node (lf 286725) (lf 107214597963828) (lf 936856481880997956) (lf 286725)) (node (lf 30239992635415) (lf 1116978477548290076) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903761928345) (lf 1008919573745631310) (lf 136903761928345) (lf 136903761928345)) (node (lf 8657969217) (lf 134148204068959) (lf 8657969217) (lf 8657969217))) (node (node (lf 3154239495) (lf 112163273179212) (lf 3154239495) (lf 3154239495)) (node (lf 1613893) (lf 138546787024942) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 114362027737100) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 97860561813516) (lf 3506479) (lf 3506479))) (node (node (lf 14429905047) (lf 7516618768) (lf 14429905047) (lf 14429905047)) (node (lf 12249124497688531337228) (lf 123151745286196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577380161132323242064) (lf 12818251818) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3391835) (lf 945837291111677972) (lf 3391835) (lf 3391835))) (node (node (lf 1237135) (lf 83570400329752) (lf 1237135) (lf 1237135)) (node (lf 14564352149) (lf 13422690368) (lf 14564352149) (lf 14564352149)) (node (lf 140754200477940) (lf 909834883244310596) (lf 140754200477940) (lf 140754200477940)) (node (lf 13086654480) (lf 936846586007912498) (lf 13086654480) (lf 13086654480)))) (node (node (node (lf 4630585349) (lf 136347495333923) (lf 134148204101736) (lf 4630585349)) (node (lf 66524279119897) (lf 9297978754052024352796) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980386011) (lf 122605479125012) (lf 16980386011) (lf 16980386011)) (node (lf 3482023) (lf 891810587452260360) (lf 3482023) (lf 3482023))) (node (node (lf 1543675923) (lf 1135026965952036954) (lf 1543675923) (lf 1543675923)) (node (lf 98531217821735768159698950) (lf 119852807749678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 105013292875796) (lf 7986798631) (lf 7986798631)) (node (lf 3506497) (lf 891820483057057804) (lf 3506497) (lf 3506497))) (node (node (lf 118757994471574) (lf 112163608428560) (lf 118757994471574) (lf 118757994471574)) (node (lf 114912858300559) (lf 1135019264605519924) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 122607492333618) (lf 16846315731) (lf 16846315731)) (node (lf 3260771) (lf 97860561813542) (lf 3260771) (lf 3260771))) (node (node (lf 10805813401) (lf 963853888912883736) (lf 10805813401) (lf 10805813401)) (node (lf 1098997070428668052) (lf 1008926169741606976) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16846250203) (lf 1099000917779185732) (lf 16846250203) (lf 16846250203)) (node (lf 878304192119652376) (lf 972885277557686328) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 13745036271621) (lf 13422297123) (lf 13745036271621) (lf 13745036271621)) (node (lf 1126004372998078618) (lf 918844285615964188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2072733) (lf 107764957872136) (lf 2072733) (lf 2072733)) (node (lf 3522833) (lf 114354578489352) (lf 3522833) (lf 3522833))) (node (node (lf 14161436819) (lf 1008889885857349648) (lf 14161436819) (lf 14161436819)) (node (lf 114362699792580) (lf 1008923970718318638) (lf 114362699792580) (lf 114362699792580)) (node (lf 8255266891) (lf 1004418175557320724) (lf 8255266891) (lf 8255266891)) (node (lf 3195211) (lf 972891874627551244) (lf 3195211) (lf 3195211))) (node (node (lf 14698373275) (lf 1117010363385823248) (lf 14698373275) (lf 14698373275)) (node (lf 62127843434513) (lf 1135043453861691444) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 122609103093816) (lf 2023543) (lf 2023543)) (node (lf 3482023) (lf 114354578456618) (lf 3482023) (lf 3482023))) (node (node (lf 11142328850567594852366) (lf 918817894384107544) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 1008923977697722454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056891) (lf 1098989367538212938) (lf 1056891) (lf 1056891)) (node (lf 85766403686428) (lf 134148204101688) (lf 85766403686428) (lf 85766403686428)))) (node (node (node (lf 111061010333835) (lf 113263121031246) (lf 111061010333835) (lf 111061010333835)) (node (lf 516143) (lf 9298086840443081441308) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 134148203995144) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3473695) (lf 81371108376588) (lf 3473695) (lf 3473695))) (node (node (lf 1237015) (lf 112155286683664) (lf 1237015) (lf 1237015)) (node (lf 120410416439435) (lf 1008906378532012084) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 4228349990) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 7969795161945964691476) (lf 3162451) (lf 3162451))) (node (node (lf 221207) (lf 819738698689396760) (lf 221207) (lf 221207)) (node (lf 123159329734856) (lf 1116992771199991862) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781943) (lf 107758515421244) (lf 16577781943) (lf 16577781943)) (node (lf 3375485) (lf 7748515314347014651954) (lf 3375485) (lf 3375485))) (node (node (lf 33538930286643) (lf 9150593950447406153752) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885015) (lf 8265105227498765598796) (lf 16711885015) (lf 16711885015)) (node (lf 2056431) (lf 115455969452114) (lf 2056431) (lf 2056431)) (node (lf 107214597963822) (lf 1098992666072973372) (lf 107214597963822) (lf 107214597963822))))) (node (node (node (node (lf 155659) (lf 13086752820) (lf 1098986069003436100) (lf 155659)) (node (lf 104465887019158) (lf 85766202359836) (lf 104465887019158) (lf 104465887019158)) (node (lf 67626072694811) (lf 9298140915524447191126) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304157634784) (lf 134155384815724) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 13892706439) (lf 1008919579315667022) (lf 13892706439) (lf 13892706439)) (node (lf 1459221259480481796) (lf 1116992771199516718) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 133056612319426) (lf 118753161895948) (lf 133056612319426) (lf 133056612319426)) (node (lf 3359031) (lf 118753161838604) (lf 3359031) (lf 3359031))) (node (node (lf 48929945346057) (lf 109963377033232) (lf 48929945346057) (lf 48929945346057)) (node (lf 14027432133) (lf 112163608428596) (lf 14027432133) (lf 14027432133)) (node (lf 7852679251) (lf 107758515421226) (lf 7852679251) (lf 7852679251)) (node (lf 3539291) (lf 1098959680723976212) (lf 3539291) (lf 3539291))) (node (node (lf 1826959) (lf 900819991233216536) (lf 1826959) (lf 1826959)) (node (lf 14161584277) (lf 963882476215304256) (lf 14161584277) (lf 14161584277)) (node (lf 140754200461528) (lf 945863686705791044) (lf 140754200461528) (lf 140754200461528)) (node (lf 112163272884240) (lf 9002956961756329164850) (lf 112163272884240) (lf 112163272884240)))) (node (node (node (lf 1105927) (lf 138551552344116) (lf 1105927) (lf 1105927)) (node (lf 33539064487979) (lf 7600896313666168111132) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794205) (lf 14966128703) (lf 1794205) (lf 1794205)) (node (lf 3227913) (lf 972875381952888840) (lf 3227913) (lf 3227913))) (node (node (lf 3422773267) (lf 136352529055856) (lf 3422773267) (lf 3422773267)) (node (lf 127008023109831) (lf 138546787123246) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 122605479067668) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 107759119400972) (lf 3195205) (lf 3195205))) (node (node (lf 3959660571) (lf 13422690320) (lf 3959660571) (lf 3959660571)) (node (lf 113813078204559) (lf 1008923970718318644) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 105015306682418) (lf 68727597867123) (lf 68727597867123)) (node (lf 3228009) (lf 114354578456614) (lf 3228009) (lf 3228009))) (node (node (lf 319523) (lf 1116976278525181976) (lf 319523) (lf 319523)) (node (lf 48934106587159) (lf 136347495825472) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084845) (lf 108858631249990) (lf 68727732084845) (lf 68727732084845)) (node (lf 918817891968114712) (lf 1098987168514752568) (lf 918817891968114712) (lf 918817891968114712)))) (node (node (node (lf 1188963496839159814) (lf 112155286855744) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33539064504349) (lf 1135017067730141212) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 114355585286152) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 7248248840) (lf 3277077) (lf 3277077))) (node (node (lf 29139004497941) (lf 85764994203664) (lf 29139004497941) (lf 29139004497941)) (node (lf 1663051) (lf 119854284357678) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 81370840555540) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 115455969345548) (lf 3342667) (lf 3342667))) (node (node (lf 33537050976269) (lf 1117015860944044048) (lf 33537050976269) (lf 33537050976269)) (node (lf 62128917192721) (lf 981884780365217846) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896983) (lf 118753161895992) (lf 7986896983) (lf 7986896983)) (node (lf 3195253) (lf 6979813418) (lf 3195253) (lf 3195253))) (node (node (lf 30240126951443) (lf 8265069170114444247064) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798001593970114710) (lf 119860190117978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 972891875097378896) (lf 1007727) (lf 1007727)) (node (lf 109964250284060) (lf 945863679390810172) (lf 109964250284060) (lf 109964250284060)))) (node (node (node (lf 42332338626565) (lf 123158724870179) (lf 42332338626565) (lf 42332338626565)) (node (lf 96718788228421268288241696) (lf 1008892085954936860) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397715736690848) (lf 12818104332) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211559) (lf 4026843148) (lf 3211559) (lf 3211559))) (node (node (lf 5838675991) (lf 123151745138704) (lf 5838675991) (lf 5838675991)) (node (lf 8634058123378647646346) (lf 102258876825652) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449927727) (lf 107758515421222) (lf 7449927727) (lf 7449927727)) (node (lf 3342675) (lf 882786895388934164) (lf 3342675) (lf 3342675))) (node (node (lf 516111) (lf 1008889885857529880) (lf 516111) (lf 516111)) (node (lf 63227757748243) (lf 963872580610555962) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440295481) (lf 122609103093820) (lf 66528440295481) (lf 66528440295481)) (node (lf 3473789) (lf 7453376416366379712562) (lf 3473789) (lf 3473789))) (node (node (lf 64325524299827) (lf 9298275989428408090648) (lf 64325524299827) (lf 64325524299827)) (node (lf 136903762043081) (lf 9298140910026889052236) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023647) (lf 122610042863704) (lf 2023647) (lf 2023647)) (node (lf 13423370286) (lf 118754504278076) (lf 13423370286) (lf 13423370286))))) (node (node (node (node (lf 1204359) (lf 112163272884276) (lf 1098989367538319434) (lf 1204359)) (node (lf 35737953558581) (lf 963856087936040988) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696389844702937114) (lf 1117010363386036310) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3219847) (lf 81367618715656) (lf 3219847) (lf 3219847))) (node (node (lf 44531361898505) (lf 981902379597906006) (lf 44531361898505) (lf 44531361898505)) (node (lf 1630279) (lf 1008908577555300398) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 6980100108) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 108856349261836) (lf 3359035) (lf 3359035))) (node (node (lf 48932092846101) (lf 102262098051088) (lf 48932092846101) (lf 48932092846101)) (node (lf 61028331806791) (lf 136352864600116) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255332403) (lf 118760074313770) (lf 8255332403) (lf 8255332403)) (node (lf 3440993) (lf 9002893894868871446548) (lf 3440993) (lf 3440993))) (node (node (lf 4362346525) (lf 819738702581776408) (lf 4362346525) (lf 4362346525)) (node (lf 1777813) (lf 1117004865827602496) (lf 1777813) (lf 1777813)) (node (lf 8389615707) (lf 972885278027612228) (lf 8389615707) (lf 8389615707)) (node (lf 123158389325840) (lf 108856349261880) (lf 123158389325840) (lf 123158389325840)))) (node (node (node (lf 2617368583) (lf 1008913531129298998) (lf 2617368583) (lf 2617368583)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843405) (lf 122605478772744) (lf 1843405) (lf 1843405)) (node (lf 3244301) (lf 107756703383560) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 83566373568528) (lf 10134659219) (lf 10134659219)) (node (lf 8486430125394151096454) (lf 981896874993221678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843598311524) (lf 1004410478975811604) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342661) (lf 108858631045132) (lf 3342661) (lf 3342661))) (node (node (lf 6107127819) (lf 112157702848528) (lf 6107127819) (lf 6107127819)) (node (lf 8781650092566125265038) (lf 119854284357684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681396) (lf 1099000916571226162) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3178861) (lf 115454224334886) (lf 3178861) (lf 3178861))) (node (node (lf 56628540203047) (lf 1008916277895102488) (lf 56628540203047) (lf 56628540203047)) (node (lf 65426781003799) (lf 112163608723532) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025499227619436) (lf 945866978798223434) (lf 14020102025499227619436) (lf 14020102025499227619436)) (node (lf 981891931351760920) (lf 114356457701432) (lf 981891931351760920) (lf 981891931351760920)))) (node (node (node (lf 2885787659) (lf 119859854393408) (lf 2885787659) (lf 2885787659)) (node (lf 68723839311925) (lf 8265060165114212745244) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 122610042732552) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 81366679191564) (lf 3490073) (lf 3490073))) (node (node (lf 10182836931263069331474) (lf 918820090991050768) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 99739700883462732043010058) (lf 1135030259721961518) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930661) (lf 1098959680724262932) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440975) (lf 81367618863124) (lf 3440975) (lf 3440975))) (node (node (lf 10478020867438799962124) (lf 702645109048705048) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912858317001) (lf 1135007169977516086) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986667575) (lf 12818645048) (lf 7986667575) (lf 7986667575)) (node (lf 3375481) (lf 891810587452309554) (lf 3375481) (lf 3375481))) (node (node (lf 92487031319405306755432466) (lf 8265105198911463276568) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882073) (lf 1135030264822464608) (lf 66526426882073) (lf 66526426882073)) (node (lf 909407) (lf 114356457824336) (lf 909407) (lf 909407)) (node (lf 927848736091652124) (lf 1098986069003108412) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 9887797112474035109892) (lf 136352865214584) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 565315) (lf 100059182432302) (lf 565315) (lf 565315)) (node (lf 876647) (lf 105015306240012) (lf 876647) (lf 876647)) (node (lf 3195179) (lf 7248068620) (lf 3195179) (lf 3195179))) (node (node (lf 5838921751) (lf 100059182432272) (lf 5838921751) (lf 5838921751)) (node (lf 59928551710789) (lf 102262098051124) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877774) (lf 122609505796134) (lf 131407344877774) (lf 131407344877774)) (node (lf 3473751) (lf 945837291111645204) (lf 3473751) (lf 3473751))) (node (node (lf 1319063) (lf 819738698689445912) (lf 1319063) (lf 1319063)) (node (lf 12470512451469747699730) (lf 1135009369000771642) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 12818645052) (lf 66528305946681) (lf 66528305946681)) (node (lf 3383707) (lf 9002902918560800620594) (lf 3383707) (lf 3383707))) (node (node (lf 64325255864341) (lf 85766202310684) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950553) (lf 8043744299713359953998) (lf 16711950553) (lf 16711950553)) (node (lf 8658067577) (lf 122610042896472) (lf 8658067577) (lf 8658067577)) (node (lf 119859854393390) (lf 134148204101692) (lf 119859854393390) (lf 119859854393390))))) (node (node (node (node (lf 1597587) (lf 123151745187875) (lf 9002983999846767853648) (lf 1597587)) (node (lf 66524816023607) (lf 1116978477548339228) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 9298167939321234718810) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 97859890659336) (lf 3293443) (lf 3293443))) (node (node (lf 10035389081661512728588) (lf 1135024766928781398) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12027736550504854511682) (lf 13422297134) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 14966161420) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 118753161871372) (lf 3375425) (lf 3375425))) (node (node (lf 87971199107220) (lf 123151745286160) (lf 87971199107220) (lf 87971199107220)) (node (lf 100949364644900102929465358) (lf 981896874993221684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 12818677802) (lf 16443662547) (lf 16443662547)) (node (lf 3539297) (lf 9002947938064399990804) (lf 3539297) (lf 3539297))) (node (node (lf 6509830169) (lf 9297996766251510611992) (lf 6509830169) (lf 6509830169)) (node (lf 2007237) (lf 981902372551442496) (lf 2007237) (lf 2007237)) (node (lf 8255135803) (lf 107759388057668) (lf 8255135803) (lf 8255135803)) (node (lf 878287699444989976) (lf 6979813432) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 13355835527) (lf 107214866481210) (lf 13355835527) (lf 13355835527)) (node (lf 104466155454618) (lf 1008892084880932892) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101173917) (lf 105015306240008) (lf 15101173917) (lf 15101173917)) (node (lf 3408145) (lf 134148203675656) (lf 3408145) (lf 3408145))) (node (node (lf 12013723795) (lf 918817891967762448) (lf 12013723795) (lf 12013723795)) (node (lf 119311039013063) (lf 1135019264605519918) (lf 119311039013063) (lf 119311039013063)) (node (lf 8255283307) (lf 1004413777510744084) (lf 8255283307) (lf 8255283307)) (node (lf 3260743) (lf 111057654333452) (lf 3260743) (lf 3260743))) (node (node (lf 10537361547) (lf 113257214492688) (lf 10537361547) (lf 10537361547)) (node (lf 62127843434573) (lf 1117015860944044084) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114419) (lf 107758515421240) (lf 16712114419) (lf 16712114419)) (node (lf 3285391) (lf 936856480001851430) (lf 3285391) (lf 3285391))) (node (node (lf 10847144912192639614982) (lf 7600977376260437671960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311441748167) (lf 981897981886939214) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025498824900668) (lf 111057654505546) (lf 14020102025498824900668) (lf 14020102025498824900668)) (node (lf 1134990677302861848) (lf 118754235842616) (lf 1134990677302861848) (lf 1134990677302861848)))) (node (node (node (lf 2885902347) (lf 136347495456832) (lf 2885902347) (lf 2885902347)) (node (lf 1564735) (lf 7896134290838605381660) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 12818677768) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 891794094777597964) (lf 3490077) (lf 3490077))) (node (node (lf 10268876947) (lf 100059182383120) (lf 10268876947) (lf 10268876947)) (node (lf 129206509478091) (lf 837769590141796404) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429734148749317144652) (lf 105015306240038) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211601) (lf 7231925398996240449556) (lf 3211601) (lf 3211601))) (node (node (lf 270363) (lf 702645112269930520) (lf 270363) (lf 270363)) (node (lf 1008921229322191048) (lf 7896125297933001785398) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130743) (lf 134153237332024) (lf 16712130743) (lf 16712130743)) (node (lf 3506553) (lf 891810587452342322) (lf 3506553) (lf 3506553))) (node (node (lf 133053390700723) (lf 8265123213309972791320) (lf 133053390700723) (lf 133053390700723)) (node (lf 1549304248486510616) (lf 8043708269816829296716) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2105583) (lf 972892974609006674) (lf 2105583) (lf 2105583)) (node (lf 107212853608476) (lf 945866977925742652) (lf 107212853608476) (lf 107212853608476)))) (node (node (node (lf 3154255887) (lf 927853686511222860) (lf 3154255887) (lf 3154255887)) (node (lf 1614019) (lf 112155286732846) (lf 1614019) (lf 1614019)) (node (lf 942115) (lf 107764957872140) (lf 942115) (lf 942115)) (node (lf 3326251) (lf 6979665932) (lf 3326251) (lf 3326251))) (node (node (lf 14429659287) (lf 113254932578320) (lf 14429659287) (lf 14429659287)) (node (lf 44535388872717) (lf 112155286831156) (lf 44535388872717) (lf 44535388872717)) (node (lf 70926084186217) (lf 12818677798) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211609) (lf 1098959680723943444) (lf 3211609) (lf 3211609))) (node (node (lf 1269911) (lf 918817891967991832) (lf 1269911) (lf 1269911)) (node (lf 14430134419) (lf 112163608428608) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 134148203995196) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3539327) (lf 909824988243640370) (lf 3539327) (lf 3539327))) (node (node (lf 31339772796967) (lf 963856087935991836) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 8265123242996786741326) (lf 16711884953) (lf 16711884953)) (node (lf 8658034801) (lf 12818677864) (lf 8658034801) (lf 8658034801)) (node (lf 7516569635) (lf 9002920942854914785348) (lf 7516569635) (lf 7516569635)))))))
set_option maxRecDepth 524288 in
private def p25141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40ba846c1990e3e0554330c6ab0cc142060d29080a11716841204467889e119a844c26b01fa083a843c7170eb71d743ad4ec385ee0c0c761508584ee00b406c8653051d420e142827f074d41fe83f87e0a103113c30484631cfe09c283fc86104962112121c269048541f60ba817f023d19fe34e867ea0f705f40c5811e83ab06cc0ea5079898606c47325077894200d425b804d20eb1ccc318c7110c6141ce03f81c8848b09a4122507184d21684122506f8bee14c42dd506d892a12da1efc3ab07bd41ae0d88057038541a61eb83d517a9419e24a828ea08b015c17d904492ef26344bb906715c208a45755067843a08845854977931a26244bb821f12f541962f285db0b19418e2fc85baa0c303fc1e5424784d214742908246a08b09ec265904500c1417e015828c8d6b05d40bf812080c306c403081c28c270c0c24c84c304ee06c402b802b0c251a0638886b48cf305d40bf81268ca31c4432846538d6e190e34e86528b230d3c0d18605089e13ac133807f045a1c4c38c87770e8e198c34087750c861d1482e81c9013e02842838509094600cc02b8023098612440e1867d0cf21c443aa861f0e4a19c40098481037e03c42a881730bb204ac2c88244a0bb13ac133807f038d416e2fe826ea0b3113c302834f08c9415613b82fd051b1264146505180ae39c2736c4971cd94136140845d08b60ae2812c11501b11a2e3b1868a825304a4803849b204904a624b84992011049609281770251412606383808417099410550478c5a1aba821c02700463aa273ec2611cf940fe013828c83b7008407d81db042540de80183031d8d24ce1a7834312653b4e3bb86809d7f113c23281531d771c5475bc76b0cb93ac607f81269d5f05a404f4e838262105a72ace531caa0c0c70a4e81889e069473e84651cff1a9c38dc71d0e3539f60d282729cf714ac06381e09ccb120473284e09cef07c405580da9ceb12a401e82a48c5b1d94316458f8d5a0a3a2c5c58f0bba162a738c0230602026c03a4e6f8d721ab2144c277051139b62da84e09cd71204732c7370ec61c8272bc4c109bd0a4613b82908e9f130c26f473b851a1384376c6b10d9b1d5439d46758b6a14ea309c1c30cea184c35682908d8b1b143b186ac8d83126c01682908d7702b406d466f8ad2041c1e5466d833205cc23186630eee1c4a327c27d0a1e02b41bc46218e7e193a30dc1730e0e1dac33246178cae1c743af446f88ae11ba0b7c4930c5a18c430b86210e9e1ccc29c8479096d02e605c80b70321001e040809700fe05bc0034009896e41543364007804619bc30d8ecb05e60024003800306123b0474084cb208d186e0118ecb0cde09fc14a86bb0046009415d8eb90c36399c75183a51cda3b5235dc0231da519be01380231d61189613f82bb05290cd622e83348c3700240038001095206f415185b18ce605c638886c082df01fc04b80810046009400480030c360bcc35d816f02e216c473183091cc2395c26082d920861bb22d8c0231cee008c01284a31cca19b433786130c2e1cac33b86ed1cf905c617980230012000c73f84c30dda19f431086cd05b23afa0b7c081012e01fc30d86bb05e6008c012849702de05c472b8e5b09861bb42da84e1207e19d20b8c6251cdd05be24b8081012e01fc30d82f302e205bc00380011cea39fc26186ed0cea19dc30986170e6e19bc26f84e1037a16c42d784a5094e176428487750eee1d0272fc7630d8918962518e650cda184c39590488c37008c01280090002186c35d827f052a3adc73583a51cc60aec72f86251cad39ae00480011d9a0aec7418ebb0c4b1bb425086248d77009c0118eaf1cf639c437690371cc9186e30d827f052a3adc01186bb209a39aa35cc6130d71413601180250946399433686130e5639f235dc6ed0cee185c33786bb1cca41447368e9705763a6a737ce6d1cdd3ade0118007000239d473f86ed0cee185c33781bd09523adc764461b892e009c0118e7b1d2a130c37685b50cea184c39b861b09b939960038001094606f230dc6790c361c9433a86130e9a1cac8268e64a0af1ae482ac7630e55414e3b186748d8f412c36346ed800e000c26181c08c3b187437650518012000473cc4a1054539de1d28e789cdb14b47398e6d1cee07d42ba85b514fa2a1c54282c10c16163a827c4b70e5b185c396504d804a008c0138e5d0012001c8268573095e3ab424083870a1e3aaa826c4b708f214ca73ac0231ce9189633f82a30c4a1b0a75bc2bb1d6d412e30b86ba9cfb395c7408491096e0e6c1d28e7d0ae63a0a824c493096e15d42b9839b1d1d39fe0118e7ea08f0704822c2d9208740e433e50418d8a40fe3b187369ccb008c01380251cca0e84757503d8bf2142281dc7650cdd40e631086cca06f19bc3b28676a06b1d8c3364ebf9d920c2475f46958cda1d8c34a50338eaa19e25aac4a3096d266638c81018e8e190a07dc1050202008207cc0fb01f20082314c07f014109c613082708c4f13ac1a4860508a201fc0d184650e261c6431486270e0a190c3a28417013e0bec283498d93322d54113821b13192d564cc8b55043226ba4ccc225042e088c4cc4bf393922fcc1ea8be89f970c0c7e55031892615d4299502f8bc6176c1224927976a0d3c493502d97a60d2c497502b844608943de428b84ee0a2a814c1a504dd) (q (ReplayFast.packedGroup 6 0x2c5a89cc7410a0d44d60d380e3024544ce8998b47167e2d0c4848b17150a44d489c8b24a277027c08087191cf944e64148827086a39f459c859115f244de09c859f0c4d44d62248b468e7b18ec39e5133967e44865a18909150a2c2c0d18829104e39f48628591224144c62b085f4a25f0b44896c4f1063d16962d282430a4b14942fa512b89e2071a894c6a70e36119a893c02b00ed44962d48244a243093457c4b17a2422c5c8928439168d44965a18909143e2c9403881950bf2136c542912380fe13ac81450db84b2436a890c909143e2c5c5928b3f223f2d0c03881951cfa1c64080809f00fe2a12277c25309dd447603f809e962f2c5c50f51198bf6119258bcb1712122cfc5858829104e2d0c88c824b223a2be287bc25921ed4476542911b8b2239f288cc909168643dc59f423d825e166411e51178bfa445613891138b7a444639f86a0a21f0a4c166510d8db61c92885c7230dea0ef2884c3ed1d61441e0718124a20b069486250b7a16e141a852c467214a0472855c605215639f2881c72d0e7144060b490eea1ff266423350fd8b3e0b4420b50fb81f6085287cc437164943de0cb90f2a1eb16ac2104555825a0552277c599025e098c2fd8199089e1c4c38a86971d6e1cfc11e823b02aa055c2de85bb0ef2015c2618511015601c426f873720a61a2c33381c103aa15542778720a1e70d3c86250c189d2430258bc35b162d43c603f90ef84e2433404f50ed89d6434c85c8506a1d73adc33250e98b7a439e3308772a1cb0a4c18850e382f2061c09050e181fa085286fd0ab08c93abe7578156a1bb03bc08e50db8bfa09c286cc4e9063d435e2cb84168a170aa419b85ed0799141628585c90a0943560cc8464a1a7065c868c60704e1433e2de85cf0a0d433632286a6a197182413850c98c22431e32580d8a18b182413890c39cfe1192860c081063d42fe08080a0a17b1d1428450bb82ae3aec23250b98d521d2a85bd0b308cd195e32b86a6a16b1194859c71b0e9142c630e86b2a15f165c20a50ad88c642ae2de90a98e7e1c52847ce7d20e7266405050678d02198a82fc6230e25416e30f8662a07f05cc3925029813e141c323874aa04b126c84d4ebf8e521202741c2a907993a062cb87509cf302040504e778bf6118a3bfc0c70a56078a3bec73f0b7d1dee32a811c8ef316ec24b85bc8b2309a42c8458f8936163a0edc26b03b519b6227866c8e7709dc39d477783323afa3bac02520491dae1308e808ed30c0c82f4765804e419a3b1c26720e51d76130905a851b09dc146475584ee40fa3a8c4511d051d1e13c8e788e3b00b473b471186121892139c26104e5071e13381c6838706c40e141c18362070216ec27b05b918a60d0862888cb113c232429f84f20a7a152c27905490836132820c837f06bc0df41bb835e06ea0dec1af0379072613381c885b309ec16c41c584ce07120ebc1b303ad1c36130902884df0984137426d84c209b2355c02d05150dde13e8376854309e415042a384f20a8a153c279054d0dce13e837286eb09f41ba441788a2105a18fc455063d104e22884128c931aac32446a98d561aa234cc6ab0d311a2635586888c8f1aac32341738e3a05ca32fc71d0cbd1b6e38e86da8d3b1c7438646458e3a191232bc71d0cad004e34e80128c771a7431d46338d3a18ca30fc7110c3d1b8e38886e28c731c4431c47458e8e1d1236cc7470db11a163a386848d1b1d7434646f58eba1bd205ac76b01691cfe3b587688e0f1dac38346d18ed61b42390c7770e41188e3bb86228e0b1ddc38246f18eee1bc2369c7770da51a5e3bb86968d1f1ddc34747298e7e1d42380c73f0e011a6e39f869a82771d5409d46e18eaa1b82364c7550d9118de3aa86368dff1d9437f46df8eca1b7a333c7630ccd18463b186108dcf1d8c37345d98ef61762393c77f0bb11c963be85d88e471de42ec47218eea1762240c727090119ae39284808cd31c8c24046678e421202331c729090105ce33481728cb3199c0b946498cd605ca311c66302e504ee32c813a816b192405a40138c46004a30fc61f0025186630c80128c2b185400946118c22004a32ec199089e119438a876b0cba04bc0aa87690b3216ec38987770d2e07c411dc263047508f6131823c882b114420a43bb88a60eea1dcc45307710ef622983bc8643115419042d784f60b5a16dc27b05b50b5613d82d486f309f41bc4463889e118a230c44f08c1422e0d2908ea0c309a4845505988b6418273ec1a320b1132e3048e7c80c3132c03050498a564122360c2770d8139d613c8e748673117419c429584fe0a52178c28305e10bae14182ea85d30a0c174433388ba0cca198c45d06610cde22e8336842309ac108421584d60852120c269048108fe134823e87030a141c043cf88b60f3a1e6c45b07990f2e22d83ca841f09ac107421384d6084a15cc28105710ade14082b685670a0415942b585020ad2176c28305d90bbe14182ee878f116c1e343c988b60f22210c459084119be22d866ea14f046c852c7170cab1d7432a50a382d20542332c66502e54286016828ea13f194c14746f98e3a1be2348c75d0d2142760a0815ca13714e414790998d021d4a84bc0ab210942563288752a12706ac2018126851f09dc147509184d6157c07e8212a11f113c304846292670d24499502f828a) (ReplayFast.packedGroup 6 0x14cc26d84b2a3f30c0428084dea3ef016417d8074a3eb11dc26f42f58982140417a51e780b213048f351f3894200d415151f183f219d40a787530ca21aea8f7c4a3229947b625084b6a3d740ec30a51e980a201c406a51e785f60b628f2c64301b1478e1818290a2d715a48b551e18ec216028efd0db0c461a7a8d7c197223d344e0ff8d5a9a1b0bdc26084e09a130454026400f801e075a3b0c6a90ec131fe2b584b698d3180c2c087610d5209ca02dc60304e500de0d7805b006e004a57dc6110c9506de67f8ca1228233fc64d826b04d2077c0ee8c7918d214340528c7f19b617ac2f185c5036e34346898afb1a1106de0fb84c3036e16d463e41b792f206bc1358a87161a2bb441681b7043e199c3a6853495f700b413481f90b6a19d457d8b0d0ea6092c8d751dd8226421267fc26904d633fa8a0c26904d6450263fd1dd093631fa8eec26904d633fc65051db85221bb426f51d98986138412980608ceb143c33a51d78aea14e28eac4a30969474e25091d18a0212d28e7c04b20ea12d28e6c57b096d472e25084b4a39312442508501096a440c26f46c78d8e0b628e3c67d0c7246628e2c22f1a19470e02b8d0ca383009c1479047009546fe0b88662a37b1ab414751bb804e1adc35786330e5a0134110906c8c2f03bc8b38617023546e601a804ca36f12242a251b580ae01d28d9c46906cd0bd617a84de964b2c9425b51b18986199a062cbf317ce03144e051af8ca2036a8d6c9c9235746ac5b04bf387522fcc1e983d7138946ae10e8221172d1dd684a8774a3530f64604519f892607c48cf51a78c3a1afa3b5c6090ed5253e1eb83d91285251e4a388cb07aa253a8d2c4930ae641da8d1c455011605ca8d0d04b0c29467e2888cdea33b0e4c237519ba1f20552681c119009933a6250829e99c7016403b4cdf8ae614e266dc26904d6329e063852b03c931be84a80d89873036484a853892f325e461c802318dd25e666d8ca719d2337c0c4826902f6060c61c811f19c6044c4bd8979049605744a94cdf84d209ac0fc81ed1a06337c67fc52103bd33b61258afa99b733fc13582692282337c6768cdb1a0617ac13485e319d217140f785b5045e2bea8ccc05700ed33b667f919b074a33b414691990d59466e1d28ced060631ba8ccd05318de33a413582692282337c66d9197845e4656261906aa32705740a78a0d941e28341268a20a32312848c7c03505494636250906ca317045c06c518995c625f410e8afca30f13ac28350a987ae42a28c2c2570eb9460e13185990e4146068c08afd049a2bc28c0c25104ae2daa877c68f0d3d2f0e30381a121dd24a635487268a5314a44948bc1068e24b2494c34f068624a2294c92f17860d145e945258a5214928bfc071032a055a8bec17f084144b6045912c89031874240517b81fe04828bcc71b0d3a11940af8416a27b165c2fd81992232096c89e5145834602048a28466a2ef0a4c1fe82cca2eb182c2a18588a19b43341394b0b87ce2c2a106c55701ee0832854c0ef0a960eea2dfd0a90b7d2cfe1298b3e98330f641ea8c18a2e71534110857ea2e30884076916f8a9a0832834c9b720d22f1a8b6c4e90e4145ae08383cea2d3067c08e49b5a2d22f241ec89b4a2d30f4c1ea89baa2cf152c2c040c587b22fca060c0c5018206428b2c9ef07a627728b1c37b078d2d7e07680ef16bd4296300819f07b242928b0c19d04ae17f4111826ea22b17f42cb9114a2bf09a40a08190a2bb0504122515ba13214ca890c0f7224124264848290a19706948655159842e244a8abc1a120ba181c769869f04e5448e0ca85f900e2448a89cc72122713abe0ca86450cbe3aba8a9c071032a0d2c8a95155810206541a29153a23245464cc809ea29f037c010505f889e0f54077905f08cd453601981bea297033c0c98154a29306641a49118a28f165c2de5145863e450e36c8718a28302ec0ee513f820e0f3289ed0a90b75437e2fd90dea243155c105511b8e261192874c01701c92dee32486dc968f16642cb8b7a9687439c0ab4b3f825e16648748156967300cc251905a964b1cb43344b178ca219f2585c37b0cdd2be6099823a95d701d4542c63b0d6d287e0e180330c3e19f22aac0cd0aa9242625b88278e5a1aba224c82712122c942248b43069210ec59f4909888a209a2d2c2690b4920a63518272904f20a44848449104e2c941a5911a904f112421e8827167d20a65a3890910522cfc50f8b0b032e436c353865f04b210dc592807102ae04c42118b3890531124413c34f1685189e34e81310b2e05cc1d784148b3f03f409144a78dea1c5a224cb43162e24242538449164a110459f84351672167c57c814120e1167e2cf81390c4e2a123a5c7070e29129e5a38b43162e448459f843f164a10a459c859708a2136c58585fd121206841308829104e2a1403f84eb2246141c037806b0e921d043a586451da61c8435486290392151c25382730066080c57581bf042a19cc073861f026a188a88fc27102ae43e632f86a6a18b020404f4b17962e2d1c8628b2521f2446e21c8b3ea1f3242488f8a1ea18b2c5c5a38a1f16862a1421e8b3f161624240ca8829104e4314125911b15f12c5e5858a1f1212065486d86a70e36446459f8259162e3a6c03890f8a247136c891413d827a04fc01051338202196258bd1330876))) (q (ReplayFast.packedGroup 6 0x7446e0802f00b23262017c1bb031605f41d784170f7e1adc32185c91b3a0ebc668802d00e607446e08e0309820bdc3568e5f05b618846f2836d01aa103416c827b037630bc22b83a707a20ff41ff8c5d005e36c41da80350636004c43788750c0219b2017c45b08ba0ad467e802f035e004a310c5c91b3a00b43df86b70c86116c22c828520920e2c69886211c110ebe0e88dc11c0613042e48d9d05ee1efc3568e5f05b601cc1c68de506da0ebc4b1c02718b91efe70185c91b3a12640e88dc105ee0a22355c3971bdd17261c983a10b91188605581f101b1122617c8290875f33f40d781d11b8209ec4b141d1875e379414e81d105e30e34668429d88b6116422e82eb05d2006c244838083a3380c0e8830d1b39074664c802908b6116414183af1bca412469880ab08ba09dc0e882f100360e0428f8e090ed207c48f286b683a3126413b8d1d09863264014805708b6116414183af1bca412469880ab036201cc24184890702005c3b48613209a1ab435b8db10c22190c14e80d903a2199a1d7cc99075e334413e8e031a3a130c6bc862107420e8c6ce8e090ed21bb4736465387461712310c303074236721d9c52103c50ebe70183af0c420ecc01480ad04fa194c3b44621819217260dd818b02fa048220bc39502410ece1c98d9c875f053c6bc435d876a0ecc18d8319207d06ee0dd8def072e33441ca8e090706379405683931b3a00b42e482f30d821adc32180d906ba275412d8d7883770f442e4807308b611740dd827f07420e7c1c4830d052633447048bfb1bca32647018dc10d5609f41b683ab0052016426084971b620acc15a8cfd093a00bc0d7905a8377172422283d105e60d740398c2f0bc211342f78d9d037638245fd85850936165c3df86210bf60f4c4b087bd051204c40cc86b30e521aac29c825b128a37941d383af075a03240aa865b0e0a188c390831d082d251622d845920920e3469881f119a11aae22d845906d614446f290491a6118860dd8e090bde0f442f0858506ba16b422b8944837736742e482f306ba01cc6178457089a116422e852d07460e2c6688de5005a02b41d68cfd0c421aac35686b70d661ac481a86430c761c0436680d904b6276c4e789df07c2165c2fb906f0eda1d9c3ad87210afe13c4252821b0375276e6ce802d0b920bcc4ed8dc10616374c7018c990932347426191b5069e137a4edccfd035e02b46ce802d04ee326402c89638c2200cc62e4621805a035431086b30d5517261ae85ad00e6115c22c844b029217244ea922d073e0e8c1c58d9d19a2379401689630d5527561cb839307060e546688d9d1bca382401686c112c702b432945c988b2115c1ae85ad089605242e48def072e0e4c1c1839519a236746f28e09005a126c3e0c0ad213e03523dfc45708ba48ba2e4c0730f7e487c6e98d9d071237941d586251b610d76039845708ba17243df8dd30f82487c6ce8393071237bc6f283ab1b620aec1ae47c18b9201cc2f485e108ae272c2e283950a862fcc6f747bf88ae1efc3e089c5067e27923e0c33d0686271a3dfc45708ba273c4df834913a117269188cd105e6380c0398c2f08ae113422c845d088611144f187bf0f8227544f48963026206644ed839f07160e546ce8de51bde00b414680ad07560ebc35680850c46196438986d913da0c842e48464810b0214044861093b7115c22189e9088a258c0cc845913c648c466882f31c0601cc2f085ef1c12125c8b2856b0b0a0e4c1c189db1b3a3794068828d06d6456a8b2c45713d201cc22d89ef22ca152c3008def08c6276c38b81f70eb6160a918c5e108ae116c2f78443072e0e8c4f48def0b0a4592916c5e108ae17bc916522f939e0f4c4e949db87260e0c6ce8de5005a126c056850f13b52fee22b845913be01cc2f085ef1bde16145fd522d9bde16145f949ed88ae11744ea89e9068627b2915c45b08b248225fdc3d313c1276e06c90950a7525164f489850a62279a039cd59128a3674039839707060e546688de51c1202b424d81f7210901ce4a28d9d17f6110c179845b00e635642f085ef1bde16344ed85771c120e8c1c58cd11bca02b435586ad0dce0ddc914c50d0a892fee22d8073243e27024a2c0731ab2178422d85ef073e0e4c70485871bde15dc4ed407380e62fec22b845d06c501ce4a28d9d193209dc179845708ba380c3b486b30e022fec1858dc100e60d941fe83dd1bdd01ce13b87690d5a397c8f386b70c7600ac9038059067613a40395211811644aa4a2c45b08ba0c3c6e98945242101ce90b860500e6489e0cc9225a42a1192329c65301a91bfe37f86aea44702b4910c50f20b5487e64c83031c05487631b862ea437181c27481a1068e486685e8272a42f18141a78e7d242b42cc28452138c6e1862908c45708b611749084bfb9ba6115c22d845d17f648465fc8c11068e250a5fdcdd308b611744a2c94506860d3c49c494588b611745fd8345128942f685e86a4a30b0694304859704ae4614907d1110b7502f622d84590a1a143c64680bd070148361eb8b2ea41702ec0725209850a412288fc49516aa31c2880c34d00e206542fc82592202447a2d5c5ab028e0912903c4c123b712648ed52058a2e16640eb5203a10e1602900c8270969253e24a91cc928f253c4a351ff807a06f2735ce6b23f147f62b983daa3f7) (q (ReplayFast.packedGroup 6 0x8b45a3812f04a6065427c84ff093e05543308726928b0e34248847b0a1a2514015830305221ab482989630a1e14641d18d371a4a02ec8ca822d03c5258e248802b06060a4435886cd1a2a015c39d91f90b5a3734185831c90df0e344378963072e37824b1c50f07460e5c6fe4945871a364c28783a31b4d21be43783971b3121be4378277092206c426183970ed21ab433384a319f521be1cb8d18904f209c83647bf84ee130c0d8863e8d57143c31fd0670ed10ebe26181b1092209dc14886ad0d62199c36684af09bd0e1e0119076853b00bc66a829d092a124c4378da0853b00bc0448cd5053a37a4690863f08b211741c382e9097a0e846d0802b237a06c41d743878d560bcc0178089070e0a446d083091bb2115c22e87be870f3354357872d070e18fc25b8d5d0aea21be1d28e0e870f1abc3968cd50c7e0e1c25b46818a1e14e21c3c681070e383a340c39d1bee15ec6ae43879b421abc3968681072e37da14ec63f071e0a741c38da107220bcc6fb849500560a4470786af0ae6413a3dfc2930a511c3e00d80e4875f09f4829866720d61464287822d1a6a0ebc70746818ae641b431fc4a31a011886413828e863b115c22c844b02920c6e18e829081130224387802f0d0212441c683a10c42312c1d1828f06361acc6dc8dc90e52143c6a390310b6a35ba18dc0890d02130402c83a10c42312c181870f005e124422b844d08b20a3c35686b70d62397c31d86cd23ce0b6c8fb807705ea137c2708081032a052409884f909fe16b42cb80a1089618f431f83110da61c1475b8321082a055425085b518620d7418d462181120e84340838d005e188413d82fb0f7e364c1d1802f082e12446d3850f1ad221bc68847bf805e022434087bf05f6130402c870f0922115c22c845d0eaa1cec35686b70d6216b482990351cbe18ec36691e705b647dc03b84df02620264049814909f2112c1d1839706220d94164829706421b5436e8eb70d1205542da91d91a0a44ac43ac4a3006606f2310c4910c42362418187550d5e1cb46a3906d0af60e5c6de486f8b6a41e23dfc05909220bd439e8e708e1f008c01583a118951a0634086ab8046318a340cdc500b20e346f4802f07420e8c1cb86811b42383c6fb86b70d66125417c850f0ae618ec39480770a7214cc12d8d7c8d0300bc1d08da1062b1254147429b834a18241398e7f211502260178cbf01121a0465b849500560be414886ad1cbe0a6c661831523ce335214dc681196e00ac017849505f20a44356827b0d32335426081b3195a48ac663802b005e125417c82910d5a397c02c8cd509820b6c20686990d6e18ec8f3827b184e01d418d829b036232aa18dc02b005e125417c82910d5a397c8f3831b06761adc31d86b900b211341528035007601dc0ca9133014106ce0d986670a321444663838b19b11a0601785e10bde0e7c66c8393199a16142b98389076a0eac6634089997e00bc65d86ab011232dc66a8ca9186e00cc0118389198e06bc02c827b0d32124426086810e5647446618709861e1892340c61106e2199a2d9c699073e0e4c66c8ccd0a1e15cc5924089805e32fc17c802b092a0a4404485ad19aa1ac436684951a19022665f82f9005600bc24a82910d5a397c34082870d5632a40d7827b0d32309c22b817d030a113422c8cb102ba112c66a83110982479c19d86630e76481c2cd85b309f21abc39686ad206a12dc2a487250db60c84044808b03791aae017818b0bc2115c22d817d0bde11643558ccd0e1232dc090839f19b216142b98c1d181a0f544f04709805e1aac6668699092a00ac17c82910d5e1cb44a78cae8d5732a434c8c27089a30dc1c98cb705f21aac1ca8cd88d57124c019802300b20a4435686b70d5e40d472f86330e5a06fc0de82db05ae012c25b84b50a9a022c27584c7013615c488683208d33128c6544621894633d22e4cb7b063d0a6e1b6829b0c21105e2518cf0876b116c22c845d181a2f245fe829305a22fa21d7c52100bb02ec0f1402f80ba00bc1d78cd1072a37bc08b8d58875f0e8c02e431d8d6e18ec03b42f1a3322a14146423d8afa1d6c39141d1807a12a4151405d83a2367490f805c83a3074462e405d98ba01746ce81d1805e0e4c1d08def022a33420ddc6190d92479a02ec9631c12126c14886b30e520744287823d00ba14e40fc8d7880bb00bc70481d109360a4411e81bb0d6e18ec02e80cf1a3a466464c405d805e143c24d82910d5a1b9c056837707ae152c07786b30e521adc3218e5f185e113435d853b0326165c2fb805d0b06044c62e405d82621d7c3ab869d02e61c843a8805d063a131416c423d9c12334411e83971bde15dc6ac423d9c120744287849b05221acc39485331c0616d46bc41d18376382424d82910d661ca4356868b0d6e00bc617845b089a11646f28285209234c417885110c86126c13b81f10e3a02ac29d8539032604c490281d703aa105412980ed0e121c3c34886990c9245c401b823c8377382424d829103763794704845b08b20a148248d310a221acc394849b005e115c1c189451bde14e41eb91a88377382424d82910d5a1b9c287837306f202b46688d591c1200bc2f085ef0b0e06ec1ea86aa8377115c22c8c1d072e15dc6f7407381de067c1ea85fb214e118a001c2f709821bac30e86c90d660b6c001828c805f) (ReplayFast.packedGroup 6 0x166c16d4c8d81720392641d08b1cfe1c3263dc60922521c3263ac3f707f60d92638c43b088a0d8a637c0c1070131b6013804b18c7411c3aa4c5da10e119a61dc531044a3e8a618ce9905ee3a52617c2f91d4530a6807901705f23b52613c0c303c13036900829097fb1d5c2c0458f84ee163a484c4951211185e1eb861697f7067c82f41db891a076a39dc4990e751efe24c87be97e712448e8467583f219d25e4c49723e12ef61a2914496f70d348914b478c0e43b2542c1a121e11976128865c93db0664231431d83460c724f1c4952141253e251894e93c312448e942f589220bd24edc26723452756045912e827304e487e49cf834244724c4c1a321e5260e082821490d3065c86d47b5833244623b4c1ab22111d9613b87688ea709dc3b2470d8c121c32355c4950ea9070602b84c303811a6624d828e8ca3106417745bf8ad244fa2bcc54d041514ae23291430641144e30284db0b7e452215ac041056900fe01f819089fb0d2c1a78bb6896714940f14489833a046a22ec7b5091d105e0cb81a1033a22ca18bc3d3062d1036124824b14350ed6279848e875f179c19a431d80fe0d3c89d431981020d1c2748320862f18048b3416f8e3e1aa426540898a220752042c5210a8900ee37887568073340401d8cf906aa02146788089092a0a3c356803919f60e54682850f04f205bc14e8cdc810b00e427e403b80720e0c67d4039807200ec3288cf0807702f4044849500720d54614827902de115c22d844d08ba0a3c35686b70d661ae437386430e521c04295831919f20eac1bb837510d22ef45e382a50a26166c042803b062e045c672431781aa0f7c2bc8131033205cc31187250e260c5c232431988b6116414290490716105a01cc45b08b20ed4678849500720a148248ce101120a3c3598729071a0ebc8cf838b1a09022601680bc80730ed4678849506aa05bc67c83ab00721ba430e904b0d660a94000828e80730d5467c83ab076a33c424a831d19ea30a40b7844d18e20224014805909120be405686ad0d6e1abc1bb83750d7218ec39685130b361034152829f007600e418c8d0100ee05340b987250af213fc259457185e60d8a20bcce1233e34121dac31d19ea0d541e885e10bde0e7c2c28417071215c41da431d86aa0f4413c829702de33740d88c710112340424884c3063a0e7c1c48d0519f202b41d5850f090312041bb431d99ba34042618c7100ae02240148cf105860c0c185873b0b5a0c72328c35507a2178422d85ef073e161420b8bc9071215c61d58cf8882f34142b98cfa86ab0d542488d0086ab0d5420b84fd872633ea20bc4171a0a02f461d80c9031617840be85ef07a204542b981210b0a1d4c4c44417873e0d561aa8cf907160d5467c8cf104ee30ec3b286b30e521a64682435599e209dc61d87650d6e190c05e852b004a0d5420b80d5022a1aaa20bc0bd19d6053c638435586d2116c679828119e209dc61d87650d5e1b7c35987290d6e190c35686e7017a14ac01280c91852115c22684591a0a0e9c20b83d106ee0de44c181090222042c4e7909b0d7614ec2b585710ada052409885ad081219441de844b057e1bec37882f319ee192438984fd012e118c1aa49cf8ea602f24c1ccf1017a14ac842875383f233aa34cc0bd08b611641429049070633848cf8cfa8a5702b4055869919f214ac670469988b6116405280ad070233e220bc45b08b2143c2888416893b02b48c5416f82de128c24e8ce1017a07b4675449d8942128c24e8ce50d323414290818b0bde33cc10a904d002e0782355c39519f51a660b781f701791946056837701b20de429c853b01de15c42cb910a873318b4326416f817a128c672816f19f615ec2f785e10b1a062c22d817d08b2032408b81230f7a0e6405680ab082f33e48248ce0873305bc2518cfb19ca045c2388479210a105c1cf8c711a0a00a46378cde82df128c6728651245630ec0b7802519f202b41cc416f8d5602f42518ce51a0a15d461d802502260e64006816f0099194625184a119ca251434c898319e50e6608984a308e211e48ee80d9082e19441cc875323ae34124c1c4a308e2127422d845d0566338461d82bd0156044c8428416928b032405e486fa06a18aa355c39d075d198631986c28b6716cc90689848b670f4c1ec8982875f022463640bd811231b40178c9f071a323413e8c7b18e2128c1d18ca50aea02f41d08c83223e1cac63a829d836212448d841b38236195c1374089805e0a7424883af0d3232ac0d884c3011233341c183950726331c66c8cb704fa1aaa044c3af053a0224017866107a232ac26181b10d32124414181b30712331c13e85b28367116c22c8cb7074e09dc3b490490d5a06cc656466181120ebc017829d0716331c13e8cab0986015c248839f196e00ac18187690e761ac42d686cd063a47e41858cc2875f00bc14e84910112116422e83a1071a21bc4a283af1a22105c6c981b1098609f43348e6b2096363418582eb05d20054241904d1b0a0eac73a8cf0875f00bc044829d0742251443783af07461984692496389a612ca330c49100560c0c14886b30e5215cc29985b51a150ebe017829d092200ac1818089074221bc14886b10d9a1adc31d86ad20a609dc4a283d10bc211342f784590362015c26183a3075e465403a873b2332137c333858504c6)))) (q (q (ReplayFast.packedGroup 6 0x132e30281a3069e119a028c2290995013e2ae83cc80030144000804e85e30c0c1785165895a17d28a4d1812291456e0d0911ea2b306841385149971609245bc5145a19a027a8a1c0fd023d44fe1a38bc299b33364139513b899e0ba2899d211225a1b6c34340dd8356101406bc60d08dd001606e800501ad44be3029226a03f02b40558f668ceb125c33a4bc980522f22735c6011cd53ea60cd901e9a1708846854d698ac235a2748c0270d310df62b0837c99eb15a467a435d88aa0d72313c4510c4d172622a85c89d173a447d482fd06023a2a7d4ce8d06063e92748cfb71f520bfc748512b8c02118a894c2a90b7d448e0cb84f6a1e3268c1ea8b8ea17343c45d550b58c0a42d428344f7a17243ca194c4ab065213da88fd0d1217342e4859510d89462fca87ec24b21f9442e3029224994b1d540138ca4a21300b481245358a1e14d285ec607217a434a87ec12f235d36e60ce822921e5327e6dc8c9ea1e7181c13950f197420f5c4d54e71843e08a44c84db99ce208a46dc50b38c0e141a282d0b30a0942de30290b6a1df1d1428150ed822a3bb2873d0b921a14376140827f059142ee140827f0589031e06383a69a6316640978d309c1f165c09884149a6334c42de4c9f9c1e1ef262ec1ab0806327a3bec2570efa369a613c245184e090230cc6010c3115e630083d318ba0c5a07cc17f030e019c07c423b899a0c9417441678af2059c11d509b834601c485d4925924a096c47c4bfb82622fea01ec03d037d2dce12b8b7283670f5c0d94915a13623541298914a1b70f947414a45849e094452248d384aa092446950a78c861cd2735c6031cd5427e12d8d9c82b7033c0ad509b849a0964469508d8682301a83cc3ed024541be0d5835b080611ba80fc19d0326235280dd01f0aea406a836cb0d04362d5a834caaf14f609445495067834a119a82fc14104852dce1288b72a09b1cfc2db5031a0622482824c6091a09411e1f2866ea0630d2448d4c3b8a8a30ea74cce991341405e80b902ba056248c11388baa057088c11288caa02f112447c8229116d29de112821f14ed2a3e10b8a8e921b405c4868922a02f405c112821f11ed405e8ac84488b5f1c842d7857ca01f43e45954cf199e211ba7f0c34f06962e52153c03d054d3c562fd852a91b7236c12b825911a1236e46d825512153b560d4846e9d832a8426d8aae89eb17b427a83b4928f04244a34043855a010a75dc4c320b53a661138afc9ceb130c39d4d378bce17b469b4e719b72087c3d24e6b8bee2eb2707c861043a20ea704c24f16e9380e1278b6a9657180c13749e5849a28aa4eccb2b1c0627644f24e0387b20f5c60849d987a627626fec2f91e29290626d90de946728cc5848b73049e29026fbc33f14c537be0d28199033e255a6f4c25b1761337666e8b089bcb005407d80429bc3255c12d89b0936b26d483441db9306076a407c80f2056112411487a2901f203c43082270f5128de124825504ae28da0d9c0ef036525f6114822512f9376643b8dd390e20f4c4354b5b844a2d6a0adc2551b4e43e40ad4c6d893231b261dc257187529d612a825714e928d612a8249146937364f88259150d28ce5198a1d04962bda519c255049228ca6e4c25504ae2822539c25504ae29ca6e2c1cd2241370639f86649b7b04c40b94d9d8b2e04c46ce466d826219b237cc6f90d4d3336076854d199936e63d4822110611d863b0870c9b631b6c3534da7832e09541374da183460d142334cf9844a33e2610c0cf04aa064c13786a30d4e195432f8c209b3b0554873906e9b1b088c2244d898452458429891e09ab317dc0cc825b1ab13086610811a9ab314c46ac84629b0b1d9c2dd44f5855235a21dac4f507690df61f4837c8823104418f4c2f9fc230bc7ea47598eb245ca6becfc11f4e0c0c74741b3833a033c12a81b29af30a1414083c69adf0fec2c6437d86fa41626b4c3e506fa0f1a6aec19911a934160d282551a09356638b87150eb61cfc2c085cd20dd34de210817f079d34d62cb81310b7634c687381549a4b1a441054d21a42601da048c60108cd005e00d80170121305e0cd80cf00e2305a68ec1070425305e12d8c16877703dc1dd4d19a11a119268ac0cf023533ce6568cf29a2309646414d0d87d616fa685c0ed0af1185631686149a0b430c3864d018a960ef23acc73f0eb133f630284668efb1df43504cfb8b5e1c8267cc25519050a9e25482a699ef02b41bb4cf5820e0852679c4a923fd33c60bb83cc99d7065c12c875c99c31c1c350415f82622d0c8a3415982b2057c0ad4c2182ce055260bc7b51d76056a32ec5fb0cb92cae61089eb07aa305a489cb2b120e0d1459e490d921a086c47c48b99226338445b821b11713386110822711ed244e48984490432232a66fccdf08922ba4110898699bf337c113821b132d337e5b3821913d533764d68227175d32968238050929b180c0ce8ca4927f24fc4a6833d126d33663b085828c3314c49018466827704ec30c4cd1833e0f642a680ed0c02334266ac2d11d8133462338717199b1954348875b0af2046c0f88580998f17dc2988580998717dc65fc54d01da40fa65dc601033e0f642334cb18c6219f230bc0cf0c2d32b633981711ce932ae17d831e99530f5c86e4c7b834a31ea652d17121de09ba64fc35908dd326685384668b37) (q (ReplayFast.packedGroup 6 0x88c0ad43c1976a24b41a68bd2865f17941e0832e890b355428f851b03120f2a158c5ed12820f2c19682e6855f177c2ee918a809f121415783ce8007000c211804e8007000c158428988562f145f340038712000c1448ded18b6378c902920c85630ac4001833b05990ebe1a68c06856311542278bc1009e0ac41bd83ae879f0ed4198833705ca061c293848e875f114c2278bc68563114c22782b1178d0b9e0bf8187075e1082158c04f00060cec4a082b10bda179c196917d07950ac6027833b079e061c19a82e70206000c4a082b1050200821e7c33b000625041578281009e0f2c2f28561065e0cd4172848e865f06041978420809f000c22a845108a6113c19d804f079e30245ff86df12830f241e381870bda0cda1e7c3cf0dc710dc229845118162f941a68940879f10e419d8003009e174422a845102ca172c1e783cb20b205dc06b843708761b8c5cd8a61139a300c6028c0117be08a412c84db222609ba371c3cf086e000c02783c708a21b8a1e7c003009e0cec2ee846f02ee0f240d58ed50aba10e42288437079e1b8e15486fc879f1154228816b02ca172c5cd8a6112762f7c4e68c03180a08a412c917f21f209ba027c45108a60f3c02786e30872303a371c453009e11441e78b9f08a6114421d894114d209643718eb70d4221a2371c45108a605ac8bf8ba0809f1b8c19d8003079e013c22a82a908a210ec5308b9b0ba2059421c84371802301491384db2459013e22a84510876013c2378439086e17742ef83cd030e0cdc5cd8a6112763004602910117bd013e21d845508a205ac0b2817702f206ac1e6804f0bda10e421b8337180a2f7c5cd8c03139a298449d82590452403c8bf46e38dc60f3a609c45102d6172c5c18bd117662924495825900e246ba37ec6fd179d1b8e21b84510dc61bf65d9834d12551b8e2288bce879f11442278bcd089e114422a8bff08a6302414280030676489427a8337030e0f3c4a48beb069a306a1e7c5271d0617b42b0833105be123a1dfc331066617b40c383ce86a706042104147828e43d2001c6e308a2113c37e83e5179a0efc37e828906a611441bd8dbf1bc60e4c1b98d9b0006380237ec453089e1b8c37e8453089e2f1c371c3f507c6108c3714ba1886e2f924ebcd370661168e2d185a7091d1bf61e8828907fa0fec4eb8c1308a6113c37e8ba0978b250c1a68c108dfb17540b285cb045233621dfc6fd06a60a241df84191bc62f146d7845508a6316c01a8373199f469c1504bc5857a316c6cd8de3004e1cc624d8cd6877f0efc85846fd877e114c22786fd08462f1a37ec3bf0dc711442298bc4877f0a241df86e307ca0a546cd46e3877e0a241868d9a8dc311442278bcc8dbf48945e643bf87060e5c14483531bc6333c1b9861d0d661b0417f8c96870b0bfc64e435189b6367a144c35305120e141df8351060232021a8c353051214042498455089e0d4436f86e30e721ccc8fa8bf2877f0e4c1a98289070a0efc3708453089e365c6c88573245e0f6a370c3bf05120d4c3708ddf0742332c1b986e70e9a19d46b946e186a615cc14485010dc10efe1448501077e0d4c2b986e1892647f4380873109750efe1a98289070a0e246cb438589261b82144c353077e0e142498d9f05e637ac6fa82890d5a1b9c1b983831bcd0e161df82f3193a48c437e8df506a61b2c30e83848dfb0efc1a991fd0dfa397c64e82f324630b5c1868dc29c0f33a470391fca45f480c1b9522d84b2445a913c45508a20aa4381c37b17bd0efe1df87031bea489c374904b19d236cc15e8294a44f0d4c1c2c373070a379a381cc6106a6114c227857307b60efc37e86e706e6379c381838f19a618cc08a8001013632721dfc353092611442298d9f193a0bfc0158deb0d8a335c1488df51b86379c35686b919d210646d983bf17c91b1601582d70d8a0a42912c45508a2114c2278c0905522ffa90fc6b919d236b2909c389191548361d08ccea3fb114c22791fc8dc30bf43708455089e0bf428083508b1f33a435c858ea1631144229844f178a0fd46044deb88a6113c2b982890dfe0f6a16bc45508a20b5a147d0b1051d335e14790b106e51b86370828886e7143c228845306e51b9622884530a1e0a34858837286a71b941a98da505fe328a1a9c35319ae319c1c98dfb240a37aa903c09b23b94816229844f022a0f748fc92038dce1bf26f5c3891bd51b963728c669c0f1c0435f46e59c0e35841a98cd70226480c37286330002026c65142d588aa114426082d4a4071154227920299d311542298ce8a4070d442808e0ca4031c041ee42d780b20b5a8ffc02d051642c48fcc45108a602b41ba5055806a0a821a9c353074236921a9cca318ce00ac17f8455089e026c1a986df0d5e415470651f1a0a6017c0e181330c2147962bd84baa3c3130416d51dd8046012a8ddc4a300661ab48dd90352299129e67e84a7077947663028464a3af0d3c1a38b28a3a709ac2af85f48a4f15941e645238a4e148c2fa51d18326065445f46e18dc21ac26aac51d0a3617d26a8cd551aa206428dec229053546d635186a70dea1c6c6808da12396415c3a345598ab6156424751b189d61d8a8d4c4e9068e141a866c1a12199468e2a583d70b05467e2ae918b85523a0c0c38336a19b43340505173839e082a680c0ef07ae340232bc65721e5) (ReplayFast.packedGroup 6 0x38b2029c4a1092e09e402980ad0a1e12047178f43006a06c475d44818a1e128424b83ab0ae60ddc37486e70e5a1d348fd42ed9f1a275c0098e3085630e241c9839f1f263e3c0098e32853f04548d240d587120bec24080d51ef60a7c3888f70853f120406a83931f160bb408a839f1f1e00a415840d585da0a7c25e802906020bcc13e80ad01aa189401a82950582275c24884a1073e3e4c7a1850f0362015c82d462581aa18941c98f728c4b0bcc31240d585da0bcc50680d50529004e08a80ad04fa00a400940d5822a02b413e802905762bac009c0350756194423f8479054a1b0c321863300260354034804895d70e7c7bb4a0d85da045401482f3092e143c31286511eea1d2e2b9816103ee3d5a328c115015a00a401a83ab06ee2834377448185da00a41808f83073e0e4c7c48f85092e04547c3857306eb05840fb8f5885db0c04715829f07120e4c1cf84bd05f638b47148e331c5e09f405684970a1e1c4470f8e27036238c41d584a109010a7e14f82ed071238b2176c2f305f60c0414f865100520e7c1c983891f163dec7c7811505da0c8c7b882b1a34a3e3214fc0ad06020bec179839f072628a41588e2b057638cc7178e291c62389c28782ed09420eac189829f06ed0ac61c9839f015a00a418082fb05e60ac47bc8f8515d63e22158ca2907260e7c056830105f60bcc595803506ea143c3a58f7d13ae0bbc17684a108160c4c15191a705611d2e05683ab0e960ddc8d39190965728a415d839f072602b401482fb05e63dbc7bb8f7315d70bbc08a840b05621bbc321863323d128a6179829486eb00d47c08f9305de0bb41d5840b0626333c1ba429f853e1ba2506c6430c66035403880488ca33de43288f8293af275c1608f9093af0e4c7c2474b85763dfc7ba865105da0bbc01a8f8d0626102c05683ab199e0de214fd04b053d1c762038124894b02040cb826108aa43cc90d86a71b7a1292309c1ab01fa049a29cc55f21c1129635287450d4e1b6c3228607034246a4274808109220c7c04f84c100d2138482091e084bf087427b41b9833247643a58414806f35c40dc803683af283451b8a45145100de6fc85eb0bc6171401b8cc903f200dc664826902f6060c8c98c90806f00dc1d08502837300dc1cf8502806f37cc01b8df9037233fc69641b99922345c6b88089845e184a01bcd17006e0e340dc8ddc806f130c24c8c2d12f2097c6648c910eca00dc4eb8d2c806f07c40558511005a09dc0d786ad0d6e1acc34586670c8600dc394808903ae129438e80d90a7214ec09782370326330a0dcc9d71a5a144405981b90eca32420dcc4c3093209dc4bc81af0d5a414c3338c9100ae07040dc802b0c21275e2618499050e09dc4bc81af2282336c0db8cc91bba00ac02b8765015a143c356861120a6199c0dc81c09353116c89841e58a4a07921e2c347223d058628780ad1871028e1e282b8813b02740b080a2932709940768648928305ec0c48120927717f409891ae8f63020489f46fd8696426a282c34f0a0a39f20b3c25102cd1bce2af858c8dc713ac36fc60509960d3c90a468f8f6200822eac5d51b1a27222eac225045225fa2d1c9a3169a086457f45618932125424d90268a3f40dc18082fd1d59146e1fb858a837b47ac0de45038a0634a44bc8d3d03fe09a4135851b1aca079c56f45038a0634f228dd1c51ac9140e4bc826904d6329c0db8cff2282363c8e18da3196609f4056802903ee311c0d7803302264322242c029029e01da21ec19d0342231a1e7c3d90d461d6c37a8655045206940b586011a0203bc8d1831722d2124c01a91b48783130c27041d5894607fc25b872b206a1a2c0df800d03a90ebe0d880570c210e661cc804c870b2bac3aa433587564642196c34923b10ac6287837882cf14c42cc85f7039a086c6c2868f0d2e059a0d4c5b90b9e140a0b5c4cb1cfe43ca0b2c55d078d035e38386f2809f14fc2474003866a000c1cf833b075e013c001852d0ba21154228816b02ca172c22983c117ee2e6c5df8385180a06a423780d70bba300c5cd852d08760e2c8238a6120b20ac41964385875e013c22a8451087a0e145ef41a98352298449d825905ce10dc0388bde8783108c1d7438587820e146cf43af809e1154228844f17fe24f421583af17c10f0618082fd19010cbe07f81a702410b9e5a185ba809f0cd402783cf06760abc197844f078210ac17343cf85ce10ac229844f065e2f9c1978453089e2f1219ac39500050cbe21182e6865b096414442e7809e1144229844f06760b9c6048bcd07ca0aba173c6e307c610dc027845106760abc37e42b1856208a410f8992856326a41108b4e851316ec8888b2a809f000c19d85610512013c28f851b05620efc15486e105ce0e541e542b18006013c28f82890ac21754228844d0b96113c19d82b1072a1b7c19689408563000c027851f0512113419d839505621212027c003072a0cec1448b9f065e1134027432f850a0a0c14089d6809f0ed402783cf0b46123c1728335031a0cbc2fa4b9f851215840018451089e0cec1c5839512820aa45e646df8a8214fc1be8485166a307c60e89df07a21b7a4e6c3e505851b7e6c48ba685131584229844f08a20a2460445618ac2108c371456180060e5419d846f1daa05dc0bc850b084610e421b8c128a4f1dcc354827082b7))) (q (q (ReplayFast.packedGroup 6 0x224444a879116f61fca41ac28107a235e42f68283050a0f240c3833902fe1794210878904ca151c5e38bc1106a1ee43cf87bd0f6e1ecc1f68601088e0cf416887c30b2e45e439284f10f4120d61e88281050a0f240bf8d790bca1e240e5883507b2208c0e68243108520d614083d11af217b414182850792061c19c817f0bca10845e088ab0fc222944498835067a0b4438986d3225a200a659c43b0fc1329e21d87ce8cbb067c2fd8283050a033c69a8897028e10ac4208881025e166432e8d3106020b9a648c3d1091a122c243889d07b2441c22e483b88762264223889f10360ec412b883a93b70a04141828513b5318e1e8828105060a1421b843b0872108c3ea87db0fc61f3c85d83590fbe1f5c26d82d113b740541d590108a67215c44544c7906e20e417c883c898b0f442468545210511ce440889f0fea1e4c5bd889a875b0a041428f0307563c1a16dcffd07563fe20aac281050a20dc02c883d00560be414586ad0d66397c373872905b64784239847b098a131c7f5819908a60eac1d683791ad602b405881551e06196c1d187211fba17ec299483d84fe0a041428fcf07563f2241dc7931312226a41cc281050a3a5c1d58e9c8c4f09843138706906301c418e47078d4e21a2332c45102e619943928707106120de1408283050a3f641d58fde887f0f445e08281050a0f240c382831af217b419c889302fe179421088a5178e1ef42a380e70f12082c34986db0e3605dc2ee8835115611bc21f833b111227544014835833e1114223888911620cf488c47cb87a22f1c1ec8281050a0f240c382831af217b419c87b302fe179421087b70a8e039c3c4820b0d26066409889db0f411e261e88281050a2f1c5e0916b0f4a20ec1ec8837087610dc21c88390f121f2c41a883d16f61f9a3cbc0810f2d311e0cb813102a930e62cb85fd0b7530b63db83d51141304e13387e4978f0a041428bc4977f09fc14287d51106222c1d38197026221a4064919a973f157c1084a37828208fa431c43b1045216642c87e49013092c4044861973e28da42dc78f1782220430681ab18ba167c443887f106a418c040826501ee370242cc07f0f0d215e12c83b090ab4374408827f05020a0c43983b10f1a1fbc303807f10ae3f046be8e8f1f7e3e9c7d88fad10aa13048e480232199215e1118217044a1eac419853910ed215613f82831f8235f47d88f9d0982095c39d485389d61fc2428c4eb1005212e631804c807b12a401e47ed8b0e1f362f285c48f1720f48b5889e87630ec442588588763216c3c587ed063a1e2c1d888630886111c42880710f99212e1d8843910c520fe03f83b78346027a1d8c3b707621f34222885109b6216a418c3ad08290ede1db885a8c37068c8a88464876f0edc30d88588f5314b4841461b8fda13ac3c5846383460d3c85a43b7876210ec3e643b198260ec421b88588763186c1d888610bee20c43f6826705060a142278199076e118c389871b0e4a460c41f461b99221fb21dbc3d307b2212c42a8bbf0f510ec66098c470fda099c6168859089e17ec0cc8bc710aa30e442b81310b2e0edc1e886271096329c42984f10e4a0eb41d8861b0829329e13f828106ae0b0a1dbc131178e21540cc844f0fda099c231866d0e261c1420a83b70e423246275885a988f1fb403f878a987310ac6094c2d886e304e428885b0fda2dec3c54c0d82021c64232488d87b20f544498bc71119302e076826521d6452a1f6c281050a113c2298455111e1ecc44683ed1789301e3db81470f4d300e41b916b11312f965f288ab0c0a22ba5f2c5ff0c0222a25e3c3e7178113be3da865d09dd2f1607f83c8978315746bc483185020a142a6854b106245ac42a4bbf85020a145d3c0ff07e20f2241fc83f0b2e051c42b4ba18692136c85a4b9f84b2075a51bc1d7146e33b25cdc1991a312dde1f49058969f157c8ba4a298c1a3b524cbc9971452087410c8b0892c7040c4b14b438bda177c2c64b2b967a0d2c4834aeb869e19724cdc9b104a2266a514c987042e26b2506c25b16ed265e574899704462d4a4ebc72d23a9258e2ae83ca904f2e4c1e98b8e8e9712542518c0c801f08bc00781c28d8703fc2ae83f3079506e609881b88cc31c140b484148123068c04841eb869a461a0eac51103d60752328c5691a39189641386aa8b53471c8ca44818b52090a1bac4a323990c9e0198d0285db00d413e86b90c220dbc8c8405385da124418180531e5206bc2518f4100ae130c712802300660c9c1cb8383072a3b7c7b38f6d203e09f4910432785da014c1818f29094612447b48327096e15ec7aa432780a60c0c7128f691e5200cc01187330c62013408c8f5485db0c0c0298f6a8563480435f42a580c60c9c175429f8cc246e206ac41b2275014e02980d507423ba206ac0d500a60e84248839f07260e247758ee71dca00461d584a104f215cc28784810022003415286bf0d72412c394872b0cd2258c29940d580a60bcc14a829f0576035214fc30100a60e8477140d587423b82029c30105e6014c06a82951f0e0aec7ba40d585e60c0402980d500521244514829f05760b047138aeb1ee604543a5429f89220bcc180805301aa00a41cf83931f123e147158573022a0dd206ac29507123dc415d8f8280a70354014830105e60e4c1c482b1052a0bb40298f8b053e) (ReplayFast.packedGroup 6 0x19942fb8cc70eae04e43dc83e308ba114c1e2872123060f7a09cc0750cca331c3af871b0eae17dc13382810506113c6ac879f085e1edc2cb872108c2138c278833b02710a261d8878b0d26203c03a825705121d823c5c693101e0ec42fe868e87bf165c1ef437786ee200a3b0ccb3190622aa1bbc7610d260ddc1d8428984ae14c42fb80751b1206742e6828886ef17dc03a87a11b12152c2a683768ec31a4c03a8855098e0fe43c58803076214c42fb807504ae1fd43fe876122cd1e2e4018789844a0ec2349c69300ea21541fe88108d271e8c1d8844904521e24411816f0d251e2603a885507ea204237fc43b0f911a4e03a908a8d1f01d46104665891a122c2438281050a152c2a6845d22d61e9232ec1a320e514ce03a851987fa2152263c3e9178d131614082850a96153460144738f3601fc401443f88a6114444b442184ce1fba1f6c68f11510f7e1418285180d0f1627587ba875b0a0414280ef01da1e2a18bc60100ea0a041428581062e15343c5437785020a143f3916b0fe90cc6826871485b701d442a415589d20f1209cc3310f6502ce12c893a80eb0f4403a845f027202cc1e98dd302aa1f641d886011036089485d833b1a09055603a80b307a615ac09c8c90816702cc09c83d121ba0ec40aa883b0fb1055640887cf088a111c432887d04ae131a059c07501660554224879b076222bc12a898882ab0a14141848d003e078c0a381e107a22d3c29c815484ff0e8c2c54155829204e403a845f07a2007c13f828101ca420c296815507aa30b43e187a30f5644f419d82c282ab1234245848710360eb422e40b3829204e403a83d1003e02cc16d815501ca420c296854306ee0f5440d83ad913e096c32e4377803e052407283d1091a122c2438281050a11743d18377075a07a47b083ab1ebd05561e89091076243744088217106502ce0aa83d120c202cc86e887c816701d409c815520c20f7c0a483d1003e096c059810907aa03943d4865c87bf206c41783d510ae02ca1bbc149003e03943d1908304b6150c3e1415580ea06640a4813907a2123400f848b090e0b6c1bb80e5210614b42a183ed08ba1e8c3d387c307be093c09785fb0b320b9c205815487db04e403a83d51036210444f824f0cb90f7e1bb87b70f461f0c8c283b086ef04241d880b304aa2022059c281050a3d4c7cb8f9b07be0eac059851924060dda16dc13900ea22741ea82db0f7904e603a83d1091a007c1408283050a45ac6bc83c917822f1c3c485470bca17b4073817f030e108464f833908e60f6444688a503c211241218845039a10fc10587e10d260fb434e813888e70f445e38bc10f7a0a04142916b1af20f2464f817f0bca1e2403a848d003e07843d182430f4e07340b387cb0f86111c3cf42db80ea117c1e88bc721ba376203ac47305b6221422287dd08562284332853311321e5441e8839005601d441e87dd003e208c2628109019e03941d644c587c21bfc1454075907a00ac41b8059115a15ac14586b70c76131406488231b3a065403a479588e6199445682db110a11143ee825b10450b6e239853305b62262332c4730a66226422182db110914ce23983d105020a0c1428d7907922f045e387890bca17b40bf818711561ee41108421067222844478665110a14cc16888ad088e1f743dc801f0506208c07280cf1de5199617983ed0f2d14ce2d6847305020f446bc85ed05060a141e481870672223c2f2817f084222845e088ab22d6123400f888508960b440a48835104607842a285311f0111ce1e8843b087210dc2998665178e11ca332c533086e10e421d83d1091a007c07290830a8a2f04239c4730fb114ce33284370872318c29984c70762065c21b84391116108c44185970262114c1e887990f3a14b41d1885b0f291e7621b8439084610ec5df4799902e222c2468c3b111114ce63182db0a651e46450814710851e3e30385088d1f13ac3fe42db84fe0a04142868f0f1e0b6c17d87911d551a3e14082850d1e276c17c8ecf07563ae23cac43710c91e461d58ea685b709fc1408283050a0b6a3c7c30305ee1fca347c27f05020a1480583ab1ff519963328439086e219443e8873194e1fbc5bd878c8ccb0f4485d835b06b21a3c077843b0872108c3c8888b0faa221c3c791d1110621fc2fc85970262214c040866504ce1fc23c8c7950f221f5a3cac7db0f2a1e643ce82d109b6276a3edc7db05a2276c3f980710fbe136c3f147f385020a0c1428eb507563af23edc7db114e1fcc451468f87a242ec1ac835b0f0a1ecc00c801f003a1a3c3dd8283087610e4211879f0f861edc03884db19a91e5e1ec84450fb90fb614083d11af217b414182850792061c19c817f0bca10843c482650a8e2f1c5e087f7112a0fb45f287971156229444988b1115e2144227859706861c9438d90d48f2f064c1408283067209941ec88a1111e22a44568451026213a42cb8797197d0fb613f82810f721ef43db87b307da1f0c3d586010b2e0b0c19d90d50f7645b4389489587a22f1c00f8019003a225421b868e912b1e2421b819305020f446bc85ed05060a141e48187067205fc2f2842104ca2f04444888310fe222c22881310bee165c443878f10a6020465f47f788720f445e3801f003200743fb889188861a3a3fbc3d11782110c44283d911111fce5bd87f68f23)) (q (ReplayFast.packedGroup 6 0x61412247c38f8607b405e47cb918e230c1e988ca8f87048c69d41f7872e049a091c0bd03e607dc6c085ef031608544a285e102fa0e5409187c28f9346ec3a947c38b1a26323e0d05323291ef64da8d508d9f190c36741f183e2425a3ddc7bb005a009c61b47bb996e009462547b984322d423dbc09b07091ece1e98bca8a23144452747ab822a045c62147a9a3761aaa345c031027117562ea8b971346089c57f455781de0dda1aac033006a0d52288c9e514710eee2ab83ba89170894298815b89b6122a047c5fd00e2056a007c511092e16d4261853b0e9a414c345800e811b023404786fe8f4f00748c8416183ee044c0b04793869e1e4a3d2c5f909b607aa3d1c07115091e8631a91988f3f0ffc3cec55d0b111df613c877c85b7165c16d479b8262452a3ccc1a30c0a1b4c88d479786f60f223cac07f0f011e4e0d1860521851e461eb854b044e331a25cc0ed01de12e201fc041007d1e3e30290d48f1b01c475743ed844a0fb23c5c1a720fa05723c4c71f0d5201423c3c16d02391e161a490488f0704c48578ce119d51e061a781a3211d1df68df82a28ec302b41bc44bb8bf2136c8a344b9995a00f2238c4bb08e212e2255c0251a11013e255916480330064027413d803204f22acc0190ab11d5e00c90fa81f3006407c44f5803213d2386c0191bc90ed600c83b48dff00648a740fb803203ea010c0190041123e00c848e8b6716cc224428b80560a2a197c3e5065d0ec62fe83b08d8b096461c469389d61e3a347c2f90d8905ae0d2816a8cfb03c48b9466587de467a0d9c6030365028e25680a28caf100c309443d834a10f230ac0031981179e0018d8a8b2b000c62745818006352a299c003191114660018dd689c7000c6e544c78006376a262c0031b9d12361328cbe891717f43be4489843633320d9c2290365056e0ce815a83b7158c0ed44878696305a239c2491489010e047804288c308744a6445d844e334221fced30ec510861ec91bc88230d2c882423780564662104c5430b15081e11b8207041240fa1f6c1a1026d0f8e04090cc85870a4c16143bf834243ca0aac1a102a90ec612691588077468c01d8d00866700b43e042db8bfa483c136428584ae2972141c0270e750a061298b0c84eb06640cb8195123d04de303921880eb0d3419f88c0803f067432b8488803301d442a8137003e00641fb83fb10e21e340d1816b076104de09b887282df18240b7401f803e04dc3d5801907fe0b6a09bc01900ea04da00fc01900ea007c09bc3fb10a9007e00c8275026e123400f81e3173d09d61d8821d106504de1d8821d0446201c1d882230f0e0ccc1df83b1044604da0a3c60d0802163209bc7e5082200641428283028e0a048b5843f103603bc1f1881d00ea0fb40988135026e1f2413a92110d0e1c6c2104275845a01d413a871908433684431427589e21e0403a8275020210ec4118bbd068a0184314867d008a011c30f43ed850a0a0c0a3881d033a098403a86230e2636844119071105e0f7c37f43e382fe0eb2199c3bf0762088c1428283028e0a048b5843f033a098440d881901de10441f6812b0302188c199871307c50fb600c83ed030e0eb2208c60710490f8e03a833b07c50fb614082830672179c12243e3a0ce208c1ac881087bf098409891de877f0ec41118858875b157c10a4317804e212a144c5950b2619a2024d21d009109be6148ec31ffe0bec75941398c2a013208dc19d21e5007682b91ec80330ec400c828911561e6c03a8803003a132c457401d80321e6c14488ab003a046c3c182750b2222ba00ec0190272007421c88aa803b0064239879b003a0d3c457401d84c2006400e87bd027210b4452807505020a143048c7b193e45ac223889d17f61f8208dc0190272111c83f401d803214cc43b401980ea007428c801d098e0064435401d85020a14137916b0512007409c842d05060c5c08d83bf0c02113c29483ad0f1a1c4c0d187ab10e621b4210883310ce1b4c076854d09d2020431184110e410eb603a8cbb01221e120b7c16f20cd0dde0cf8c9882370c5c144811b02710c5e13783e505b509be144801d003204e444d84431102111c3ec87f510621e4a00ec019113201d443883e510a9006609c80190872007403a851910e1046e2218366803b006409c801d0236110c432878d00ea024438c81010fde0ec44e78071088e1f3a08dc5330031007603a85190f1a0d3c4394019827209bc08d82890f721e7c00f8019003a1e141bb8317069622421bbc01f003200740388890862f1e1403a879f062e1c640808199223a1e8218bc60113d9046e077826f023604e4216807518261f2440e82891046180442c866c851310e409c426f888e04e208dc11b027201d422384390f3e1ee467c83b0823703bc113854b027201d41d88603033a06cc1378829044e19543ad811b03f21602137c19d0c06089c03a826f0d4e1c6c223843921161f7209cc139105e22c414487c3044e0ec4301868f0fc6067411383ad00ea10ec4568c8322561c5c32a875b023607e418b4289827201d442a83fd10f904e603a88550d260ddc09c84c707f20a241d8825721010f1612b82250e190a2613380751156226426285f708a60fb414487570f12331a144c283050a1c848c185970f2104e61bb82670d2601d442a848d0916121c40782890f7a) (ReplayFast.packedGroup 6 0xd1c4df42b399ea0acc15a84ad042921de892848e8423159c10845238d6615cc291453d98460f5c60a45378a7a11d429b487386ae1992438c4eb216d21be061824490db078473d896290d70d341a4890490cf2bd41268b4085ff0bfc7ea486390c62e2c12d8a3890cb2eec5bf8259148d218e12b8255149d09465b882511759216e8c09149163121661a6908c90af0d1c1f1482392360d1c5c642c387f60b0a1f7c3ef0b7d0a161428aff142609645934285850a2e6412d8a3a850b095414247dd934e0f4c4d7417f85560b7c247417782fe05da3dbc5ed0fb902fe05f88228de7183437942f785ee1edc17d83031e21133e59e898707aa2cc2266c2e9099a133a41ec83d126624dc1a28be290ab244c8eb88ff06862412429c2291b19031e05d80c688b3232422c88c090a322fc4e3834f1389212e59188fd069e2c82422c789069a2762421cc790606356a420c5cf222d20f649a8be1068e2fc22edc5e50bb6161241dc25916d51e660bd815c876b0ed419b455794b229441a18a5682ef05dc0ae41ef87aa155a007c1ef001d0f7e0cb83de84bf067412f418580520612279c34f0f310bc601582f0867313cc19c40a3868e4302020c041014512960c98c0a88ff0d1c25241bd835e06f21c2c02707090f7e22883de85db11fc176425f89d6097a008c493002120e60d891f08a3f147c8068ed105fe407241ac5ab2411209e4138b968fb3064c3ec4833906620d412b82591435084e07d8212906f37a452147d58faa2e0c51c913d171520d6583825b147d20ce5388bad04aa2d023ebc7d7175920be11189ba8e531ca410b8b5a9053089410d8b4c8f731ee44148985042e2652414c21d04462b9a412d189042e088c4c748238186063a40ecb970a622e6240dd1f70e7a395a40cce37060638f2206c819081a2c1c1278b70881b103412a8af4903328fc2068a30902f43e40ac416795ae2a2c56a8a8102ce2a5a408c5f70a6215fa407c24f16912026704844885030a04577447388e62832403c24b16f1200e0cf89a28acb284457e825916310cc62fd833108c906462b281908ffb019417547f7832e09ca3facfe51d360c0c7e647f385fa0c0474a47f19c823e540898f0086ff05fc03380fa828709140a183550481040e2fd90ac8183040c1bf40b9817203041d34161804a0582062c29301891fbe61882fb1f951f9e7d08e8906063e523f2cbb5220a2dfa259d1ad096639c44d144b3896646aa1e4c3f902490dfe1bf83c88fc70a4c1d345838bfe160a3f0ca43141e086c51147dd8bca1f723efcfa50aea40223eec4d10acd1f6e14989cc857300bc15c47d9819e427a3ebcb070a622eaa3eacb8b15fa14c45c442c785260b1a3dccb070f7226aa2b2c9a90aca123a3e7c98504422b9a2d2c5a517551f2e2a6821b0c311f0e47c88b7043a23da3dec86f00991eee0cf88ba8f4f15d43d347ab87f6162a259c4b30f551ede6fe8f1a85ef397473382f71cc11eae1108b4c856f013c15b45678ace158c2474789928e1f2a3b0c9330ec1133e26781908ec30d2c49f4753873e162a01dc03b17091ca65a5821b1711045e08b85ef823217ba2fac5f50e523fd42bb8fec8e5315d42bd8ff08c87069c0ae45f59f463e7c2b98f9c83ab15d424981d4822f386408b8e4a8bdf044c78445e99c6a43b47ce45e18c1617122d3c0330946473a173c1310b2e0b9a2d2c21b16a1162610f84488b0f019c010452587420e2477b45238e020f6a1aac35503c105160a28143004112ce10e822916c112767d281171e250d4e3c48cba86730b942d383530671116e0d580ff20f111661a188c688af009c17f87b68817124c5aa438188160e02226c49b214104f60c7813d089500fe2ae83ef0b1900be017803e809f00bc027444b805e32320f2c02f03c9102601784b2873300bc8e94355805e14920fbc02f22bd030601780c083e300bc2d240b9805e02e20c8c02f0be9063e0178190831700bc2918c6e830b02a40a580da82fb0f645d241238ae6124c1d5801117d104462548666817b04c45cd403b97020f544d0403996222c4c1e98448805f02f40c2818f06aa062c0be80391a9a00bc6a88c43024600943d580ad01b2193431684ab0066339201cc03906aa358c0c7818b02fa06141c6922b07060e246578d271aa235043d5849b03e100be01c83551ac6143c6218123089a0e4c1cb8d41195e1eec24d90250d3202b435686b70d66421481a86e70c861ca4088876119ee036c29d81310bee00bc14b8ce500763404019887523de1bec8e0807f132500be22c8457024600e41aa8d630a1e0e4c6a0849b03ee310c1cc83970f761a6435987290a7616b465780ad0d6e190c06d814908961ab437387610b2e40942fb813119ee421408886b91856351401782c723e60c2c1ae8d468733358c091845708b60e641c183970812353465783930ad6143c8848d408733063c0c585e108ae116c0be81850bde16243de4355807217842f7858703ee062c2f7821512ed07de0c5817d03ee41ea01cc02f0716048c05e894500720e7c2f48d410f76312c6c98117093a0d541cc403980720e2c0c7818b02fa06141ca87c306aa1d4c35b91bb0c6612ac6a847c3805a048c6218c5318ae253c853849c8bd30e541cf8d988247048c2f48d631a7607e405e45e982461f0c69385210bde062c10a81df0bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c4ea90450e0a104c13e866a840f069446541d1846a081a0a1c269028500f601e81d081af105406b90a8863f05a437e42ef842e243a168c2650bee15342ec4153810204c416881530cb61b4c382831f0b9e1d42174c40f2149018e177806305d10cf64938349067a29920c2c193032a065c45d40a981522bec0c249b9936e22f41a789b8936b068c87f88d493572e141a78b86934f269c30385fd17e9269e5ca85f9173113468328b4309a125ce4d38f171e4a126476e8e6912e63c3a024c04920a1269e70d89a71e4926a61ba9075064d269e7918e691dfe269c78c83931e4226a4092858b0af6046428089bb05763c7a4d3c4910046269c2bd811920ed26a67908f231dfe04942c5857b023227aa4b9c9730d370c0c34d49a787263c824cfc035234246424cdcf370f523e6a2cec3cb018911d623c84752399002600491ee83a716740e98af88d6b1124576821f1619190e35a8642932b038c0d3909c926724cc795498f9f323f8c2ba8fe6828b051483847f58a861eaa17fc2ff0fe924a63038261043e153449483be913b05ac46b47b7913a1edc516824914251ede125825515e5061e0c387b7042926061818c6c91370bcc8d9469b852201dc358467b8136226a1e0c30f052901de02b90330c6e1b348ca807704a60f0225ac491096a440c3a7425d8cf61a6c12e4973805a00ac73448c185920c8c166488b9182222c112822312e5253624c831a91ab027c1db841e8f9b23545c947998bba1f320c1c1830f310f3e8cc873d0781055e274894c812b05a404a815682f30f3c0bc497d85a2028a4b1c2cf21c9103e38c816d217d04ee0ce83d70a9608a4634411d845217fc2a583d709d601fc0cd826701de114c6dc91570d461a9c34f86550dea05cc390811d2152017c20780b104720114023813a90af181c42b42af8bf2136c8d4417987d60d6415482af02f20cda4a6c08103360cfc1148db90bbf13dc35386450db632ac04f43cf86b20aa42ef85ed07d633c2028c3cf00a1251e26181c2863700ac18d4945a1ce1a4a401c803172606744e24803834a200a4a0c21d04462b9249fc9990139054e0ca807102a524ee275911e926b2e1c5268bcf01662f6244dc5010b4d1fbe25181be85ef2c6458a84db161d09be13787ef03f20bda2e6c5cd0afd1f563ea86ed8dda095444d4933806638d22c1d0870b0517862d085e08187148406149279bee29ba376ce0314711b0624b84e10dda1b0248fc217044a2d9a44cc899089116262c48ae88ffb0fa48bd441d883a1ff2329c5dd0bca194a3f7c7ef185d049e2bd9076823f049c1cd811e8fe72c243b58b3c8f771dac5c5446f89f233ea21ec43d08dd107e21e841f0336247a20fc43d08de26aa17fc7f305fd0bae20f82ea8c9b412c32642ff85fe3a8a1aacecb1e3a053c7f240c7818e0d52237c1a30f750d562378354924b105c4ab429f853e47ca2acc55908912476227845308aa2fe2489c57b121123fe12b8ad68a6f14dc5834559920a0f4c48041dd83ba11221dac5591add018e03183b491ef28f41278b6e91b70764454489f87460492082c1052035098e22f889e840f098c10345af8bee16ba313c1970c4d031606289b490df1394273866683c337bc23340e181c200820efc1e110de077a15cc941057123567f0903085731ad4164917b0571030e0f081df018641c2460c8c1089121ae2ee886a8a6f068c47c4005800a425429b41058aee15ec8114043820a010a465c1a31ab91f7e3ef9004918701c44fb48c1911608a44b241dd941e08a44a940bf817e0772458c4730891208e0ca834d00e240a215acb7b14f504fe4118b9480eb01d415a4067827e019a457ca0f115b29ec47c88311611225644a8b1491570da43c148a9a05e0082453c2bb058216fa452c449163a0f5c4bf446f84d207720bcc17908dd22661e98b3090b3173c85a483d943623441a78a1c90772264816834d069224b2403c35b05991f565788afd049628423b0c7d515f9060641e876110b105760c0817902b90cae166832b059114462888807107608b4129851090c32e1c5ec8259149920de14b831888e729d441b42819336092412b899e83af0a040eb886108e5228e1a1834f12390a06430828103ad1f9644c87e490b3216449e833f127d22862758724913f39ac2fd86051849227657f8a3b049e2db244dc249145522664938bb6912f0d3c3b5489591f60d3c5894893962a23ec1a68b0e8b0f0ab419583230b0d224613b827d2001223e498834d17b11be637c8d00900f201c5c5486790ce0946128825704922df2433c867160d16c6038809c807b16c401e486b8bca17b42f881909097212c432c86b16551f9643287e4911b11244c082291601222e53d8aad044e25a23c5c0e30f1522268368bb090ef2f541128b848e5316942248b07043e2b9a2bec6010af916962d28217044a2d922b3c56721c11026394840890532e5c4148afe88131124571821f15f907c60f88876817702ec2044825a31220944d08219169520be6228c650b6a317a1bfc37f12fa20bc224488791b6249446a456590c6159240cc8191c210dfe74c8b88830f061c1bf4885910a220e44388831355221e1138223175522162248b0704522612441c22513cd22064ee89e907a627ba43fcb9717260f644d1448f8a82123a43ec3a1024912b64e382b5917e) (q (ReplayFast.packedGroup 6 0xb5e24d8d9f0e22370c24d8d9f09ba0b5c1c48de685af0f741b986eb052a1b2417982d689370f74015849b0b7237d224dc02b07ba126c26e83831bce0dcc30e86b311360a4226ec4dd0a06367c01585c51bea167470045c587ba16e620a8e008a070f7415d82c11b6638047038df489bb0f7426e82bb0582140c1c484cd88aa114c2dc86bf0b8a13346d745c588a6113c2b98ce907b648bc6d545b988a6113c30e870106e60f6c2b98de28a07125c2298dad1bda31543d38d5289bb0f7424b8451089e140c6cd84dd06061a3c6df84190616148c1ac8bea8a070f742dc802b0a06112c2ce8415243e1ab22dccc4907ba125c22985b91b061e9c69f45b987ba008c24b82bf1b2e34fc4d48cee8b3b140c26e83dd005616742c78db28b3b126c347802b0606112c35686b919d236a42b0c451089e1064234830b17d514962158bfe8a47115422884530e062f72281c4dd07ba126c347845508a20afc2918e010a0636fa291c3dd09361a3c015845508a210546fa8dbb0a070c0c191841906162f7a26ec3dd00561cc46f3844b0d5a1ae426e8dab057e378c20a8dde89bb33a46f144cd854200d462d441588a6113c20a447989361a6481286af08f2413a263c86b22c511667378ce8882b148c34c43dd9c1a131c1ee84151b8e1c446d28ca30056112c35883030932348c03b8d7e882b10546d284990d1e328a20ac3dd0e12131a1eecdb518ce328c22a8453006a0a8435c86ad0d7a1b2435f8701098e113c01191e71b8e112c6d284151bf60f7408c8d60889712648f143e788aa114c82a43cf88462e421e6c4511722113c2118b92878f0efc6d88318875f06848a2439d947610ec5c942b998ba0ae219bc5f9167d02fe46b8a51068e296201bc037017d02e601b80b8863700dc2664191806e064215bc037056d04f601b813c831700dc0c5402f806e00ba027c037009d0af601b844a83cb00dc0f2418f806e063a135c1a109d202042ef83be833f067c0c98a5684d306540cb891a845f25fc10b8990842725042d141ff87fa441a0f3c3fd024907661f282c907120f1a0e0c3af0f4106ee0988b90831b076410941899b9a29ea0bdcaff16462c6c42b88fc817700dc2ee85e50bda091405d4127a00e394c8218fa51e7e401424889a9073a400a000ce191e1a3c2c248817b1e02062414a8eed024e05ec78083931e163c3428080011dd9062678581891e1a05ec7808eed092238640c681279e0a0b0415d8e5b1e1217bc7818023024d0636786817b1e0238640c4818d057a3c0c01a89e10e6618c49038e5a831b3c342808eed1c3200062488f090bde479439986310002026c72d41899c32396c0c4817b1e02026c1878f04831338640bd8f0107263bb409285ef117905ee70c8f0b1e1a396c1818eed0f523b620b2c16502f62b8412c8aec82f7096c12a8b5682cb288c5058257144d04860e085b8823f0f9c0b2408984ce2282004c4a3001100de090808902f6062408f829505e6178c2f88393071210dc01b858d0b39048e13d805903750486090818d190e048c4bc82691936325425184910a022fcc39786cd18e6130c3a78c7d09ba2dcc432418d83ce0484011808912f2063404d8dd51a92374424889a9072600da0c6c12103ce25e4011803304d6012c3198735031a37546a48dd1092224342518c7e831b04840ff8123011217cc0c685e304d617c4117890d0b1a0af4203833708b21f0c3dc8223114508be4bc8d57221a356a0ffc26904d6248448b8911120e092410b8d3883cf0484626897918b230cc2518c5f0602140425a8c3c8247079c090c089052604842f880890576062416083cd006e25e42f1826b1ade25dc6ab8c411a86356c0ff8d5f0816048c29241ff873e0222090c089058205ec0c48121074202220c2c1851f5224920f3c0890bc605ec8ce41b78c42253a0c1c07d037902262818183036e35dc6ff8cff192a346c0448d2e836f060c2818cff12f209a413581b718fa31dc63981e718f106de24a81b7079e07fc18d8c4083ff25e4134826b0f5230f46228c3f03cf079c11781ff15bd0f3e4bc8c5f0f52356a0dbc26904d6210c1818d7b1a3e34cc0db81e7045e2b7a0dbc9791a2634ca0c1c183036e25e464a8c771942075463c41838a0600ac2b085e30bd617140c18303079e30f44178e74879f0c0c01582690636346c7028d770b6a0f3c0a481d686370c0c01589790d561ea43588d3900ee341a0c1c5610bc617ac2e2897904d237fc7058d7b1a3e015c0eb814903060c6c8a08d3303aa210a2e6c6070fed060629482930301102e01984ab0ae641d420545c780660eba22bc2fb08ad14ee1e9912a89ab0bec72b44858a02026c40d445789820164736873d090910f625181bc883f3aa40a78fcc81b7107c23d86c0815702ac014814f232e2c5c06d441f892e14ec84c8764882b0c241c2c2c10529044613c8110839313ac0e441c18b8e17320a6c33b0892037444a414b80ae126422b8277098605340a580230e76476c3aa83850bf21ab40499053038213ac284874902e6029c01883ae88270e247f4440f815a07e43ba8674866704541994327804e0c9a175c41f04fb117c21e406580ca0baa11ace7d0e263b4c82e831d0e321d1430281eb226e465481984d509d60d2428484910ec606bc2518677207601fc3c091ef04ce113c38d87250aa2) (ReplayFast.packedGroup 6 0x645098dc5145a1204095811f00fe27ea172c2e5008303742028361028e1c742c59093074a010416441a987ca44a2090c5f903521d6c090857f0ede174c87741a98bf21d0c3b681a8835728ec18a81ab14b50c5651d82f90c06235c0d082730d4e1c6c3b48a571cfa296217cc225142506ae52c83f305f206ac75842f994ae0be438f86a911ae181c8ac87b70fa21f4c2c889fa85f3235c73e8a5685cb183462e8a4683f70a1446b83bf0d461a345098a47080e162c29681fa85af24fc04842d58c060eba168c33d0aad031642280c4857325844ab822512a50ade4cc84ca82fb01fc4da4089a1721f741ea817c8007000c04442b180060b420a5c00302950a9e0018928854b000c23741d180060742150c003207d0a460019138851f000c2d7423d8006129211dc00313250796001823c8323000c246418f80061c8a0c5c0030cb105ce0018172823f000c31140db8006192206ac0030bb102e60018726805f000c390400f90b628dc2b24003823e00bc06d80030476003c1c5846903ca33146ef818f18a100be001823b0322003c236838b061611ac23481e501720a1c0c584550646107406a802f009e0adc15c811f198a377c6288de7022a0c0c4df411f8476003c23481e50172062c08f8ccb1bea0c0c8ff411f801e079405c818b051e334c1818423023d0a3e05c818b23fe48141818c6081b7000c1c581e5031602e40158cb91b56036c6d74191801e108c0c580b9051e047e08f800f0476062c22a845117be10ec1ac82a0823f10dc007c2910476003c08f818b06160642148c451089e003c5e68451089e1154007829117fd003e2158003001e0a941c58453089e2f9c22a8be105520ce40018395098d0a961b3823a801f062c153807101720c0c08f81e50476114c22782a5001e250a153c18b0172113c08f8a5706061154531845314d6079411d800f86ce0aa46698db3001e3802152c455089e0ac4531411f888a047c21786e0823f079405c818b08a2113c2178beb244a0c0c6698db3088e4894227845108a63024001852d0ba2172c60f838b208e047c03285b7001e2d8c60e875913bd0a4611d835717d602e40c5828f85f20c0c6e1423b800608ec1d186148477000c11d838b09c508ee0c580b923f2187435987650a310646228844f17d629b40388948817302e46cf818b01720794147823b0522064415282a706ae0b54228844f085e111c60f84db18350b56228844f085e2faa153c2a50316079411d80b9051e0a440c8845508a2113c5ff857108662f82152c18b03ca08ec05c828f0522064422a845102f20d6c2208d9f085230045ef84db1809064665a845508a206440bc835b054a108c5ef42a588aa11441528a6114ca367c26d842714cd064622a844f0322298c15382b197c201c449e42a788aa113c22885248323113c1ab8191054a295a0c8c00308a2113c1528a6d14de367c16b84db064a0b9420d8a710b860642152c14f1acd0a46147823b0316114c2278291054a29ac48e835717ce01c44a142a588aa114c1ad835914be2f74038893885230a3c05c823b08aa1144229829106b210a45fb429188a2114c2278c09086610d45f38c1506a23042147c28f03160a44150c451086e108c5248bb300e224aa148c28f031611442278a4b179a10ac5da807112590a3e228844f087610bc5e6423b8172179a0c5c18b18d607961d18002831702e4640802d00060e2c64591f90c3a1acc18a8c9681b7125414791f881730e7c001400f88b2278a001c0030172484c1ee84510006036c635864f0dd61b2400780b903160a52007c003193a02e400782f306120b54642418b800602e400783dd05760b040c58c92831f114c227811505620f9a0c5c3690999036e1d080b980060f7464080b918d600b406d8c93082a325a06dc003005a0f741c18731191502e600183dd071a322c1b9861d0d663a4461a400f8a66000e00183dd0a32003c27180b90706131205cc49708a6113c05c85e700560c0c14886b30e020f6c2bb85808173003c1c484e2801f003c2f38393098a0e8430a92050b29003e015849a80070f7426e82a1092e003c01583030dca1a3c0018db7061602e42118366817311445d94003801e0f74150849706061a3c26e80030a060e3465e400387ba0a8400780b90b6a00ac24b83030d1e35b4228844f0ac20c2c20c852317d60c8c21d8a5517da000c20a858f1b59000e00185d7217a0f3205cc30308a2113c05c830b08322fbc21c8bea8173125c181868f01b607e46b6400f801e13741e0406587d22f12007c45707ba13746c380651b220dcc374904b0616003c1af83231b060a9c677400f88460a841ee80651b220dcc377867f08ae361c1858d0f232a08b4152818b08da11a4235845108a610ec21c80b9001e303c53484db0b39003e1858d0f047619bc0f28d2b001e359a0c5c3dd0616114421c842317de16d46b3406588ae361c26e8451089e10645e684571b0e0c2c20c823b054a11ac234846d03160e3403283230b7e34fc22d879d12ed0196032831b0786063a2cec0711295140e228830b08322eca22bc3dd054211548f386cb09ba0f0430e83731b220e3465a84571acd126e18186e4854f115422982a685af0bec1818d8685430a846fa849b0726367a150cc6105ae36cc1ee845508a6113c01a82a10d7e1c041ed85731c01))) (q (q (ReplayFast.packedGroup 6 0x22fa03ac075136603d420086f3042503d62ea807481b314b42fc81e080eb25fc03a81b5139610ec01f89a310d21a9c34e865f04b226cc8e888bf0f5a0c4c0bc89c10aaa036421189c3016604c486b80f500da01f409140f590d21a9c34e80b30262435c1ef806d01ea048a06cc43b007e06d44e589a304b2474488a838080eb06d44e5843b007e268c43486a70db6096406c88bf0ad6271c2fc89bf00ea0d841f1815524360c6416dc06d09ae41da06cc9c9136610ec01f8321137e05e44e088bf036a272c4d188690d4e1a7432f825904d2108c4e1835f05b602cc09890d7222a311c1b6853100da479c36780d88703108c4e143218626268c0da89cb138e1eb43d788bf00ea020427485f904c221a41f1921b22460ebc353869f096212bc269806d0db60c848dc862b0c5a199c1448549005d07860f082a4854f10ec01f41e18a8e16120dac8bf088e00fc4e389a30c0e25fc12a90d30d4e1c6c1538439138a21440da81e0854f1fd44d941b592da13ac4d189c9036a07f41c083ed12fd06d6275807f1346068413089c90c061eb43d784b313220efc8ab90cd075e0a9c353869f00ae13240118ed30ec606d402681390c5603c441c8172870313ac03f86030af612bc1df90cd075e1a7c0118ed30ec600cc3de914c86e7095c3c9827086df1004514433789b60cda0dbc495036d0bbe1778918864f101c16642f599ba214c4c3822513d50176844856300b90bb617682f4861b0c3453b8a8f08910c365448a7b04362ab217acb531612086c5d742ed923e1622172c23b0e3d08be3c991588427168c109822e853b25841118a42851706840de42838abe1d5a13dc27700521844356828a837b17f42938c38835f3a4435b8633064d06461038275147d04460fa81f312e5012e0258e3a81af0e8c00e404b9f7e012c7994059861a24da025c04b00b23f02025c04b1f82022c747404b9f823a3c02580930132035a025c0230066044402581910c550166260805881af008c7d984910066353c7d880d7032218ac356872b009a112c7d387111f5a12e48e58f4909f209e40118491094600cc0d7805709862ce4335877d20661724099919483233ecc7d884a30d7240d443a81911f4e1c447d6827923e60a74899419184ee0a747a440d78046353c23d81911f4e35f43a584f901ad06461c4839f1f76143c7e1411181163ecc0118fb10066012c4c0862b1f4e1ae481a871110ea3eb48f99133225a015c36b86f50379022e01184910cf50166141827b0922128c01981af1a9e04440c8866b0cc619a431b86c90d9a40ec26f87ef09f23a3c01180590116479c671861f23ee47840408321032a04c407880db0db906461418491032213e426f89d70e710a0e17d8e8e832304447d98d4f01ae3e9c3848fad01163a3a088c4a317e6440c17a40d7894618940c88282811712440d78d4f0046016417d80d705ca022c278811105da1cac39b91ed03221382176c50d006a09e435c8e5f0c220bb48c891e1014a3eec1d48380832315242c9852f0bee00bc5fe411185f601640118491035e128401a8279022219ac59c8669164a399431586350d9240ec2fb91b923ba338c8f087ef033604b42cb8190837b00d435c903505da46441dd87ee81af016417d8023035e128401a8279092221d467981bd0ce619c481a903b0c6218e481c86cd0e5619a48dc8ce323c213848f6836f025a165c06b40539d0a014c7ad430985960c2416443619346271c45f87b1137d0b6e4d189cb05b6270a1afc9a313961e0c4e1435192ee007219ec6030bfa309219cc83b06ce406219ac1af16710c9601480251c2501d6256807513a20d04464431b84b2441218ace631e260c0c78e42f99d163a347a38fb71f4a015c4a642d1803a0f0415d82c11f8a38fc7e18faf006a12ac31586b9066a0e247de41ab88720d9a00ecefb05a23bd40d58eef061e0e4c1c482951df20e7c15d801d12e506ae0d58e5885cb1b1c8f942d19cb2385c77d8efd0136008c28084910b4e3b5a0fdc4830acd06ae0158efd1dda396476d84990d35007670b8ef10ae6124c77b801d0669067e40b88688327089c5ce412b9d7e14d205fc193044e345201fc12b017e294c01f8a3b033e295c1e9889d14b1067e0958a3b007e180c46b81a104e61a8439f843914ba284c1428531084630e452a412b94760be401f40bf948e00fc46b80bf14ae28ec0d5895904520f640b58a58817f28ec0d58417007e180c4ac822904e61a943a286a70db6235c0bc8a5101020ea43e887d314b202fc09584e92352436490d8319075e130425784b1052e464402c8d0d0d7a412c51286c90cd2166c153403f94b200fc0fd895905ca289451d821d02361a9c38d819f0996235a0cfca3b03f6256452c803f05ca289410e811b0d4e1c6c523845f033e181452d83d514a6119419d82d109ea1992172ca59007e0b941a788d685cb28ec17281fb12b200fc0b7822314250b9601f845f03f625640cf8a5914b60f441ea8a53148e0fbc3378b0b22522d3c14b836914aa29441688a5d0b2e13a488c8f150cc21c4a0fdca5b0a7228ec51281fb042e284a0fdca5b14b2291c38e80c90fea07ea095c8d714b2181c52880bf07c500fe52b8a5b14b2235c523840105ca256451d819d04c218340a3858b007e1bcc2ad8a5316be289410e811b0d461a7c34891210396) (ReplayFast.packedGroup 6 0xb6671a8e130056004c72581b71c3909de709823706260c8c13b428d872a3942008ce491c8600447284277a3ce391211bce4f002609dc72382370602384a13bce470026140472742379c3a0d84711409984ee18fa006c4910eca1abc396800d1c6a392c1ba8e1c801b042409287650d5e1cb435987010d6e18ec35686e700560c0c2488ca5062e026c04c800b001a00cc7958ce71e7211d42bd891323ca11dc24f84ff224e1cec11b80c91e7a34d41c88379133508de1f081e10e261e3a0b5cbdb02d626f20dec2e91975065e5c3819717a624bc1468bd9037a2edc2088257162906f60cb8bd3125e068c1468bd9046e2f3c1798445149a2e1c49a8861063e01a488a81bd220a130424b834509aa410416c428d832e110c1b38443176e111c5268197125e20ec03880a483d706740f5805a832f08dc5e7843b149a10dc21c8bb717b22e1c059c19701660c7c12c82fb222908de211823683d71a8c35481ea846f2e1c11b842d085e218211bc92f17a6441421584fc84170c84749414b867a3a22024c0ed0aa200bc28b820a805b124401189a880273e7c75080131fa63fcc0248161000200b414686b71c9a18ec6ba8f4f029608da0d7c12500e901267f980131fa60c0c7504013872601241e08e4d00920aec7ed8161024a3fb40008113052601d475080130825012617e8e4d1f3e06bc7268fe31d42026c0118ff31e763d3c019804885fb3fcc7e98f4f09323f8c17e8e4d0eaa1adc31d90511d4106be089800102320e6c7f6416187463fd41d08fd3072e3fb47268f9f035e3cea052ce8d014a3b2470a87c91ce502967658ea907ee3b341a08ec71d1a15dc0528e631c2a125c0b083891d890fde1cf8ea886830e4c75442a180e20d02100c07f01720a8434482010ec5077603881dc841b087410640bd84b602f21f3c3ff10f903ae07480eb0c3d0e0e24c84952041097642c8330845b075c00041f594f625a406789f6831337240c441f384ae44120f1c881183214f20eac075019e00fa093c3f70de5034e26d81b4815701c450d40a58742001675490071f9a049c789841f014a40245e485b503f240041c190031f4a12742bb8004814b02ac7b28e530a42049c789841f1d5200a47a88fcd200e3e940f983e7025204ac116877f03c6224405280d30c96171c79f412b80ae09742d44129930e1e2c50e40ab824e3c4c7548f511f9a02ac8034127824e401c7e690090b6a04a47a884c303623e9480287df1e7e07cc22484a303aa02c47b2882d07b64004287812a83e707d40f99009024e3c4a20cc4f301450d061a090c487530ea417a4417910a0bd40ee888b1062405a15cc22513a5064e0c9888c853b0e5c00e4227844e283c4a9821d1415089e1138957042e2552113c2230432288a0eec1dd0572089c14e441582e61a1c0e443ed86920fb21f9c4db0a090fbe26d83ed888a01d2108c085236e084217cc2f91d1a053c7cc43e9872a227a121c54503ae147412140ab83da02aa108c21112ed0ef627483bc87cf394c0898f1287c713ac1dec5ff0a110ee6200858a8513101c2c541eb8caa1bd43ad83c3195200d42fe82612346340409d854b0926472c250852f0e561cb435c866705121d1c27680b883a32a7c0b78ab28317128c48440b18c161fb2030c60703a2087405886a522b203bc0d0826100fe062c1188060816301fc303834d02021a143a28629039207ac34984d9001101860e8822307c602c4378864100c102c60e886f500c219143a483e680c309840d0807f01de088c1f1811f00be3b4c0e486d3036208741a689cf0c5201bc08c8045077a453433986712066070c030847d0146187c01e80b107710ef62a984a90779097626d825d128d0f9e13081a100fe03bc0e8822307c6047c02f8ed303920d3430381eb0d2613644a384a3209e19da1f1c607069a18f434f8741139e45640f587a500e209748ca41d1869a01fc30384eb03420efc27b9157075e433409b86a30d3e13643488ed30392128c00484b722421cac0e887c0823b06cc08e43dd868e39e2197c0e3065d0f6e73d877f19ea20d21e6c70701eb1a7407a43c3833a1be402d416b92622f5c1ec8b8b045205aa1ddc4e90c0a2ef21d4c34d202d045e08b85e8874b02f45d4439d87f6012a1c6cc0d0b610e0612d81cc86db1f3c2244361894612d219bc19500e20cda18fc86919c23a02128c763143e071a0e6c5fb063e454a0aec0e30e3900de21d8b07006e038c0d3909d087605242238445073a094488383ff072a0e4c3eb8fd706063fda01bc43b034e038c84e8b7102ba05dc223836104a22eac1ff859f16a200dc0e68e8686c310ec0d380e3213a2c1c2b584470fae094475283950c850d7e5b9835e82d705ac5ec421586c644a41b341f787a6459c843853a806f07dc01b405d80ba08521afcb09049a2bda19fc6b51112085c1128b6886230b841ab831086433cd41908e3e867b3cac7cf8e351f42022c7cc43219f8e0b447e2808b1f710a961c983a10096102c00e427984b61e6a135c34f107d084e19f826a82a70d040a9418d8c0e0cf2054c01b0319015602a80a883e309e44cf41e189fe0a9204ac195012906d6420911e824719e40f840f592c63a0203ac123036a272c4d180f5049a26744b68075100627144e387ad0f5e47642c888be824701d442840f5934601d44e289c71312)) (q (ReplayFast.packedGroup 6 0x1c7c73e4065972603c403a891b109e21345ca87cd01fe43c443f855d07a213ac03f860503461a24323905d0ec6235405080570066008c8ba8b9900ca1c4c3a087b5230e16a40998d2080cb2e4c07880751236213c4268b950f9a03fc5bf90f100ca1b4c18c8b8d0552076207fc4eb00fe099c0d18cfd05fa21c437182b30e261c7c02280471da641743b184c300ae074c41c80ff0f41074e11d811f038347bc075867281ff01fc07f40298216033c014811e81e304245ca84eb123601fc5c986050f9a068c426884f01e2119430d921703a6118a078cb9512361e545c94065852e070410a80f106c6019210ac91b109e21345c98b950f9a0704084821507a20a5c5bf832f044108e607183d10249088616c8826842b01fc0d18cfd05fa21c437182b30e2600d424884a11da61a5c0c7905c83830a5c5ca84eb123601fc1338b930f9a068c4278075042a076467e82fd10e20acc3898045008e3b4c82e87630b52070425c8133023d07665c9887f21e215740ec8b7e842b01d414b891b00fe2e4c5ca86050f9a068c426884f042a0f4443f90f10aba16fc8b18b4d1722435409882e4842b13ac03f8267034633f417e887105661c4c02380691da641743b184c30972047c07fc12f025a0942078c313123601fc5c98b95021203c417e86e30566008c14f40f180ca04243e68b951726246c078856b09d601fc30287810c36485c1b6846281e30f44084803f123601fc1338b93172a18143e681a3109a213c41380ff042a1e5c5a68b9121aa04c43c0861b0e26047c011803500d20236078813880cb2e5455087cd1726246c11083d1011a2dfc5c680d5104e08d414b82c500ca0e3c092423589d601fc30281a30a5508865ca8aa109d6246c03f8109034621344278cfd05fa21c437182b303a71c4c2488ed30d2e41743b184a30066063e26180570046013409c862b0c5e414c333807703a6251a046c3d116fe035441380ff0576023428540d587ce0b3202fcafd11f20354507805f06262c241a38081031e2bfc150807108462c1c302861a831f23e406a8a0f032a017c58484e9068e020421b844308562c1c5868b050c0a1194295859702621c7c14b81b906d2063c4bd823b15c245ac58180ef057e29ea0c7c293086e2c1c06a8a0f161223e402f834708562c142218b0d0b2e06e41b484e9032a0204302852b052e1064169813110160ff45d38b0305320dac1d5835d1be2323c6ca84d70131035602f8313088a10bc150405f961223e402f834f160e0d3415a405f9602017c06a8235086e03565848b070a6e29ec275818f15fe2e8406a418f95fa0d5c2b58445141e0e1416140d581622c3202fcafd055e2c2422485ff1602202c47c838712f6066c110839b160e05e4581854b14f6099c03f84eb0782461c1f184b1095e0e64050804500be0ddc34186850dea03548548d01097e14543be405f80fe099c077854b033600f48f78d010ce21bdc37d86f520661a1415f818f038e017c25f823903850e6632083990c790f063a1874107331bd47698398873711241578b01070e25ec110897719761c5c38986f51da633d458183999a0200f41bbcb0906ee23e21c3c3c107350dde8d88a7a855f2c0457e8449055e25ec1cc8b0714f632ec38c81010e263b4c38b86f511f2066c0de80450e3e2c2458083870bfe202c406807f09d609ac3b183c3047603b4014837687872c04570803d1a0206a458143999602112457e82af12f60e1c1fa804a870f0f641eb8b0702f22c0a157cafd08920e1c1cc83c1160e0f4c58182a9055e0d5c3ed43c1886e08d6211823487330e6457e43b78dbe33f42e9858287330e641cdcb07070e283c4568aff06ae45da1ccc40300950ad621b8afe855f22bc57f423588722bfc47c8b09161a08d415a8a0e846b2bfc5848b05161a165c47c82af046a29ea157c43b160d0a8657f88f916122c14580897d0da61d0415082af16190a8647c8b0516122bfc580897d0da61c4c73e8b070dba191c22082a1141d0e1e88383fd15f90e1647c8b09070a01c457f8297160e18141a78537070e2c0404084e90a550e1e2218b0711f22c241a78afd05522c0c22486051016203458687b50e321d141cd838707aa0e644bd438795fa0aa458182ad052e2c1c47c8b09069e14dc25380ef070e25ea1cdc5d30aa6153c28385090922134c5924399855a0e1e38e83e706221bfa1c2cb07161223e418e8a7a86f30d3c1e9854b094e05b415940b18a8602c21bac2230ed50db6248838686cb164423241438732050a0fbc60103ed0a860ca82a086c308a41e1417d88be05f202ac301090900a601480548683084c23f4321869229020cfc259033d0ade26d89ac840b10dc03a420384ce080c102841485670d3c15b83b684eb337c45c834f06d9064613a82070566064217ec34f0cba132a0b4c77702d2186a174c9ab12310b661f382c8836f06dc17742bf84ce01fc06d42bb81fe0fc4871850a8567068446c4193911a088c0c9427787263a2a11bcec1155506de0cb89ab069e085c5ac41af836e3c9a008ce4f04ee390411b830f051a00441d08117035d0a361878384802309dc7208013046e0bcc14a83850576392c1cf8389002109de0098e3505b209dc2ba828c84ef0b6471a8e13002608dc72787650d5a1abc72f872d231a390c15f827706ca0acc63a83f912ed) (ReplayFast.packedGroup 6 0x15ac2ac80f3109610ac48184451216165c482883d0332221c08140f381d6212c21589031216165c480854b0ad6156448280f30b6a420402f40f38bfe140427d857d03ca1d7c0b1871b1ced03ae04a884b0856017c1a78095112a212c19d8445107a439459a82cf063e110c5a04095886e025402f40dd8872195c19f409588760d1c1a68439164e224c58d803f050a05e44348b1d0d4e197c06e8423012a189c58f40dd91260d3406e844908722c9c21d803f050a0d1c58d8179163a21a4351875b0a961a7c0d0826101d6445407940eb8a0213ec14740dd88760d1c1a6833b08720374075843700ea2c9c58d803f026605e44348b1d0d4e03bc32f809507be03ce2118b1e81d70d34051c437161d018602f84010872018419d834d1452242c0c2888709b64454211890280c310e405180610876221a030c05f080213ac0d0806109b62dec27b86f30876089a030c05f080210e42b5898b0de62bb410e825f22ae084c03081791659028e02f8607087213ac075807f22b2456c5e186a709b601c417d86db1442028c1b78359165903ae45b890b033a136c49d40058ad6053402f81a100fe181c275836701d6001485988230e921c6c3c58a212232286a075cb21164e43dc3c983b1007e2654579400580fe060c1f380050606186a030c4db00c22cca068c25b02bd009e7ca8fa11e8a009c73a40cd886203345d58923175e019421a8a4310622ab2066c429148616ac5ba8baf124610945cb833708722ec205ac4eb00fe099c10182008037006c14140a1886e0482031c05117ae10dc0288bd700c626f406683c8813f0344079409180e216c41d7807b00fa001c09c406380c602845c5406380c601445eb842317a224c40cb8b8b077e1a7c353864504c2066c55a807f013e043c08f81310121027e498805117ae027c31440918876293a031c091126201445eb81971716181c031809f911e10dc5dd40919716065c55a84eb12620efc34f8ed30ec61a8c34891570c0e099c0cd887b10f2024409b84f70922128c261809f0ad600240248b24813f065c4988ab522ae066c275809109ee130c1df869f1da61d8c09b84a3092201fc3538645013e015c58c86a10d46181c022804700a22f5c43d887917b6122408e8b5d23de2f2c339903b0846194430f80eb0cd22f440e580cb026a0dc405a4091911e2eec028843717ad01465c58051137a0244050c2231631014602883ff220e065c3028931069e068c43d88791716441428883651569014622f8bdb014201441e887b302d6041c337837b17a206ec89a8a4e81431024048c19712620d3c3dd405183fa24c40cb834f17b6024438c874502021c4c76981a3156a01fc0e4826b07c6028401991ef004633d43398bcb0c622e2c028804c82db15341a7809105661c5c0b68d24837724c40cb887b10f22ad40a7c34f0c0a435438c874502021c4c34b8ed30e3e04c40d1826709d620c403f82bf039241741358795230e485c01884a300ae01b424881d3031d018e0ce82730d4619543c390cc809f08a41eb80ef027642a4911801e8057110c2168439037616b402784bd07460e2c1ca839f088e0b3441d80a5000a0e0c0158063007e1cec1aa40639076001405282ff0a3e0c541818e55029e0ccc19c404f837617042e18541091e013c03141bb88720e54185836306ce0e7c46041ad93e243f453c4193848e15120c1cb4109b62cf20a8c2b7136103ee07d820e827f06b415e413381620a12090c0cd024903ce03e80a0806f25a401b89f68117064c44682b9134901de0ee901680b3016471b839f00b238dc1d0801d1c7e016471b8e3d1c220e2471c8bc90021016671e82871c42384471b802b093220643b286b100ee004202ac491004603cc099812101360c04045850100aa0164796413387420e4c1c4839f003a0b44025840f08163cc2090cf2f073e0a947dc40f38022036e744833d1e560e84146839f003a082c205804a81a300c4019916e819b0fe421c843b01a200fc13f80c90199034606883a30a3503461d084390c2610ec20485650fcd03365dd8bb9161e09a4211909f176502e60328439011b01941538b7f04d205245ca80b9172e2e642fb808d171e152c032884f1236017c142881d01b6195c5a6882904ca03dc2118b910262165c84f82e701e616f406680d100d204843b687710ee612bc3488173057e060c8b740f38bee165c2dd876d0ece1d6c01784f90afd036e13480750baa185a05cc0650876246c0328b7f01b6010403a8aa100fe1004379803f169a019402f84390171036e032843900ca2dfc2008359145200fc3068c5d00ea2a8448d807f0de62d3402f80b9850a08f421181ba811b2dfc046806507d619bc1b48d0d052e05e45c681d9007e246c211843917222e64707870b0db20c645ca408d80ca10ec5ca8065011a04cc09f408d811a10e4032408d807e023410a803f172204c4032860d12362a8403f8b4d00be0a1411e80750d860e2c3cf408d80ca2e5c1e78b4d0a9a269c5cc8aa109d609940328597056202e4080808d02a22dfa046c91b01020994426884f04d204c41ee809f01b608ec011806901e6023210ac42300c9076621d806482a305e45c6413382f22dfa078c0cd02a1019655087cd172a246c5c981a3109a213c133807f01e201d407f81330c8e0194050810f01b504ce5c9891b172a)))) (q (q (ReplayFast.packedGroup 6 0x10c01f84db084606d450c8597052213ac0c4405d800a00b400580030426087c32b8a0a8087000c21b800b007221a4353869d0cbe440440a88130d3e096404a854b0c0606841308003084606d47578b1f09ae01b42cb828b1c1e311c017852f015a21bc8634039800a000c21c8b45143a10dc59180b308462cda00fc1a104e61a8c3ad86f50caa0f5c0778ca923460d84854801f006a011c25782a30c9a1aea016c0030872018c0cb800b000610ec5089101014500961fc861280433174020400b800610e421d8102800b10ec001c0030042069402f4003804a000c00588d111ba13ac223890b000a0082005c05f0042000c0128095001611241a988b70ed6243447d83fd00b9002e0018021004a025418d80b1121500165d0844511f9000e0028447004a025402f8021007211241a980050c0a000c005831d035a05a44b285a1019241f4122400b8072112401680050b5a017c0128095004201c40058a7e807302c4002402d88860012005c1a30c0a39f418e804313121dac38987190e3600b4125821f1da61d14005400580be0084012800521ee2a1c416882b10622c9c0a7842b1675001600180050105000e02f802103460094302809513e21e4c8ac8003077d001601081a3004a02540d380e303fe11143fe8a7d000a00e417b88708107020c02f8025012a1dac01040838042068c01280950106173c275888b150e27c42228a7f09b60cc429687ab14f9020e01081a3004a021c4f88a2112a62e8404181190f29021e043805f0042262401240878042068c0128087150e2e842228a7e810f00840d18025012a000a041c025012a00843e387c501fe27c2016c4eb0e261c6438f8ed302021d1435487630c521a4c283802d04e5000e8ec87131da61c6c38f84eb216a442c302831d0f2a41743b18023025608c411982bf000602d4086856f04561a548f7400b8c0a13ac3498871096215bc00184bf09c21cdc8299035010e070c00580830fde0722043c1c7038a021c0df4043895e139c8974025812e010c5748265004202a4300856b004a215444a884b067610ac2228293166e287406b8b31113203dc05540d787fa0aa416240ab920e19b403f8a82812f010c5748265004202a4300856b004a212c48381a3130e09d41ec80ed0856111459b8a1d13da19b438b80970ef5010e01080a90c0215ac0128855112a212c48381a30856111414981a9166e28741888b31113204c44f6871f0156261c1fe812500861bfa055c90701de0afc54140a980be11240588b45004a212c0558259015102ae22480b1168a009444a884b0676008486586a70856111450e80f5166d02a62228a1c804b017c0128987004202ac5a2831b143a035c86586a70e3602a206bc1a701c642741af40ab804a008448380ab0e32040454189cf025201c42218b228157182448381a308c902a648381a3223100960108609120e068c0848025089202ac26784670e3e05bc35481090c12241c4cb855f130645640cb80b1168a0d7c05488a91add02ae08487f319ea265a012c35300432c4c482805f03422cf430380211642035c13886a50e8a00945a087a51501009606b8b3d00be181c0108b21004a025448280b1110a02ac8838a810f46286a06bc02501ae02c439488850156017206bc0251066219c075878b01ad03ae0129107110a0126832915c8043009459e8095120a017c0248985110a1ee40758229043a157c4c18a81015e03f4058858d10ce40bc054802081fb00940248b1301af0fec44240af89d6068430382711276251434f8491001210fa024c04901570ff45894049804a0124394805d824a03f40fd805d21c217742f681228093241459e804900be068430382710d4e1b6c5898b3d120a101c16c80d5052e0d5c08e4049816220cc4ca8866804b2c4c59e8095150213ac482805f034204dc1df869f1da61d8c02c915700fe181c1d784f7094600cc34b86a30dea12442618057015e0074012881f1042035c22480ab0216013c0248b2e8157207c4108905130a063c3c580aa815f017c4828a8100fe2cf42758059021e2614023819b1626032404a881f1042181c1df9157026e0ebc34f80571da6035c3b180af003e03b40e0410f80b22cf404a881f1042241408480e3021e286c22485ff00be0efc353869f0d4a191476986970e8a2a04275869322ae1d8c4e79187096212bc0198071031d043e589805f01af2cf448283bf0d4e1b6c06b815d080e286c1f3820905b20b345a0829722020c6459083571651035e1ce898500b20f4408a80d70b1502be22481090b6603ac0878049809233d45734049920a011c59e809500be0efc35287450d4e191435186910d3e181c130819b104245c46858a8109d601fc1f1825f22ae273c02481730962130c02b80af0669047618c8b2881d7017c59e89050336042402c888501d6040432286a50e9243440588b4110662a043d28445164103ae02f8905167a02543148a80812b02544258445012a03ac1a7833b109622542158b3508862d0408e805e812b0254075c0eb08920cec47d812108720dbc081c4371216017c21188d1020623f2090c8fb0676212c221842b1216240c02f8445023b0f3441e40f389ea21ca075c0f3086e03ac0798439121623f402f843b11a2108c081c0b3120503ce19d884b112a215407982a90fb503ce425844301d6) (q (ReplayFast.packedGroup 6 0x1f42218ada80fb111403e8a0480cb02d40328aaf0152092400140a980ca2abc56d898911e9019606080b500ca02a447887ff10022aac50284ef06760d2c03e8aba815302d405480d913ee2bac00140a9840e02d42cc88e3122a233c19088e7063602ac00280a9210102ae19d88e507ce0c9a032c0b50b32019447888e301560934190844511cd019606081a300ca2aac2228abb0696446438f86a901ce25c48b0800281cf0ffc8834065834602d42cc845f088a036403290690641036612689888183030406c40dd814e0f5456440b581ba2a6c05a80c101ce2a5a05aca9901ba2a6c4708439152e0d3c05a8a9281bb03740588a9c81bb039c06e800281cf10e454e80e7087627d2073c8e115322a4c88084371529037654c88e1152e0d3c0f98a92814f0d2c1a780a7032e03cc55d40d980862b7200ac0150289035e06b8447140d035e55680d704aa000a06bcaad015a262456c40bf9116000c06c80d7015a0374300896907b232ec22e87170e262a2432a86d3088e27dc0fa80bf03de039c5528a9f0ad22aac86d83e5154620dc2df40dd955a036606b888b0ed5035e056834b069e110c55d40c180862abc0568adb069e02d600182250ed502ce14e804a815b23cc02188f5000623c44718225015a233c3c2844311cd02b6021844711e9016e22288ce8087010c47980ab00b6239c00188e30a6208948c2809681570694471405b808623cc00188f1065a1c7c35483c511c5010e0218ad9155a000c12b89888087010c02d897108422aaa02dc0430346117c1a7805b0fd61fa44b483d919761c5c389875b0da6000c44587cb0f2206f41db861903a22a2455284b1095e174c2a490b709a6198c0b8918f063206a4551405b869e010c00f81a306a6111403a84db07e61dac2ba825c8087007c0d18043069e08e4265871f0d5202ac056830d00b502b6055823915121f2c00140ab81c6069c8a140439556038c0d382390086450c5464043843e0a6a00fc01f0b5a27dc50281891311007e021801f15762aac18d833b00fb02540cb401f808643dc05c90f7155a000c298842b1556007c553404386960c6c555834b0bf6010c8a9800700fa01ec038915502d20e040d191190e2a1b4438b86f509b60fcc231825d060e0c142e784e5089a1ab435b84790d72397c37386330a5e1d1c16e804d1a0233dc0dc40a7869e029a054c8f111ca02a41ea80f311d502a61a1834f11d1029e1a28ac2814b25d44a8910100e9028e18d90f710d20cec35380f5012f10ac476409590d21a9c07a842b159d01de2ea807707520292049c4170ba9021e26d8062810739ac0c68263175502060528fb500aa3eda030c8f504ae238a02fc491062d002e2fc834d09b6002a01ac2970069017646188e2809f165c707906306d214b43f1404383460e32020c4e9207900e6049811f0216029c345403585920c3c1654031832228fc5218579147900be09c8031006a129a016c0e903e100a632b920b0e1e03ea00cc4d10031007e1a7913c80171e343a48771219d001645d80050052007c03a88c9118e0d243b58417001602c4466402988722334005c01f00ea002c4628005116602cc45d401f9176002c46280051166110c4668259086e231c18f9105059e0cec87289b8801723240058423118e0d2421580748017232421688cd116a0014459800b118e22ec12c8b4709b6109403a400b885a233400288b3063622ea002c42f000a002c1f788c8801710ec46388c907da23142cb843b118e000c45d82eb04ae437a002c4471199000e02f8003000a10dc00f40058072181c005802f000a00b40018439077e4564429821d08021bcc0b2401f807200bc002800b00821124014803f02ae007a014c6a70c8a0174021802f0082214c22486a50e8a1b6c35186f50d3e002c01c80950212001401681a104c2000c8808813102a0fd40308b1b02f602040aa87b106320ef4023804509ae134c0348297094200a402782cb05922c7445380c101ca0d42030c003005a010401781090072002c353864500ba44041fa885308921a8c3ad869f0c0e0254130835902f22c74452813b0a96468c0f0901c80bb000c21c8005001600e404a8a21010e2c9a021c04108921a9c3228003087200140058039012a00bc1428157003e01c44e78188803f00bc42984490072181c0058005005a000c00f80a28083000c21c8005007200bc084802d00820a14030818880831a9c0058039012a00140018439008228843c68b268083002c01c8095000a068402080d3007d01060168003080218342b586a10e7e1a9c34e869f0072181c005809504c24404409881500822c7c2cb828b228e383c3bc80d90a1e1a0485e886f0e9901062118002805f00b40018439005e112430680430082262a021c039000600bc22480050016020c01680030c1a010662e906f008100be021856b000a002c0018039012e020c04a8603000a00b4130800b000610e421b805d163a0a1401f81790846434c58d8b1f0d3e13a42cb828b217a15b4017405d800a00b4005800322020174051ca1702f2285204bc02d0016000c21c898b166603740bc8437165a084c59340438ad60014016800b000610e401c80950086262c51080dd0b9a10dc3538b270c8a021e03889cf150d020e4a991010409010e01c80950006152c3018005001606841308439086e) (ReplayFast.packedGroup 6 0xb40038003002a09f400f88e3155625a41a7802f154e446438a8eb704f227dc222801f0006238c555834f22321c5475b827913ee1c4c369859700862a2454f821907f616b40328237017242ac198897d03f214b455180730bb62a9482f82a91ad221b2017c01f0006238c217842b13ee121c05c4015805a001c021801f153e0fa41444007805a007c00380b511c62aac55786050006111c4fb824f025e1bf422180b8800f007c557801f000e110c223805d0171001e016801f000e2a2400a8cf51549005605880bf003e035c00a8aab11c6068c1e9837905660a5c03c870d0dfe079c54f4007805a02c405f8109003e000c06b8aab11c60d3c0d187eb0fd207f42a6821b006a2a941e9816d05660b5c0e7807b000e00ba01ac5a106fa309a016caa9003f013c02d88530006007c08d86a30d4e1d6c36d802d008a10e402388cf140e28243c889f913fe0fac0bc89fd02ae0c6401a803e808f10ec022c02d009e016c084805114061114027805b0212014400f809111de00b4501885302361a9c32286a30d22067455c834d008a01bc035804700fa2a2c04f806080fb013c02d810900a22ae4477801f10a6084c03e8ac0808f013c001825701450116027805b02120144477801f10a6084c560834d005a280c08d86a70c8a1a8c001809d11aa011c022807b00fa018422388fe80fb013c02d810900a2007c0488ab3005a280c429811b0d461d6c00181a9158e1e440514061809e016c08480510ff602443ad869110a6000c54584470a9a19f42308ad7087a2042016c04f00b6214c00f811b0d4e191432f810900a206740018255019e00b4477806115720d3403890a311a90186016804f00b604240288003019e0954429801f02361a9c32f842b188e2b32016c003009e016c429801f02361a9c32f8439005a23cc56e910104f22af42128ad0805b10e402d800304aa013c429801f02361a9c36d8645033a06cc03088f5100a2b2c55a8179158a0d1c3d88341063239e490d806900da00b2030c05b0006007c24587d90149016e03e8061012e016c21c81890006233c5048531011e00fc212828b1401016e03e8061087206240018097014e016c21c88f5003e181c112809504d9029e00f860700fa018421c81890006025c112826d0d421cfc24585310d8a029621b8423156d025e21c804f003e23cc5038add220210dc55e40418c0e456435287450d4e1b6c32281a1068e05543d883191cf20b6c0204061809e0184048cad501ae0302030c003009e007c1128061112e02b2030c00300fa08940c8801f11de1fec3fc8a03077e1a8439f80911572110c56b85310d8a0182048c3bf0d4e1914303834d012204b41df86a70c8a197c12a8607069a01c4078809080fb013c03e843b012e028e22380c115ad025e07181a70876013c2d68043228626540b3407d809e014421d896e80a302fc060404f80fa013c00f88e5012e27e487b80510a8617843ea8988812f013c03e844700ca26544b5801f11ca0d3c1ba800280fb01f40278ab280fb10dc03e804f156101f603e804f11c901f603e801f09b606841a6800304ae06d203ec04f00c610e4559405b886e2afa027c0b1009e016c04b80a315ae2afc21d818900f9028e051809700b6000c00f804f034202c412b90d10d4e1a8432f873f014e008421d807d014a00fc13c8ab6814f2ae425d8acc814710bc02780b1031201f404b805b08462ae204bc05b07f6000c00f804f034202c421b8ad704ae029c868406188562b3202dc01f009e0d3c3b5804f003e0d3c058806507f6000c111805b00c207cc4ba40618cf244942b3405b8006088c10b804f0162007c4b38a9102ba43dc4f9404f87f602c404b88ef034a23d400f804f00b60574002800322c2111435388e70e360cb202dc0b111ea025c47788cf04b2007c28980a311cd013e04b88ef034a02c447a801f0a5a0a24002800322c20184353871b065a239c027805a812f025c29683b8812f100437988df0006085c05888f5012e10ec4674097803e181c6d386a10e7e1b14476842502b6239a010c60d0041013e00f90f70d4e1a8432f869d0e7e013c04b40a78d421cfc353869d0cbe11142158a03159a013e62380c9009d01f600f81a1069a01f400f860722b20256353834d0f19023e00f834d034201f60698a08803f007c56d80b1003e2b6c03e8447140901f656c801f15b610e456988f1011e0cec1a5807d1575023e00f8adb08722b4c0018609044a369c353871b11e20684232401f803e281421d8ad3011e095c001408f8b5a019400f8a050282449402180a912e2023c546855f1306065c1fd83b5022e40bc070408f808615ac054897111e2068410e875d0d461a9c32a86910e36004c238872b206a023c56480a72231023e10e80ed07aa083443a9168803f02a44b888f102920254546821d011e2b4c00f876b01ba3442047c0a912e223c4001808f086e2aea04ac25911e202ac56981cd220a065c55d833b012902ae0558ad90abe051c0cb40ab815225c411488010ffe065c0f583f51592108c0838569079622ac56740a98b5a02a454680ab0182009456940ab815214e454640a9832e02ac0ae84070152281406a8abb06760d6c18d8ad281572b6410f85ad01822b4c21d8a0519d61a8439f80030a621b142118ace815323c438e815d01922814038819e80fb))) (q (q (ReplayFast.packedGroup 6 0x52c02a8035004d00260008003000e0014004886308760bac005400980c601640cb8e8900263e847a28f2b0012015425884d30362128c2b585311f2a02649148fa2801700040cb80630bf2001c001885b04ae0122004c0591d12004c7d08f2b00aa008c019818b1f2900160cb882506fe33d40588063024e17e400288bd134226dc12b822e800b0bac0cb84eb04460ba45c288491232211c01d8ba101fd00060028021000100160008009000a0fec16682c90b1631c446082ab0031001600083fb0002162c5a190650012000c29f8005184e09040a1855f1306236a002c58b0a7e02c40eb822d022e004c192804d03d200147b181af1eb9002600083fb0ea500160ef801b076500060068005088e002c003800112ee0bd400181fd09d640ac67a821100fe10ec175808311060d3c00b82fd08ce21c436f871309223b4c0e48009020a263c1cb8110800300140058007001a111c19d801f07a2000c4c6902b05ea0e5c03f84eb030e0844234830b02220bac4418781216a175400090810059007e19d80050016001c006844712ee0bd400181fd09d640ac0c3821119ea01fc167843b05d6020c441801705fa119c43883bb0dbe1c4c248808b1da60c8c0e48009007a15d4809401781060bac044837303c5002e00680050292000c005801707a20e5c0598395029607e41058028802f016402582cd0876007a005c003000a052400583d105820e5c0598395002e07e4014cf4b1d263f1c1788faa802f1f9c018400b800a111400b800506c6002c1d080470591002e0068003000a111c00e802f001600fc03a817503da07e4140805303260f6c16883a6802f10ec002400b888e00bc84e8281007d00160068003000a263481582f5030e0b3c0058077221e0f441fa8883058e0eec01b808a8017000c0068005131a061c16782f52056002c1e884691106024c1dd83570115002e19d8003001a00144c68187000e0bd481580171106024c1ab83090016022a00bc98d08720d640148211022217d408b8040800b000c0068059000a005c1e880b307ea0f94003814b03f209dc0ea829308860be4443809b0089005e00b82cc803f007c040401782960e8400e81f9073e082a002c003001a0cec00283d105820e5c059801705e60d6c01880390616061a01cc44302ca11cc419845d007100c67a28933009a3a243f881b10196015c13d401787a202cc0ea87e7072a07e47498fc706063eaa002c017030e0c2c00b818719ea012c003833b00b200340c2800506c627643c48089118213ac303807f075e13dc02a8136802f000c006803106ae0d6c02180e5002e04fa021c35b067600bc01f8443007100c6001800d000a0d8c018813f07420caa018c3630676007401781d5006200fc0f681f900a6030c16888c104dd00fe02c801301b60132018c0310073010c3b58de0806300fc7444005800e0cec001800d08720d64002802f01ca43a405b801708da04f2002c005007201fc744847305aa3782006c3fd0062441c43e81250cf2001c001805b001a0144838805d146a20243f0405d8006086c112880f0fc1014600188b104360592006c2ed121a000c166833b024a03240b0801100a210e43948605001a15ec02787e1019a0e92006ce9f1fa200347f74051802204940b082ed021201442fa84af0af6151474f8f4d1fa23fbc28687be80b7422405d90e080a3000c166833b121a0bb419f804f0fc2217442f8195002a2dec2d288070171013e10b80ae80630ff4018404d80b2004c7d087e71f2a24cc02f40318f1621f416682c9009a013c14b833b0cf2049402580030f16037c2c3836300a214b41c8805b20e2194c2068a3316ee017401888f707a6202202ec2550492234c1e38a2e80b7021412140518886075c3079125047e0ca42b380c6809f0b3433c84392126201c1ac81d701f216ac89d8244809b3a240098fa1001a3e52017c02f0039012648c884710922e141748364808f230419582ad00ce0382022c1851066221c4588045069e29cc0fb8ba2808b020c419817d110d010e4f4825b12b90106002896113d627bc4d7804113a500fe002807500e2255c882895c8073001403a807112ae257c109895a801f000c00790610dd900de0bf82e103b500d617981ab0067021c0cb402d82260542010c39704fd007e19d82cd059603141548180802b007c1298014803f0d3c302807f04ce1ed400a87950c361c4c097806d00d200e45cd401589d601fc2318795063a39f426980230e263b4c0e481c7006641ac658804c80170a5c11a4007803e001c0058968800f007c0108aad11c62aac00a80b9069a001c21c8237005a00d44fb8a9f07ea108c5538153154605e41ac8aa507ae407201ac43b000d008600f88e31556005405c8007087208dc55785f9006e00844b4819b000600fc01a86d5000e00dc00f801501722aac471836f08520d64553897d154500d675b8034807f108c4fb805d01a22a9a01bc01f153d00d600f80150172001c21c802d155e238c001803500e2096c0ac4035887627da017c04b022a0162016c00b003e001c21d81f4802b10dc003400b803e238c003845f021200dc5558439155e10dc00180b904b6002a003c02d000e16b40328043002a00bc01a803f02ee0eb201fc397009100d62d6801f0006238c555834f0bf627dc0fa8381017a02342158aa6805f) (ReplayFast.packedGroup 2 0x1c0cb84eb0322002c43b84091742061c2b387e505c60b7c29491050ec1002e0c88001032e04242b5853905de06dc0278b851092211c00a8a38801343840c3802b0f3100160038003000200140048439088e002c007920b088600741b3829510760be2005c0010006001c00280090b5a016474480131f42)) (q (ReplayFast.packedGroup 1 0x1e2c003803f10c61bb48388679072e41f2003c0050002002c00380b100121022005c00b004a1022005c4050141001e002878b0002000c431801100c6) (ReplayFast.packedGroup 0 0x400180050212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25141 : (runProg 6 (evenMask 217) (s25141,get4 s25141 0) p25141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h82 h84 h86 h88 h106 h110
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4359 u87 87) u120 120),Z7748,(R u1 Z3 1)⟩,⟨Z1349,(R Z5097 u87 87),Z1349,Z1349⟩,⟨Z2285,(R Z5829 u120 120),Z2285,Z2285⟩,⟨(R u63 Z3270 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4600,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5427 u87 87) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6063 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4820 u72 72) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1940,(R (R Z5534 u90 90) u96 96),Z1940,Z1940⟩,⟨Z2871,(R (R Z6288 u83 83) u118 118),Z2871,Z2871⟩,⟨Z3729,(R Z7118 u94 94),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z748 79),(R Z4971 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2135,(R (R Z5711 u36 36) u96 96),Z2135,Z2135⟩,⟨Z3094,(R Z6532 u94 94),Z3094,Z3094⟩,⟨(R Z3918 u90 90),Z7611,(R Z3918 u90 90),(R Z3918 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4407 u90 90),(R (R Z7830 u116 116) u118 118),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1404,(R Z5114 u90 90),Z1404,Z1404⟩,⟨Z2347,(R Z5869 u120 120),Z2347,Z2347⟩,⟨Z3326,(R (R (R Z6781 u68 68) u85 85) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z378 u24 24),Z4696,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1787 u36 36),(R (R Z5455 u87 87) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6098 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z613 u68 68),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z2002,(R Z5555 u90 90),Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3765,Z7166,Z3765,Z3765⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5002 u36 36) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5739 u96 96),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3154 127),(R Z6564 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4064 u87 87),(R (R (R Z7641 u92 92) u94 94) u118 118),(R Z4064 u87 87),(R Z4064 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4492,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5145 u96 96) u120 120),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u110 Z2390 110),(R (R Z5982 u68 68) u92 92),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3394,(R (R Z6829 u68 68) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z447 65),(R Z4743 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1855,(R Z5484 u87 87),Z1855,Z1855⟩,⟨(R u49 Z2706 49),Z6143,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R (R Z7014 u70 70) u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z647 79),(R Z4889 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2034,(R Z5583 u90 90),Z2034,Z2034⟩,⟨(R u106 Z2997 106),(R Z6456 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3826,(R Z7413 u85 85),Z3826,Z3826⟩⟩,⟨⟨(R Z1046 u22 22),Z5023,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,(R Z5764 u36 36),Z2229,Z2229⟩,⟨(R u110 Z3209 110),(R Z6620 u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩,⟨Z4119,(R (R Z7680 u92 92) u118 118),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4548 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5167,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u46 46),(R (R Z6023 u68 68) u118 118),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3458,(R Z6893 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4801 u72 72) u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1901,(R (R Z5510 u90 90) u96 96),Z1901,Z1901⟩,⟨(R Z2778 u22 22),(R Z6244 u83 83),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3691,Z7098,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z728 15),Z4919,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5623,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u127 Z3056 127),(R Z6491 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3864,(R Z7582 u94 94),Z3864,Z3864⟩⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z5049,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5792,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3251 127),Z6656,(R u127 Z3251 127),(R u127 Z3251 127)⟩,⟨Z4184,(R (R Z7710 u94 94) u118 118),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4376 u90 90),Z7753,(R u1 Z7 1)⟩,⟨Z1356,(R Z5101 u87 87),Z1356,Z1356⟩,⟨Z2293,Z5853,Z2293,Z2293⟩,⟨(R u63 Z3274 63),(R Z6708 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4616,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5432 u87 87) u96 96),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2534 113),(R Z6075 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,(R (R (R Z6971 u70 70) u92 92) u94 94),Z3543,Z3543⟩⟩,⟨⟨Z565,(R (R Z4824 u72 72) u90 90),Z565,Z565⟩,⟨Z1951,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1951,Z1951⟩,⟨(R Z2884 u24 24),(R (R Z6306 u85 85) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3737,(R Z7123 u94 94),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z752 79),(R Z4977 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z5715 u36 36) u96 96),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3120 u92 92),Z6540,(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨(R Z4000 u72 72),Z7617,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4415 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1413,(R Z5127 u96 96),Z1413,Z1413⟩,⟨(R u110 Z2378 110),(R Z5890 u83 83),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3341,(R Z6810 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z411 1),(R Z4712 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1796,(R (R Z5460 u87 87) u96 96),Z1796,Z1796⟩,⟨(R u49 Z2610 49),(R Z6108 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z6994 u70 70),Z3619,Z3619⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z4860 u36 36) u72 72),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z2009,(R Z5562 u90 90),Z2009,Z2009⟩,⟨(R u113 Z2956 113),Z6410,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,(R Z7322 u83 83),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z788 79),(R Z5007 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2189,(R Z5745 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6571,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4080 u96 96),(R (R Z7650 u92 92) u118 118),(R Z4080 u96 96),(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4515 u36 36) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1501,(R Z5152 u36 36),Z1501,Z1501⟩,⟨(R u110 Z2394 110),(R Z5991 u68 68),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3403,(R (R Z6833 u68 68) u94 94),Z3403,Z3403⟩⟩,⟨⟨Z459,(R (R Z4748 u72 72) u120 120),Z459,Z459⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5496 u87 87) u120 120),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2718 49),Z6150,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3665,(R (R Z7019 u70 70) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z671,(R Z4894 u72 72),Z671,Z671⟩,⟨Z2044,(R Z5587 u96 96),Z2044,Z2044⟩,⟨(R u63 Z3019 63),(R Z6466 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3831,(R (R Z7429 u85 85) u92 92),Z3831,Z3831⟩⟩,⟨⟨(R Z1154 u24 24),Z5027,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,(R Z5777 u36 36),Z2237,Z2237⟩,⟨(R u63 Z3234 63),Z6628,(R u63 Z3234 63),(R u63 Z3234 63)⟩,⟨(R Z4136 u90 90),(R Z7688 u94 94),(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨Z249,(R Z4565 u36 36),Z249,Z249⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5178,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u110 Z2491 110),(R Z6030 u70 70),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3465,(R Z6900 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4805 u72 72) u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1918,(R (R Z5518 u90 90) u120 120),Z1918,Z1918⟩,⟨(R u63 Z2814 63),(R (R Z6250 u83 83) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R Z7104 u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4955 u87 87) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6496 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3874,Z7592,Z3874,Z3874⟩⟩,⟨⟨Z1291,Z5053,Z1291,Z1291⟩,⟨(R u106 Z2272 106),Z5805,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3255 127),(R Z6668 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩,⟨(R (R Z4325 u87 87) u96 96),(R (R Z7720 u94 94) u116 116),(R (R Z4325 u87 87) u96 96),(R (R Z4325 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4384 u36 36) u90 90),(R Z7774 u118 118),(R u1 Z15 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5105 u36 36) u90 90),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2315,(R Z5857 u120 120),Z2315,Z2315⟩,⟨Z3317,(R (R (R Z6719 u68 68) u70 70) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4640 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1737 u42 42),(R Z5442 u87 87),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2542 49),(R Z6082 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3575,(R (R (R Z6980 u70 70) u92 92) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z576,(R (R Z4835 u72 72) u120 120),Z576,Z576⟩,⟨(R (R Z1973 u70 70) u118 118),(R (R Z5545 u36 36) u90 90),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6312 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,Z7129,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z757 79),Z4982,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2172 106),(R Z5720 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3124,Z6547,Z3124,Z3124⟩,⟨(R Z4020 u72 72),(R Z7624 u116 116),(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4428 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1455,Z5134,Z1455,Z1455⟩,⟨(R u110 Z2382 110),Z5950,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3357,(R (R Z6815 u68 68) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z424 1),Z4732,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1809,(R (R Z5464 u36 36) u87 87),Z1809,Z1809⟩,⟨Z2658,(R Z6128 u94 94),Z2658,Z2658⟩,⟨Z3635,(R (R Z6999 u70 70) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4867 u36 36) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2024,(R (R Z5574 u90 90) u120 120),Z2024,Z2024⟩,⟨Z2978,(R Z6440 u116 116),Z2978,Z2978⟩,⟨Z3797,(R (R Z7337 u83 83) u92 92),Z3797,Z3797⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5011 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2199,(R Z5752 u96 96),Z2199,Z2199⟩,⟨Z3188,(R Z6592 u116 116),Z3188,Z3188⟩,⟨Z4088,(R Z7662 u92 92),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4520 u96 96),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1507,Z5157,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6007 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R (R Z6838 u68 68) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z476,(R (R Z4754 u72 72) u90 90),Z476,Z476⟩,⟨Z1873,(R Z5501 u87 87),Z1873,Z1873⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6160 u116 116),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3672,(R (R Z7029 u70 70) u118 118),Z3672,Z3672⟩⟩,⟨⟨Z692,(R Z4906 u87 87),Z692,Z692⟩,⟨(R Z2051 u36 36),(R Z5604 u96 96),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3031 63),(R Z6474 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3847,(R Z7446 u85 85),Z3847,Z3847⟩⟩,⟨⟨Z1242,(R Z5033 u120 120),Z1242,Z1242⟩,⟨Z2242,(R Z5782 u36 36),Z2242,Z2242⟩,⟨(R u63 Z3239 63),(R Z6642 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,⟨Z4153,(R Z7692 u94 94),Z4153,Z4153⟩⟩⟩,⟨⟨⟨Z262,(R Z4576 u36 36),Z262,Z262⟩,⟨(R Z1630 u24 24),Z5189,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),(R (R Z6040 u70 70) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3501,(R (R Z6922 u70 70) u83 83),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1923,(R (R Z5522 u36 36) u90 90),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z6256 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,(R Z7109 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4963 u87 87) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2102,(R Z5659 u96 96),Z2102,Z2102⟩,⟨Z3082,(R Z6514 u94 94),Z3082,Z3082⟩,⟨Z3878,Z7599,Z3878,Z3878⟩⟩,⟨⟨Z1298,(R (R Z5088 u87 87) u90 90),Z1298,Z1298⟩,⟨Z2277,(R Z5811 u120 120),Z2277,Z2277⟩,⟨(R u127 Z3259 127),(R Z6681 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩,⟨(R Z4336 u87 87),(R Z7726 u94 94),(R Z4336 u87 87),(R Z4336 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4392 u90 90),(R Z7821 u118 118),(R u65 Z27 65)⟩,⟨Z1397,(R Z5110 u90 90),Z1397,Z1397⟩,⟨(R u110 Z2326 110),Z5862,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3321,(R (R Z6737 u68 68) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z364,Z4680,Z364,Z364⟩,⟨Z1782,(R (R Z5451 u87 87) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2547 49),(R (R Z6092 u70 70) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3596,(R (R Z6984 u70 70) u94 94),Z3596,Z3596⟩⟩,⟨⟨Z585,(R (R (R Z4849 u36 36) u72 72) u96 96),Z585,Z585⟩,⟨Z1989,(R (R Z5550 u36 36) u90 90),Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R Z6332 u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3761,Z7144,Z3761,Z3761⟩⟩,⟨⟨(R u15 Z762 15),Z4989,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2176 106),(R Z5724 u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3128 63),Z6552,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R (R Z4040 u72 72) u120 120),(R (R Z7636 u92 92) u94 94),(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4460 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1467,(R (R Z5138 u36 36) u96 96),Z1467,Z1467⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z5966 u68 68) u83 83),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3378,(R (R Z6823 u68 68) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z437 65),(R Z4738 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1817,(R Z5477 u87 87),Z1817,Z1817⟩,⟨(R (R Z2672 u20 20) u36 36),Z6135,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3642,(R (R Z7007 u70 70) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z634 15),(R Z4877 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2029,(R Z5579 u90 90),Z2029,Z2029⟩,⟨(R Z2989 u42 42),(R (R Z6450 u92 92) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3811,(R (R Z7348 u83 83) u94 94),Z3811,Z3811⟩⟩,⟨⟨Z936,(R (R Z5018 u36 36) u120 120),Z936,Z936⟩,⟨Z2211,(R Z5759 u36 36),Z2211,Z2211⟩,⟨Z3199,Z6608,Z3199,Z3199⟩,⟨Z4108,(R Z7672 u92 92),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4540 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1516,(R Z5162 u120 120),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6018 u68 68) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3445,(R (R Z6889 u70 70) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R Z483 u42 42),(R Z4764 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1894,(R (R Z5506 u87 87) u120 120),Z1894,Z1894⟩,⟨Z2765,Z6168,Z2765,Z2765⟩,⟨Z3684,(R (R Z7057 u83 83) u94 94),Z3684,Z3684⟩⟩,⟨⟨(R Z696 u46 46),Z4912,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z2061,(R Z5613 u36 36),Z2061,Z2061⟩,⟨(R u127 Z3045 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3859,(R Z7571 u92 92),Z3859,Z3859⟩⟩,⟨⟨Z1273,(R Z5044 u120 120),Z1273,Z1273⟩,⟨Z2261,(R (R Z5787 u36 36) u120 120),Z2261,Z2261⟩,⟨(R u63 Z3247 63),(R Z6648 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨Z4168,(R Z7697 u94 94),Z4168,Z4168⟩⟩⟩,⟨⟨⟨Z300,(R Z4585 u36 36),Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5419 u87 87) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6054 u70 70) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3521,(R (R Z6931 u70 70) u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1931,(R Z5530 u90 90),Z1931,Z1931⟩,⟨Z2860,(R Z6272 u83 83),Z2860,Z2860⟩,⟨Z3722,(R Z7113 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z744 79),(R Z4967 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2108 u42 42),(R Z5671 u36 36),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3088,(R (R Z6524 u94 94) u116 116),Z3088,Z3088⟩,⟨Z3883,Z7605,Z3883,Z3883⟩⟩,⟨⟨Z1307,(R (R Z5092 u36 36) u87 87),Z1307,Z1307⟩,⟨(R u106 Z2281 106),Z5824,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u63 Z3266 63),Z6686,(R u63 Z3266 63),(R u63 Z3266 63)⟩,⟨(R Z4353 u87 87),Z7733,(R Z4353 u87 87),(R Z4353 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4364 u87 87),Z7749,(R u1 Z4 1)⟩,⟨Z1350,(R Z5098 u87 87),Z1350,Z1350⟩,⟨Z2286,Z5830,Z2286,Z2286⟩,⟨(R u63 Z3271 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4604,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6064 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3539,(R (R Z6945 u70 70) u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4821 u72 72) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1943,(R (R Z5536 u90 90) u96 96),Z1943,Z1943⟩,⟨(R Z2881 u24 24),(R Z6290 u83 83),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3732,(R Z7119 u94 94),Z3732,Z3732⟩⟩,⟨⟨(R u79 Z749 79),(R Z4973 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z5712 u36 36) u96 96),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3096,Z6535,Z3096,Z3096⟩,⟨Z3966,Z7612,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4408 u90 90),(R Z7831 u116 116),(R u1 Z36 1)⟩,⟨Z1406,(R Z5116 u96 96),Z1406,Z1406⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5871,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3327,(R (R (R Z6782 u68 68) u85 85) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z379 u24 24),(R Z4700 u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1788 u36 36),(R (R Z5456 u87 87) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6099 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4857 u72 72) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z2004,(R (R Z5556 u90 90) u120 120),Z2004,Z2004⟩,⟨(R u113 Z2952 113),(R Z6347 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3767,(R Z7171 u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u15 Z767 15),(R Z5003 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z5740 u96 96) u120 120),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3162 127),Z6566,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4068 u90 90),(R (R Z7642 u92 92) u94 94),(R Z4068 u90 90),(R Z4068 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4500,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1496 u94 94),(R Z5146 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z5984 u68 68) u92 92),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3395,(R (R Z6830 u68 68) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z449 65),(R Z4745 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1865 u116 116),(R (R Z5485 u87 87) u120 120),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u49 Z2707 49),Z6144,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z7015 u70 70),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z656 79),(R Z4890 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2038,(R (R Z5584 u90 90) u120 120),Z2038,Z2038⟩,⟨(R u106 Z3003 106),(R Z6458 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3828,(R Z7418 u85 85),Z3828,Z3828⟩⟩,⟨⟨(R Z1048 u22 22),Z5024,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2231,(R (R Z5765 u36 36) u120 120),Z2231,Z2231⟩,⟨(R u110 Z3215 110),(R Z6623 u118 118),(R u110 Z3215 110),(R u110 Z3215 110)⟩,⟨Z4120,(R Z7681 u92 92),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4552 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2477 u46 46),(R (R Z6024 u68 68) u118 118),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3460,(R Z6894 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u106 Z498 106),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1905,(R (R Z5511 u36 36) u90 90),Z1905,Z1905⟩,⟨Z2806,(R (R Z6246 u83 83) u92 92),Z2806,Z2806⟩,⟨Z3694,Z7100,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z729 15),Z4920,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5643,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3057 127),(R Z6492 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3866,(R Z7583 u94 94),Z3866,Z3866⟩⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z5050,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u106 Z2269 106),(R Z5793 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3252 127),(R Z6663 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,⟨Z4188,(R (R Z7715 u94 94) u116 116),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4377 u90 90) u96 96),(R Z7757 u118 118),(R u1 Z8 1)⟩,⟨Z1364,(R Z5102 u90 90),Z1364,Z1364⟩,⟨Z2295,(R Z5854 u120 120),Z2295,Z2295⟩,⟨(R u127 Z3291 127),(R Z6710 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4620,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5439 u87 87),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2535 113),(R Z6079 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R (R Z6972 u70 70) u92 92),Z3553,Z3553⟩⟩,⟨⟨Z567,(R (R Z4825 u72 72) u90 90),Z567,Z567⟩,⟨(R u110 Z1952 110),(R (R Z5540 u90 90) u96 96),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2885 u24 24),(R (R Z6308 u85 85) u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3738,(R (R Z7125 u94 94) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z753 79),(R Z4978 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z5716 u36 36) u96 96),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6543,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,⟨(R (R Z4008 u72 72) u96 96),Z7618,(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4417 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1418 u20 20),(R Z5128 u36 36),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5906 u92 92),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3351,(R Z6811 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z414 1),Z4716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1797,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1797,Z1797⟩,⟨(R u113 Z2632 113),(R Z6112 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z6995 u70 70),Z3620,Z3620⟩⟩,⟨⟨Z618,(R (R Z4863 u36 36) u72 72),Z618,Z618⟩,⟨Z2010,(R (R Z5563 u90 90) u120 120),Z2010,Z2010⟩,⟨(R u113 Z2958 113),Z6411,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3793,(R (R (R Z7332 u83 83) u92 92) u94 94),Z3793,Z3793⟩⟩,⟨⟨(R u79 Z791 79),(R Z5008 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2191,(R Z5748 u96 96),Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6579,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4084 u36 36),(R Z7651 u92 92),(R Z4084 u36 36),(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4516 u36 36) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1503,(R Z5153 u36 36),Z1503,Z1503⟩,⟨(R u110 Z2398 110),(R Z5992 u68 68),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3412,(R (R Z6834 u68 68) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z462,(R Z4749 u72 72),Z462,Z462⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z5498 u87 87),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u49 Z2719 49),Z6151,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,(R (R Z7020 u70 70) u118 118),Z3666,Z3666⟩⟩,⟨⟨Z676,(R (R Z4895 u72 72) u120 120),Z676,Z676⟩,⟨Z2045,(R (R Z5598 u36 36) u96 96),Z2045,Z2045⟩,⟨(R u63 Z3024 63),(R Z6467 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3832,(R (R Z7433 u85 85) u92 92),Z3832,Z3832⟩⟩,⟨⟨Z1235,Z5028,Z1235,Z1235⟩,⟨Z2238,(R Z5778 u36 36),Z2238,Z2238⟩,⟨(R u63 Z3235 63),Z6631,(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨Z4140,(R Z7689 u94 94),Z4140,Z4140⟩⟩⟩,⟨⟨⟨Z251,(R Z4568 u36 36),Z251,Z251⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5179,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u110 Z2494 110),(R Z6031 u70 70),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3467,(R (R (R Z6917 u70 70) u83 83) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4807 u72 72) u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1919,(R Z5519 u90 90),Z1919,Z1919⟩,⟨(R u63 Z2815 63),(R (R Z6252 u83 83) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7106,Z3701,Z3701⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4956 u36 36) u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2095,(R (R Z5653 u36 36) u96 96),Z2095,Z2095⟩,⟨Z3071,(R Z6497 u94 94),Z3071,Z3071⟩,⟨Z3875,(R Z7594 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z1292,(R Z5054 u120 120),Z1292,Z1292⟩,⟨Z2273,Z5807,Z2273,Z2273⟩,⟨(R u127 Z3256 127),Z6671,(R u127 Z3256 127),(R u127 Z3256 127)⟩,⟨(R (R Z4327 u87 87) u96 96),(R (R Z7721 u94 94) u118 118),(R (R Z4327 u87 87) u96 96),(R (R Z4327 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4385 u90 90),Z7790,(R u1 Z18 1)⟩,⟨(R Z1390 u92 92),(R Z5106 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2316 u46 46),Z5858,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3318,(R (R (R Z6720 u68 68) u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z354,Z4644,Z354,Z354⟩,⟨(R u106 Z1749 106),(R (R Z5443 u87 87) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2543 49),(R Z6083 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3578,(R (R Z6981 u70 70) u92 92),Z3578,Z3578⟩⟩,⟨⟨Z579,(R Z4836 u72 72),Z579,Z579⟩,⟨Z1977,(R (R Z5547 u36 36) u90 90),Z1977,Z1977⟩,⟨(R u49 Z2926 49),(R Z6326 u85 85),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3758,Z7130,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z759 15),Z4986,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5721 u96 96),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u63 Z3125 63),Z6548,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R Z4028 u72 72),Z7626,(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4432 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1456,(R Z5135 u120 120),Z1456,Z1456⟩,⟨(R u110 Z2383 110),(R (R Z5954 u68 68) u70 70),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3359,(R Z6817 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z426 1),(R Z4733 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1812,(R (R Z5469 u36 36) u87 87),Z1812,Z1812⟩,⟨(R Z2668 u36 36),Z6130,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3637,(R Z7000 u70 70),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z630 15),(R Z4868 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2025,(R Z5576 u90 90),Z2025,Z2025⟩,⟨(R Z2986 u42 42),(R Z6442 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3799,(R (R Z7338 u83 83) u92 92),Z3799,Z3799⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5012 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2203,(R Z5756 u36 36),Z2203,Z2203⟩,⟨Z3192,(R Z6595 u118 118),Z3192,Z3192⟩,⟨Z4092,(R Z7668 u92 92),Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z194,(R Z4524 u96 96),Z194,Z194⟩,⟨Z1510,Z5159,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z6841 u68 68),Z3420,Z3420⟩⟩,⟨⟨Z480,(R Z4756 u72 72),Z480,Z480⟩,⟨Z1885,(R (R Z5503 u87 87) u120 120),Z1885,Z1885⟩,⟨Z2755,(R Z6163 u118 118),Z2755,Z2755⟩,⟨Z3680,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R Z693 u46 46),(R Z4907 u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z2052 u36 36),(R (R Z5605 u96 96) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3035 63),(R Z6475 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3848,(R (R Z7567 u92 92) u94 94),Z3848,Z3848⟩⟩,⟨⟨Z1254,Z5034,Z1254,Z1254⟩,⟨Z2248,(R (R Z5783 u36 36) u120 120),Z2248,Z2248⟩,⟨(R u63 Z3241 63),(R Z6644 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨Z4155,(R (R Z7694 u94 94) u116 116),Z4155,Z4155⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4580 u36 36) u120 120),Z269,Z269⟩,⟨(R Z1631 u24 24),(R Z5191 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z6042 u70 70) u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3505,(R (R Z6925 u70 70) u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4811 u72 72) u87 87),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1924,(R Z5523 u90 90),Z1924,Z1924⟩,⟨(R u127 Z2846 127),(R Z6260 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,(R Z7110 u92 92),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z741 15),(R Z4964 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2104 u42 42),(R (R Z5660 u96 96) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R Z6515 u94 94),Z3085,Z3085⟩,⟨Z3879,Z7600,Z3879,Z3879⟩⟩,⟨⟨Z1300,(R Z5089 u87 87),Z1300,Z1300⟩,⟨Z2278,Z5812,Z2278,Z2278⟩,⟨(R u127 Z3261 127),(R Z6682 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,⟨(R Z4340 u87 87),(R (R (R Z7730 u94 94) u116 116) u118 118),(R Z4340 u87 87),(R Z4340 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4400 u90 90),(R Z7824 u116 116),(R u65 Z28 65)⟩,⟨Z1398,(R Z5111 u90 90),Z1398,Z1398⟩,⟨(R u110 Z2329 110),(R Z5863 u120 120),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3322,(R Z6747 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z366,(R Z4684 u120 120),Z366,Z366⟩,⟨Z1783,(R Z5452 u87 87),Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3602,(R (R Z6985 u70 70) u94 94),Z3602,Z3602⟩⟩,⟨⟨Z588,(R (R Z4850 u72 72) u96 96),Z588,Z588⟩,⟨Z1990,(R Z5551 u90 90),Z1990,Z1990⟩,⟨(R u113 Z2940 113),(R (R Z6338 u85 85) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3762,(R Z7150 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z763 15),(R Z4991 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2177 106),(R Z5727 u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3136 63),(R Z6559 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨(R Z4044 u72 72),(R (R Z7637 u92 92) u94 94),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4464,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1470,(R Z5139 u96 96),Z1470,Z1470⟩,⟨(R u110 (R u106 Z2387 106) 110),(R (R Z5968 u68 68) u83 83),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3380,(R (R Z6824 u68 68) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4740 u72 72) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1845,(R (R Z5478 u87 87) u120 120),Z1845,Z1845⟩,⟨(R (R Z2673 u20 20) u36 36),Z6136,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3644,(R Z7008 u70 70),Z3644,Z3644⟩⟩,⟨⟨Z643,(R Z4878 u72 72),Z643,Z643⟩,⟨Z2030,(R Z5580 u90 90),Z2030,Z2030⟩,⟨(R Z2990 u42 42),(R (R Z6452 u92 92) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3813,(R (R (R Z7350 u83 83) u94 94) u116 116),Z3813,Z3813⟩⟩,⟨⟨(R Z939 u20 20),(R Z5019 u36 36),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2212,(R Z5760 u36 36),Z2212,Z2212⟩,⟨(R Z3200 u46 46),Z6611,(R Z3200 u46 46),(R Z3200 u46 46)⟩,⟨(R Z4112 u120 120),(R Z7673 u92 92),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4544 u96 96) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6019 u68 68) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R (R Z6890 u70 70) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R Z484 u42 42),(R Z4767 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1896,(R (R Z5507 u87 87) u120 120),Z1896,Z1896⟩,⟨Z2767,(R (R Z6234 u83 83) u85 85),Z2767,Z2767⟩,⟨Z3686,(R (R Z7070 u85 85) u92 92),Z3686,Z3686⟩⟩,⟨⟨(R Z697 u46 46),Z4913,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z2067,(R Z5615 u36 36),Z2067,Z2067⟩,⟨(R u127 Z3049 127),(R (R Z6486 u92 92) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3860,(R (R Z7576 u92 92) u118 118),Z3860,Z3860⟩⟩,⟨⟨Z1277,Z5045,Z1277,Z1277⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5788 u36 36),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3248 127),Z6651,(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨Z4172,(R (R Z7702 u94 94) u116 116),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4587 u36 36),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z6056 u70 70) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3522,(R (R Z6936 u70 70) u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4816 u36 36) u72 72) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1934,(R Z5531 u90 90),Z1934,Z1934⟩,⟨Z2862,(R Z6276 u83 83),Z2862,Z2862⟩,⟨Z3724,(R (R Z7115 u92 92) u116 116),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4968 u90 90) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z2110 106),Z5700,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,(R (R Z6526 u94 94) u118 118),Z3091,Z3091⟩,⟨Z3884,Z7606,Z3884,Z3884⟩⟩,⟨⟨(R Z1314 u18 18),(R Z5093 u87 87),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2282 106),(R Z5825 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u63 Z3267 63),Z6687,(R u63 Z3267 63),(R u63 Z3267 63)⟩,⟨(R Z4355 u87 87),(R Z7739 u118 118),(R Z4355 u87 87),(R Z4355 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4365 u87 87),(R Z7751 u116 116),(R u1 Z5 1)⟩,⟨Z1351,(R (R Z5099 u87 87) u120 120),Z1351,Z1351⟩,⟨Z2287,Z5831,Z2287,Z2287⟩,⟨(R u63 Z3272 63),(R Z6706 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4608,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5429 u87 87) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6071 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3540,(R (R Z6959 u70 70) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4822 u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1948 u46 46),(R (R Z5537 u90 90) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2882 u24 24),(R Z6292 u83 83),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3733,(R Z7121 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z750 79),(R Z4975 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2164 106),(R (R Z5713 u36 36) u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3118 u116 116),Z6536,(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨(R Z3976 u72 72),Z7613,(R Z3976 u72 72),(R Z3976 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4412 u90 90) u120 120),(R Z7832 u118 118),(R u1 Z37 1)⟩,⟨Z1407,Z5118,Z1407,Z1407⟩,⟨(R u110 Z2376 110),(R Z5872 u120 120),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3328,(R Z6808 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z406,Z4704,Z406,Z406⟩,⟨(R Z1789 u36 36),(R (R Z5458 u87 87) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2607 49),(R Z6100 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3617,(R (R Z6991 u70 70) u94 94),Z3617,Z3617⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z4858 u72 72) u96 96),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z2006,(R Z5557 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2953 113),(R Z6348 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3769,(R Z7172 u118 118),Z3769,Z3769⟩⟩,⟨⟨(R u15 Z768 15),(R Z5004 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2182 106),(R Z5741 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3163 127),Z6567,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4072,(R Z7645 u92 92),Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z146,Z4508,Z146,Z146⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5147 u96 96),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z5986 u68 68) u94 94),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3397,(R (R Z6831 u68 68) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z450 65),(R Z4746 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1866 u68 68),(R Z5487 u87 87),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2712 49),Z6147,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3661,(R Z7016 u70 70),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4891 u72 72) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2039,(R (R Z5585 u90 90) u120 120),Z2039,Z2039⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6460 u92 92),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,⟨Z3829,(R (R (R Z7423 u85 85) u92 92) u94 94),Z3829,Z3829⟩⟩,⟨⟨(R Z1151 u24 24),Z5025,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2235,(R Z5774 u36 36),Z2235,Z2235⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6624 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,⟨(R Z4133 u90 90),(R (R Z7686 u92 92) u116 116),(R Z4133 u90 90),(R Z4133 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4556 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5169 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u46 46),(R Z6026 u68 68),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3462,(R (R Z6898 u70 70) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),(R (R (R Z4803 u36 36) u72 72) u87 87),(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨Z1911,(R Z5512 u90 90),Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R (R Z6248 u83 83) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3696,Z7101,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4952 u87 87) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5648,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3061 127),(R Z6494 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3868,Z7590,Z3868,Z3868⟩⟩,⟨⟨(R Z1287 u81 81),(R Z5051 u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2270 106),Z5802,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u127 Z3253 127),(R Z6664 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,⟨(R (R Z4316 u87 87) u90 90),(R (R Z7716 u94 94) u118 118),(R (R Z4316 u87 87) u90 90),(R (R Z4316 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4379 u90 90) u96 96),(R Z7761 u118 118),(R u1 Z9 1)⟩,⟨Z1366,(R Z5103 u90 90),Z1366,Z1366⟩,⟨Z2313,Z5855,Z2313,Z2313⟩,⟨(R u127 Z3296 127),(R Z6711 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4628,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1735 u36 36),(R (R Z5440 u87 87) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2537 113),(R Z6080 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,(R (R Z6975 u70 70) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z573,(R (R Z4827 u72 72) u96 96),Z573,Z573⟩,⟨(R u110 Z1955 110),(R (R Z5541 u90 90) u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2912,(R Z6310 u85 85),Z2912,Z2912⟩,⟨Z3739,(R (R Z7126 u94 94) u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z754 79),(R Z4980 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5717 u96 96),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6544,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,⟨(R (R Z4012 u36 36) u72 72),(R Z7620 u116 116),(R (R Z4012 u36 36) u72 72),(R (R Z4012 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4419 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1447,Z5129,Z1447,Z1447⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5935,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3352,(R Z6812 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z415 1),Z4720,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1798,(R (R Z5462 u87 87) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,(R Z6996 u70 70),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4864 u36 36) u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2015,(R Z5565 u90 90),Z2015,Z2015⟩,⟨Z2965,Z6430,Z2965,Z2965⟩,⟨Z3794,(R (R Z7335 u83 83) u92 92),Z3794,Z3794⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5009 u96 96) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2192,(R Z5749 u96 96),Z2192,Z2192⟩,⟨Z3177,Z6583,Z3177,Z3177⟩,⟨Z4085,(R Z7655 u92 92),Z4085,Z4085⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4517 u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1504,(R (R Z5154 u36 36) u120 120),Z1504,Z1504⟩,⟨Z2401,(R Z6002 u68 68),Z2401,Z2401⟩,⟨Z3413,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z465,(R Z4750 u72 72),Z465,Z465⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z5499 u87 87),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u113 Z2738 113),Z6152,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7021 u70 70),Z3668,Z3668⟩⟩,⟨⟨Z682,(R (R Z4898 u72 72) u120 120),Z682,Z682⟩,⟨Z2046,(R Z5599 u96 96),Z2046,Z2046⟩,⟨(R u63 Z3025 63),(R Z6472 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3842,(R (R Z7439 u85 85) u94 94),Z3842,Z3842⟩⟩,⟨⟨Z1236,Z5031,Z1236,Z1236⟩,⟨Z2240,(R Z5779 u36 36),Z2240,Z2240⟩,⟨(R u63 Z3237 63),Z6632,(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨(R Z4148 u96 96),(R Z7690 u94 94),(R Z4148 u96 96),(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨Z258,(R Z4572 u36 36),Z258,Z258⟩,⟨(R Z1628 u24 24),Z5183,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u110 Z2495 110),(R Z6032 u70 70),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3498,(R (R (R Z6920 u70 70) u83 83) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4808 u72 72) u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1920,(R Z5520 u90 90),Z1920,Z1920⟩,⟨(R u63 Z2820 63),(R Z6254 u83 83),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3703,(R (R Z7107 u92 92) u94 94),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z735 15),(R Z4957 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2096,(R Z5654 u96 96),Z2096,Z2096⟩,⟨Z3073,(R Z6503 u94 94),Z3073,Z3073⟩,⟨Z3876,Z7596,Z3876,Z3876⟩⟩,⟨⟨Z1294,(R Z5055 u120 120),Z1294,Z1294⟩,⟨Z2275,(R Z5808 u120 120),Z2275,Z2275⟩,⟨(R u127 Z3257 127),(R Z6679 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨(R (R Z4328 u87 87) u96 96),(R (R Z7724 u94 94) u116 116),(R (R Z4328 u87 87) u96 96),(R (R Z4328 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4387 u90 90),(R Z7806 u118 118),(R u65 Z24 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5107 u90 90),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R Z2318 u46 46),Z5859,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3319,(R (R Z6724 u68 68) u70 70),Z3319,Z3319⟩⟩,⟨⟨Z357,Z4648,Z357,Z357⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5445 u87 87),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u49 Z2544 49),(R (R Z6090 u70 70) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3581,(R (R Z6982 u70 70) u94 94),Z3581,Z3581⟩⟩,⟨⟨Z580,(R (R Z4838 u72 72) u96 96),Z580,Z580⟩,⟨Z1978,(R (R (R Z5548 u36 36) u90 90) u120 120),Z1978,Z1978⟩,⟨(R u49 Z2929 49),(R Z6328 u85 85),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3759,(R Z7135 u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z760 15),Z4987,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R (R Z5722 u96 96) u120 120),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u63 Z3126 63),Z6549,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4032 u72 72),(R (R Z7633 u92 92) u94 94),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4436,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨(R u110 Z2384 110),(R (R Z5955 u68 68) u70 70),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3372,(R (R (R Z6818 u68 68) u92 92) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z429,(R (R Z4736 u72 72) u87 87),Z429,Z429⟩,⟨Z1813,(R (R Z5472 u36 36) u87 87),Z1813,Z1813⟩,⟨(R (R Z2670 u20 20) u36 36),Z6131,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3639,(R Z7001 u70 70),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z631 15),(R Z4872 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2027,(R Z5577 u90 90),Z2027,Z2027⟩,⟨Z2987,(R Z6444 u118 118),Z2987,Z2987⟩,⟨Z3800,(R (R Z7342 u83 83) u92 92),Z3800,Z3800⟩⟩,⟨⟨Z934,(R Z5015 u36 36),Z934,Z934⟩,⟨Z2204,(R Z5757 u36 36),Z2204,Z2204⟩,⟨Z3195,Z6599,Z3195,Z3195⟩,⟨Z4100,(R (R Z7670 u92 92) u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4532 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1512,Z5160,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6011 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R (R Z6867 u68 68) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4757 u72 72) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1892,(R Z5504 u87 87),Z1892,Z1892⟩,⟨Z2756,(R Z6164 u118 118),Z2756,Z2756⟩,⟨Z3682,(R (R Z7036 u70 70) u118 118),Z3682,Z3682⟩⟩,⟨⟨(R Z694 u46 46),Z4908,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z2056 u36 36),(R Z5606 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 Z3036 63),(R Z6476 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3854,(R Z7568 u92 92),Z3854,Z3854⟩⟩,⟨⟨Z1259,Z5035,Z1259,Z1259⟩,⟨Z2249,(R Z5784 u36 36),Z2249,Z2249⟩,⟨(R u63 Z3242 63),(R Z6646 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩,⟨Z4156,(R (R Z7695 u94 94) u118 118),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4581 u36 36),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨(R u49 Z2511 49),(R (R Z6044 u70 70) u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,(R (R (R Z6929 u70 70) u83 83) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4812 u72 72) u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1927,(R Z5528 u90 90),Z1927,Z1927⟩,⟨(R u127 Z2849 127),(R Z6264 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7111 u92 92),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z742 79),(R Z4965 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2105 u42 42),(R Z5661 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R (R Z6521 u94 94) u116 116),Z3086,Z3086⟩,⟨Z3880,(R Z7602 u116 116),Z3880,Z3880⟩⟩,⟨⟨Z1301,(R Z5090 u87 87),Z1301,Z1301⟩,⟨(R u106 Z2279 106),(R Z5815 u120 120),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u127 Z3263 127),(R Z6683 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩,⟨(R Z4348 u87 87),(R (R Z7731 u94 94) u116 116),(R Z4348 u87 87),(R Z4348 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4404 u90 90),(R Z7825 u118 118),(R u65 Z30 65)⟩,⟨Z1400,(R (R Z5112 u90 90) u120 120),Z1400,Z1400⟩,⟨(R u110 Z2330 110),Z5864,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3324,(R (R (R Z6768 u68 68) u83 83) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z376 u24 24),Z4688,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1785,(R Z5453 u87 87),Z1785,Z1785⟩,⟨Z2594,(R (R Z6095 u70 70) u118 118),Z2594,Z2594⟩,⟨Z3613,(R (R Z6986 u70 70) u94 94),Z3613,Z3613⟩⟩,⟨⟨Z590,(R (R Z4851 u72 72) u96 96),Z590,Z590⟩,⟨Z1993,(R Z5553 u90 90),Z1993,Z1993⟩,⟨(R u113 Z2943 113),(R (R Z6340 u85 85) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3763,(R Z7156 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z764 15),Z4993,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2178 106),(R Z5730 u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3137 63),(R Z6560 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨(R Z4048 u72 72),(R (R Z7638 u92 92) u94 94),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4468,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1471,(R Z5142 u96 96),Z1471,Z1471⟩,⟨(R u110 Z2388 110),(R (R Z5970 u68 68) u85 85),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3392,(R (R (R Z6827 u68 68) u92 92) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4741 u36 36) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1846,(R Z5479 u87 87),Z1846,Z1846⟩,⟨Z2700,Z6139,Z2700,Z2700⟩,⟨Z3645,(R Z7010 u70 70),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z645 79),(R Z4879 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2032,(R (R Z5581 u90 90) u120 120),Z2032,Z2032⟩,⟨(R Z2991 u42 42),(R Z6454 u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3817,(R (R Z7352 u83 83) u94 94),Z3817,Z3817⟩⟩,⟨⟨(R Z940 u20 20),(R Z5020 u36 36),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2214,(R Z5762 u36 36),Z2214,Z2214⟩,⟨(R Z3201 u46 46),Z6612,(R Z3201 u46 46),(R Z3201 u46 46)⟩,⟨Z4116,(R Z7677 u92 92),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4545 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1525 u22 22),Z5164,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6020 u68 68) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z6891 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1897,(R Z5508 u87 87),Z1897,Z1897⟩,⟨(R Z2775 u22 22),(R (R Z6236 u83 83) u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3688,(R Z7081 u85 85),Z3688,Z3688⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4917,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z2077 u120 120),(R Z5616 u36 36),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 Z3050 127),(R (R Z6488 u92 92) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3861,(R Z7578 u94 94),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z5046,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5790,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3249 127),Z6654,(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨Z4176,(R Z7704 u94 94),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4588 u36 36),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5421 u36 36) u87 87) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2519 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3524,(R (R Z6941 u70 70) u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4817 u72 72) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1936,(R (R (R Z5532 u36 36) u90 90) u96 96),Z1936,Z1936⟩,⟨Z2865,(R (R Z6284 u83 83) u116 116),Z2865,Z2865⟩,⟨Z3725,(R (R Z7116 u92 92) u118 118),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4969 u36 36) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z2112 106),Z5704,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3092,(R (R Z6528 u94 94) u118 118),Z3092,Z3092⟩,⟨Z3885,Z7607,Z3885,Z3885⟩⟩,⟨⟨Z1341,(R Z5094 u87 87),Z1341,Z1341⟩,⟨(R u106 Z2283 106),Z5826,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u63 Z3268 63),Z6688,(R u63 Z3268 63),(R u63 Z3268 63)⟩,⟨(R Z4356 u87 87),Z7742,(R Z4356 u87 87),(R Z4356 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4372 u90 90),(R Z7752 u118 118),(R u1 Z6 1)⟩,⟨Z1355,(R Z5100 u87 87),Z1355,Z1355⟩,⟨Z2288,(R Z5832 u120 120),Z2288,Z2288⟩,⟨(R u63 Z3273 63),(R Z6707 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4612 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1712,(R (R Z5430 u87 87) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z6074 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,(R (R Z6960 u70 70) u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1950 u46 46),(R (R Z5538 u90 90) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2883 u24 24),(R (R Z6302 u85 85) u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3735,(R Z7122 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4976 u90 90) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2166 106),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6539,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨(R (R Z3996 u72 72) u90 90),(R Z7615 u116 116),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4413 u90 90),(R (R Z7852 u116 116) u118 118),(R u1 Z39 1)⟩,⟨Z1410,Z5126,Z1410,Z1410⟩,⟨(R u110 Z2377 110),Z5882,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3335,(R Z6809 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z408 1),Z4708,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1791,(R (R Z5459 u87 87) u96 96),Z1791,Z1791⟩,⟨(R u49 Z2609 49),(R Z6106 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3618,(R Z6992 u70 70),Z3618,Z3618⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z4859 u36 36) u72 72),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z2007,(R Z5558 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2955 113),(R Z6404 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3771,(R (R Z7321 u83 83) u94 94),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z785 79),(R Z5006 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2186 106),(R Z5743 u96 96),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3164 127),Z6568,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4076,(R Z7647 u92 92),Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4513 u36 36) u96 96),Z152,Z152⟩,⟨(R Z1499 u85 85),(R Z5148 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5990 u68 68),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3399,(R (R Z6832 u68 68) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z452 65),(R Z4747 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5495 u87 87),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u49 Z2717 49),Z6148,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3663,(R Z7017 u70 70),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z660 79),(R Z4892 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2040,(R Z5586 u90 90),Z2040,Z2040⟩,⟨Z3018,(R Z6464 u92 92),Z3018,Z3018⟩,⟨Z3830,(R (R Z7427 u85 85) u92 92),Z3830,Z3830⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5026 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,(R Z5775 u36 36),Z2236,Z2236⟩,⟨(R u63 Z3232 63),Z6627,(R u63 Z3232 63),(R u63 Z3232 63)⟩,⟨(R Z4135 u90 90),(R (R Z7687 u92 92) u118 118),(R Z4135 u90 90),(R Z4135 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4560 u36 36),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5171,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,(R Z6027 u68 68),Z2479,Z2479⟩,⟨Z3464,(R (R Z6899 u70 70) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z512,(R (R Z4804 u72 72) u87 87),Z512,Z512⟩,⟨Z1912,(R Z5517 u90 90),Z1912,Z1912⟩,⟨(R u63 Z2811 63),(R (R Z6249 u83 83) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,Z7102,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z731 15),(R Z4953 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5650 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u127 Z3062 127),(R Z6495 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3873,Z7591,Z3873,Z3873⟩⟩,⟨⟨Z1289,Z5052,Z1289,Z1289⟩,⟨(R u106 Z2271 106),Z5803,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3254 127),(R Z6667 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,⟨(R Z4320 u87 87),(R Z7717 u94 94),(R Z4320 u87 87),(R Z4320 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4380 u90 90) u96 96),(R Z7768 u118 118),(R u1 Z12 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5104 u90 90) u96 96),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2314,Z5856,Z2314,Z2314⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6712 u118 118),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z4636,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5441 u87 87),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6081 u70 70),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3572,(R (R Z6977 u70 70) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z574,(R (R Z4828 u36 36) u72 72),Z574,Z574⟩,⟨(R u110 Z1961 110),(R (R Z5542 u36 36) u90 90),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u49 Z2920 49),(R Z6311 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3741,(R Z7127 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z755 79),(R Z4981 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2171 106),(R Z5719 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6546,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,⟨(R Z4016 u72 72),Z7622,(R Z4016 u72 72),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨Z88,(R Z4420 u90 90),Z88,Z88⟩,⟨Z1452,Z5130,Z1452,Z1452⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5942 u116 116),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3353,(R Z6813 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z423 1),(R Z4724 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1808,(R (R Z5463 u87 87) u96 96),Z1808,Z1808⟩,⟨Z2652,(R Z6124 u92 92),Z2652,Z2652⟩,⟨Z3633,(R (R Z6998 u70 70) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2016,(R Z5573 u90 90),Z2016,Z2016⟩,⟨Z2966,(R Z6438 u116 116),Z2966,Z2966⟩,⟨Z3795,(R (R Z7336 u83 83) u92 92),Z3795,Z3795⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5010 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2193,(R (R Z5750 u96 96) u120 120),Z2193,Z2193⟩,⟨Z3182,(R Z6591 u116 116),Z3182,Z3182⟩,⟨Z4087,(R Z7659 u92 92),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4519 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1506,(R Z5156 u36 36),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6003 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,(R (R (R Z6837 u68 68) u94 94) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z471,(R (R Z4753 u72 72) u87 87),Z471,Z471⟩,⟨Z1871,(R (R Z5500 u87 87) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6159 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,(R (R Z7025 u70 70) u118 118),Z3670,Z3670⟩⟩,⟨⟨Z688,(R Z4899 u72 72),Z688,Z688⟩,⟨Z2050,(R Z5603 u96 96),Z2050,Z2050⟩,⟨(R u63 Z3030 63),(R Z6473 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3843,(R (R (R Z7441 u85 85) u94 94) u116 116),Z3843,Z3843⟩⟩,⟨⟨Z1238,Z5032,Z1238,Z1238⟩,⟨Z2241,(R (R Z5780 u36 36) u120 120),Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z6635,(R u63 Z3238 63),(R u63 Z3238 63)⟩,⟨(R Z4152 u36 36),(R Z7691 u94 94),(R Z4152 u36 36),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨Z260,(R Z4573 u36 36),Z260,Z260⟩,⟨Z1629,(R Z5187 u120 120),Z1629,Z1629⟩,⟨Z2505,(R (R Z6038 u70 70) u83 83),Z2505,Z2505⟩,⟨Z3500,(R (R (R Z6921 u70 70) u83 83) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4809 u72 72) u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1922,(R (R Z5521 u90 90) u96 96),Z1922,Z1922⟩,⟨(R u63 Z2824 63),(R Z6255 u83 83),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3706,(R Z7108 u92 92),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z738 15),(R Z4962 u87 87),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2099,(R Z5657 u96 96),Z2099,Z2099⟩,⟨Z3080,(R Z6504 u94 94),Z3080,Z3080⟩,⟨Z3877,Z7597,Z3877,Z3877⟩⟩,⟨⟨Z1295,Z5056,Z1295,Z1295⟩,⟨Z2276,Z5810,Z2276,Z2276⟩,⟨(R u127 Z3258 127),(R Z6680 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩,⟨(R (R Z4332 u36 36) u87 87),(R (R Z7725 u94 94) u118 118),(R (R Z4332 u36 36) u87 87),(R (R Z4332 u36 36) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4388 u90 90),(R Z7817 u118 118),(R u65 Z25 65)⟩,⟨Z1395,(R Z5109 u90 90),Z1395,Z1395⟩,⟨(R Z2319 u46 46),(R Z5860 u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3320,(R (R Z6736 u68 68) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z360,Z4676,Z360,Z360⟩,⟨Z1765,(R Z5450 u87 87),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R (R Z6091 u70 70) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,(R (R Z6983 u70 70) u94 94),Z3589,Z3589⟩⟩,⟨⟨Z581,(R (R Z4846 u72 72) u120 120),Z581,Z581⟩,⟨Z1983,(R (R Z5549 u36 36) u90 90),Z1983,Z1983⟩,⟨(R u49 Z2930 49),(R Z6330 u85 85),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3760,Z7136,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z761 15),(R Z4988 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5723 u96 96),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u63 Z3127 63),Z6551,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4036 u72 72),(R (R Z7634 u92 92) u94 94),(R Z4036 u72 72),(R Z4036 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4456,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z5960 u68 68),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3375,(R (R Z6819 u68 68) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4737 u72 72) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1814,(R Z5476 u87 87),Z1814,Z1814⟩,⟨(R (R Z2671 u20 20) u36 36),Z6132,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3641,(R (R Z7006 u70 70) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4873 u72 72) u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z2028,(R (R Z5578 u90 90) u120 120),Z2028,Z2028⟩,⟨(R Z2988 u42 42),Z6448,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3810,(R (R Z7347 u83 83) u94 94),Z3810,Z3810⟩⟩,⟨⟨Z935,(R Z5017 u36 36),Z935,Z935⟩,⟨Z2205,(R (R Z5758 u36 36) u120 120),Z2205,Z2205⟩,⟨(R Z3198 u46 46),Z6607,(R Z3198 u46 46),(R Z3198 u46 46)⟩,⟨Z4104,(R (R Z7671 u92 92) u118 118),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4536 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1513,Z5161,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6012 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R (R Z6886 u70 70) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R Z482 u42 42),(R Z4759 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1893,(R Z5505 u87 87),Z1893,Z1893⟩,⟨Z2764,Z6167,Z2764,Z2764⟩,⟨Z3683,(R (R Z7056 u83 83) u92 92),Z3683,Z3683⟩⟩,⟨⟨(R Z695 u46 46),(R Z4910 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2057,(R Z5607 u96 96),Z2057,Z2057⟩,⟨(R u63 Z3037 63),(R (R Z6482 u92 92) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3858,(R Z7569 u92 92),Z3858,Z3858⟩⟩,⟨⟨Z1260,Z5043,Z1260,Z1260⟩,⟨Z2252,(R Z5785 u36 36),Z2252,Z2252⟩,⟨(R u63 Z3244 63),(R Z6647 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩,⟨Z4160,(R Z7696 u94 94),Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z4584 u36 36),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5418 u87 87) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6050 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3519,(R (R (R Z6930 u70 70) u83 83) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4813 u72 72) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1930,(R (R Z5529 u90 90) u120 120),Z1930,Z1930⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6268 u83 83),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3721,(R Z7112 u92 92),Z3721,Z3721⟩⟩,⟨⟨(R u79 Z743 79),(R Z4966 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2107 u42 42),(R Z5662 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R (R Z6522 u94 94) u116 116),Z3087,Z3087⟩,⟨Z3881,Z7604,Z3881,Z3881⟩⟩,⟨⟨Z1304,(R (R Z5091 u87 87) u96 96),Z1304,Z1304⟩,⟨(R u106 Z2280 106),Z5823,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3265 63),(R Z6684 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩,⟨(R Z4352 u87 87),(R (R Z7732 u94 94) u118 118),(R Z4352 u87 87),(R Z4352 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4405 u90 90),Z7826,(R u65 Z32 65)⟩,⟨Z1401,(R Z5113 u90 90),Z1401,Z1401⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨Z3325,(R (R Z6780 u68 68) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R Z377 u24 24),Z4692,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1786 u36 36),(R (R (R Z5454 u36 36) u87 87) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2596 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3614,(R (R Z6987 u70 70) u94 94),Z3614,Z3614⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4855 u72 72) u96 96),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z2001,(R Z5554 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3764,Z7157,Z3764,Z3764⟩⟩,⟨⟨(R u15 Z765 15),Z5001,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5738 u96 96),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3140 63),(R Z6563 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4052,(R (R (R Z7640 u92 92) u94 94) u116 116),Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4472 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5144 u96 96),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u110 Z2389 110),(R Z5978 u68 68),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3393,(R (R Z6828 u68 68) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z446 65),(R Z4742 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1849,(R Z5480 u87 87),Z1849,Z1849⟩,⟨(R u49 Z2705 49),Z6140,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3647,(R (R Z7013 u70 70) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4880 u72 72) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2033,(R Z5582 u90 90),Z2033,Z2033⟩,⟨(R u106 Z2994 106),(R Z6455 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3823,(R Z7355 u83 83),Z3823,Z3823⟩⟩,⟨⟨(R Z941 u20 20),Z5021,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2217,(R Z5763 u36 36),Z2217,Z2217⟩,⟨(R Z3203 u46 46),(R Z6619 u116 116),(R Z3203 u46 46),(R Z3203 u46 46)⟩,⟨Z4117,(R (R Z7679 u92 92) u116 116),Z4117,Z4117⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4547 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1553,Z5166,Z1553,Z1553⟩,⟨Z2454,(R (R Z6022 u68 68) u118 118),Z2454,Z2454⟩,⟨Z3456,(R Z6892 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4800 u72 72) u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1900,(R Z5509 u90 90),Z1900,Z1900⟩,⟨(R Z2776 u22 22),(R Z6242 u83 83),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3690,Z7097,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z726 15),(R Z4918 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2078 u72 72),Z5619,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u127 Z3051 127),(R Z6490 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3863,(R Z7579 u94 94),Z3863,Z3863⟩⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z5047,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5791,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3250 127),Z6655,(R u127 Z3250 127),(R u127 Z3250 127)⟩,⟨(R Z4180 u120 120),(R Z7706 u94 94),(R Z4180 u120 120),(R Z4180 u120 120)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4592,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5422 u87 87) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2522 49),(R Z6062 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3525,(R (R (R Z6943 u70 70) u85 85) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4818 u72 72) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1937,(R (R Z5533 u90 90) u96 96),Z1937,Z1937⟩,⟨Z2870,(R (R Z6286 u83 83) u118 118),Z2870,Z2870⟩,⟨Z3726,(R Z7117 u92 92),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z747 79),(R Z4970 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2113 106),(R (R Z5708 u36 36) u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,(R Z6531 u94 94),Z3093,Z3093⟩,⟨Z3886,(R Z7609 u116 116),Z3886,Z3886⟩⟩,⟨⟨Z1343,(R Z5096 u87 87),Z1343,Z1343⟩,⟨(R u106 Z2284 106),Z5828,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u63 Z3269 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,⟨(R (R Z4357 u87 87) u120 120),Z7747,(R (R Z4357 u87 87) u120 120),(R (R Z4357 u87 87) u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25141 ok25141)
