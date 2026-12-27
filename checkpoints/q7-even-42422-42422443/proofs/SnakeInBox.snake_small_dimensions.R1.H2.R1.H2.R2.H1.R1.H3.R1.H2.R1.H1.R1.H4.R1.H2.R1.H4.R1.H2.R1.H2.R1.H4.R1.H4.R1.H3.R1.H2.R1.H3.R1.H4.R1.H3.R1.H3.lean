import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s26362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85766403784732) (lf 7969885260326791331908) (lf 57349)) (node (lf 64325524299797) (lf 8265123215508996046876) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978123) (lf 6375440392) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754468946164) (lf 134155384815724) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5301739535) (lf 1008889885857349648) (lf 5301739535) (lf 5301739535)) (node (lf 1597507) (lf 109958679560244) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 12818677772) (lf 17248821469) (lf 17248821469)) (node (lf 3293453) (lf 882786895388639244) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 837753097467363352) (lf 13745439023113) (lf 13745439023113)) (node (lf 99740291233317385788735498) (lf 8265123232001670463546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358860) (lf 118760074313770) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3227973) (lf 882786895388966932) (lf 3227973) (lf 3227973))) (node (node (lf 1319063) (lf 1134990677303492632) (lf 1319063) (lf 1319063)) (node (lf 120410953375891) (lf 8043708269816829296716) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 122608700686404) (lf 16712130743) (lf 16712130743)) (node (lf 3244397) (lf 891810589734125618) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 109955995041827) (lf 1098986069003436100) (lf 4630585349)) (node (lf 35737953558581) (lf 113254932676654) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 108864469516296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 1098959680723648520) (lf 2105591) (lf 2105591))) (node (node (lf 3422724115) (lf 138546787024912) (lf 3422724115) (lf 3422724115)) (node (lf 13423386818) (lf 16643981364) (lf 13423386818) (lf 13423386818)) (node (lf 106994141370981130044981282) (lf 909808494965243924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 4026990604) (lf 3391773) (lf 3391773))) (node (node (lf 118757994471572) (lf 100065759117336) (lf 118757994471572) (lf 118757994471572)) (node (lf 59928551710789) (lf 13825065024) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 1004423675128807474) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359055) (lf 1098959680724336660) (lf 3359055) (lf 3359055))) (node (node (lf 6509830173) (lf 85769423585308) (lf 6509830173) (lf 6509830173)) (node (lf 103367511432038939215151126) (lf 117661569302606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 108858899685446) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3342709) (lf 107759119401016) (lf 3342709) (lf 3342709)))) (node (node (node (lf 40133315338247) (lf 548928) (lf 40133315338247) (lf 40133315338247)) (node (lf 32439015923739) (lf 900819985864507444) (lf 32439015923739) (lf 32439015923739)) (node (lf 105181121531399715726917660) (lf 7248535560) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034801) (lf 118753161838600) (lf 8658034801) (lf 8658034801))) (node (node (lf 29139004465171) (lf 13690830864) (lf 29139004465171) (lf 29139004465171)) (node (lf 127008023109831) (lf 1135007169977516086) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 14965620774) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 7248248844) (lf 3195179) (lf 3195179))) (node (node (lf 12550627467) (lf 1008889885857677336) (lf 12550627467) (lf 12550627467)) (node (lf 43435743043599) (lf 1117015860944044096) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 118760074313784) (lf 16443662515) (lf 16443662515)) (node (lf 3227993) (lf 120952453562406) (lf 3227993) (lf 3227993))) (node (node (lf 56628003266567) (lf 10469507100) (lf 56628003266567) (lf 56628003266567)) (node (lf 1777753) (lf 138552827412566) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 972892974609006674) (lf 8389615675) (lf 8389615675)) (node (lf 3441023) (lf 120953527566392) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (node (lf 35738221977629) (lf 1135009369000722484) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 14965735436) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 972885277557686280) (lf 3285391) (lf 3285391))) (node (node (lf 1677910023) (lf 702645109048705048) (lf 1677910023) (lf 1677910023)) (node (lf 48933166948361) (lf 12482773050) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 12818645030) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 120953527566348) (lf 3277113) (lf 3277113))) (node (node (lf 121506840682645) (lf 117657945423896) (lf 121506840682645) (lf 121506840682645)) (node (lf 123159128408264) (lf 119860189937736) (lf 123159128408264) (lf 123159128408264)) (node (lf 139104933028083) (lf 12818677820) (lf 139104933028083) (lf 139104933028083)) (node (lf 3490145) (lf 97860561862706) (lf 3490145) (lf 3490145))) (node (node (lf 102816619585683) (lf 8265060165114212745244) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709622509721) (lf 1117010363386036310) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727732084845) (lf 122610042896472) (lf 68727732084845) (lf 68727732084845)) (node (lf 878287699444989976) (lf 990900775847247932) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 548869) (lf 10469531676) (lf 7969903274725300846660) (lf 548869)) (node (lf 31339772796967) (lf 1116978477548830748) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 122605478772744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468896988) (lf 107756703023112) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 5301985295) (lf 85766202163216) (lf 5301985295) (lf 5301985295)) (node (lf 680003) (lf 1008918473160097844) (lf 680003) (lf 680003)) (node (lf 9445746397716005191840) (lf 134155384815628) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457297) (lf 2818883596) (lf 3457297) (lf 3457297))) (node (node (lf 48932092846101) (lf 927825091356950552) (lf 48932092846101) (lf 48932092846101)) (node (lf 129207314784459) (lf 918844280247222336) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 14966128682) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 81371108704276) (lf 3162439) (lf 3162439))) (node (node (lf 1269911) (lf 918820090991198236) (lf 1269911) (lf 1269911)) (node (lf 981902380672499858) (lf 123158993305676) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1098986069003329604) (lf 16577781943) (lf 16577781943)) (node (lf 3285391) (lf 108856349261880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 426019) (lf 9002983994349209714758) (lf 1006706695)) (node (lf 66524816023607) (lf 13422362670) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817037) (lf 115461539381256) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 4026875912) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 1116992771199516688) (lf 5570453523) (lf 5570453523)) (node (lf 56630687948871) (lf 123152819290164) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990851) (lf 972882532805312532) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 118753161838604) (lf 3359007) (lf 3359007))) (node (node (lf 3959660571) (lf 9297978751853001097240) (lf 3959660571) (lf 3959660571)) (node (lf 59928551710733) (lf 14362001472) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255348851) (lf 97863783407666) (lf 8255348851) (lf 8255348851)) (node (lf 3539279) (lf 97860561813542) (lf 3539279) (lf 3539279))) (node (node (lf 4362346513) (lf 7527091322972686172188) (lf 4362346513) (lf 4362346513)) (node (lf 135804250415315) (lf 136353267253326) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 1004418179181199434) (lf 136905775554777) (lf 136905775554777)) (node (lf 3449251) (lf 108858631045176) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9739988966106397196292) (lf 13423370312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550665754) (lf 1008906378532012084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766861) (lf 105013292728332) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657969217) (lf 134148203675656) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182728842672787832836) (lf 14630469648) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7896134315035445444742) (lf 8265060179407863906358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 14965735462) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 990899676335603724) (lf 3326251) (lf 3326251))) (node (node (lf 33537051025429) (lf 109961363914776) (lf 33537051025429) (lf 33537051025429)) (node (lf 12322920488879339913230) (lf 1135043453861691456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 14966128696) (lf 16846315699) (lf 16846315699)) (node (lf 3440987) (lf 107759387836454) (lf 3440987) (lf 3440987))) (node (node (lf 10994736874783047434250) (lf 1116978477548437532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426882121) (lf 138553095848026) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255266875) (lf 115455701016658) (lf 8255266875) (lf 8255266875)) (node (lf 107212584542232) (lf 134148204101688) (lf 107212584542232) (lf 107212584542232)))) (node (node (node (lf 42332338626571) (lf 16913031292) (lf 42332338626571) (lf 42332338626571)) (node (lf 11658900734477227950108) (lf 524340) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 778319) (lf 107758515421196) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1098986069003108360) (lf 3350935) (lf 3350935))) (node (node (lf 5838659603) (lf 85772107743256) (lf 5838659603) (lf 5838659603)) (node (lf 119310502125765) (lf 1135009369000771642) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 134155384815654) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 1098959680723795988) (lf 3522875) (lf 3522875))) (node (node (lf 120957017759898) (lf 136349643374616) (lf 120957017759898) (lf 120957017759898)) (node (lf 15034056904) (lf 138551887888456) (lf 15034056904) (lf 15034056904)) (node (lf 16913441010) (lf 891820484734795844) (lf 16913441010) (lf 16913441010)) (node (lf 3195235) (lf 97863783088178) (lf 3195235) (lf 3195235))) (node (node (lf 133053122240658) (lf 7896134290838605381660) (lf 133053122240658) (lf 133053122240658)) (node (lf 136904298930377) (lf 1135030259722092640) (lf 136904298930377) (lf 136904298930377)) (node (lf 70926889492573) (lf 122610311299164) (lf 70926889492573) (lf 70926889492573)) (node (lf 83567178965016) (lf 111057922768956) (lf 83567178965016) (lf 83567178965016))))) (node (node (node (node (lf 286739) (lf 1116978477548199964) (lf 9002920942854914785348) (lf 286739)) (node (lf 30239992635415) (lf 109955995041838) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 14965620744) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 6979420168) (lf 1056863) (lf 1056863))) (node (node (lf 9346855575561) (lf 85769423388688) (lf 9346855575561) (lf 9346855575561)) (node (lf 1728707) (lf 963883575726948404) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 122605478952980) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 7248068620) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107210760) (lf 1008889885857579032) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 129206509461643) (lf 1008916274136809536) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 134155384815658) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 882786897804951572) (lf 3293511) (lf 3293511))) (node (node (lf 1237135) (lf 837755296490618908) (lf 1237135) (lf 1237135)) (node (lf 1761367) (lf 8043744298613848326220) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 945864779774967878) (lf 66528440295513) (lf 66528440295513)) (node (lf 3457393) (lf 120952453562424) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617368583) (lf 138546787147828) (lf 990902975944425546) (lf 2617368583)) (node (lf 66524279119897) (lf 14362001454) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398229021) (lf 118753631862792) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 891810587452260360) (lf 2023663) (lf 2023663))) (node (node (lf 14161191059) (lf 524304) (lf 14161191059) (lf 14161191059)) (node (lf 98531217785703672605851654) (lf 8043618185729653817398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 134148203675660) (lf 3490079) (lf 3490079))) (node (node (lf 6107127819) (lf 9150422813661565763608) (lf 6107127819) (lf 6107127819)) (node (lf 59929625468941) (lf 16643981376) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 14965768248) (lf 7986896947) (lf 7986896947)) (node (lf 3277139) (lf 118753161838630) (lf 3277139) (lf 3277139))) (node (node (lf 15100813469) (lf 7379535384781250838556) (lf 15100813469) (lf 15100813469)) (node (lf 118211661586583) (lf 8265123242996786741326) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284696) (lf 1004423676739420234) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3219847) (lf 111057922768952) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 13826023502) (lf 1138699) (lf 1138699)) (node (lf 1126004372998078618) (lf 102258876825652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890863261) (lf 6375653388) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249018081) (lf 115454224334856) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182836931263069331460) (lf 16912449552) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1646665) (lf 12214730806) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 107758515421222) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 108858631045132) (lf 3522863) (lf 3522863))) (node (node (lf 51129237020685) (lf 7600977376260437671960) (lf 51129237020685) (lf 51129237020685)) (node (lf 16040714439) (lf 8043699260418551283784) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867123) (lf 107764957872188) (lf 68727597867123) (lf 68727597867123)) (node (lf 3244381) (lf 107756703383594) (lf 3244381) (lf 3244381))) (node (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 16643981424) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003)) (node (lf 119859854393379) (lf 972885277557686332) (lf 119859854393379) (lf 119859854393379)))) (node (node (node (lf 81000833945388945089052676) (lf 1117015865977405536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 516143) (lf 136347495432244) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 118760074313740) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 111057922768904) (lf 3211529) (lf 3211529))) (node (node (lf 12282175639) (lf 9150287705672744402968) (lf 12282175639) (lf 12282175639)) (node (lf 1663051) (lf 9298077849736501100602) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 12818284586) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 7231925398996240449556) (lf 3408193) (lf 3408193))) (node (node (lf 778273) (lf 9150548914451132366872) (lf 778273) (lf 778273)) (node (lf 63227757748243) (lf 9150548940839411433544) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147447) (lf 945863680263340100) (lf 8121147447) (lf 8121147447)) (node (lf 3342691) (lf 97863514685490) (lf 3342691) (lf 3342691))) (node (node (lf 31339638579221) (lf 9298086840443081441308) (lf 31339638579221) (lf 31339638579221)) (node (lf 1117015867454570696) (lf 14965792806) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68726792364093) (lf 12818677864) (lf 68726792364093) (lf 68726792364093)) (node (lf 1008913529116033048) (lf 118754235842620) (lf 1008913529116033048) (lf 1008913529116033048))))) (node (node (node (node (lf 1204363) (lf 1597486) (lf 990899677141106756) (lf 1204363)) (node (lf 104465887019158) (lf 123151745187886) (lf 104465887019158) (lf 104465887019158)) (node (lf 120410684874907) (lf 12818284552) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 882786895388639240) (lf 974959) (lf 974959))) (node (node (lf 1224996691971784712) (lf 100059182432272) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 97926681079912863791333380) (lf 14362001460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 6979665932) (lf 3424537) (lf 3424537))) (node (node (lf 972865490711134356) (lf 819738699360550936) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8634058123378647646346) (lf 13690830912) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 882803389875388466) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244363) (lf 9002902902068126203924) (lf 3244363) (lf 3244363))) (node (node (lf 8191210140627507527822) (lf 927827290380206108) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48934106488855) (lf 8265123241897275113548) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 990900776048754758) (lf 66528306077753) (lf 66528306077753)) (node (lf 3539315) (lf 891820483057057848) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13355835527) (lf 13087752250) (lf 9003002018643323879512) (lf 13355835527)) (node (lf 1531963) (lf 16643981358) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 12818645000) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 107756703383560) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 927851479636181008) (lf 14161240211) (lf 14161240211)) (node (lf 127007486189767) (lf 12214337590) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 81371108990996) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 115454224334860) (lf 3227943) (lf 3227943))) (node (node (lf 12550643867) (lf 927825091357048856) (lf 12550643867) (lf 12550643867)) (node (lf 14832738501) (lf 1135024762163740736) (lf 14832738501) (lf 14832738501)) (node (lf 111830139851395719213236274) (lf 108856349286456) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3473751) (lf 107756703416358) (lf 3473751) (lf 3473751))) (node (node (lf 352291) (lf 9150422815860589019164) (lf 352291) (lf 352291)) (node (lf 8191327264458147414166) (lf 119861129461846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 122609103372362) (lf 2056315) (lf 2056315)) (node (lf 3506557) (lf 118754235842616) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5033271307) (lf 14630469667) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311931) (lf 12482723892) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197264028) (lf 105015306240012) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195139) (lf 7248248840) (lf 3195139) (lf 3195139))) (node (node (lf 10470203538) (lf 1135030259721961488) (lf 10470203538) (lf 10470203538)) (node (lf 57730333745223) (lf 9150593966940080570422) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860028488) (lf 122609640030246) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424565) (lf 111057922768908) (lf 3424565) (lf 3424565))) (node (node (lf 85837127537679366701088780) (lf 9298077831044803428376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893214409) (lf 7896134315027861192776) (lf 13893214409) (lf 13893214409)) (node (lf 13724936103172250681444) (lf 118760074313788) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375457) (lf 6979780650) (lf 3375457) (lf 3375457))) (node (node (lf 63225610002451) (lf 9150485866255372320796) (lf 63225610002451) (lf 63225610002451)) (node (lf 12691792317210438467608) (lf 9150566962934502342742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16846250171) (lf 118754235899992) (lf 16846250171) (lf 16846250171)) (node (lf 107214597963792) (lf 1098986069003108412) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 9887797112474236461060) (lf 83567178874896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11806492703664705601592) (lf 13422362676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106390194929471084095537184) (lf 122610311200780) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326217) (lf 7248609288) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 10200924184) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385855918146) (lf 123157785346106) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 122608834625578) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 990873288056438804) (lf 3522881) (lf 3522881))) (node (node (lf 188431) (lf 1008889886931681304) (lf 188431) (lf 188431)) (node (lf 12470512451469747699730) (lf 1135017065582559304) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 990899676537126980) (lf 7986667575) (lf 7986667575)) (node (lf 3309929) (lf 8117450195821876772914) (lf 3309929) (lf 3309929))) (node (node (lf 64324987412501) (lf 10469900316) (lf 64324987412501) (lf 64324987412501)) (node (lf 1117015867454455960) (lf 122609640030271) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 114852675792889672121417788) (lf 134148204068959) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 107212853067804) (lf 120953527566396) (lf 107212853067804) (lf 107212853067804)))))) (node (node (node (node (node (lf 90117) (lf 900827138327379996) (lf 8117459212916736180292) (lf 90117)) (node (lf 11363716799950966136882) (lf 1008892085954936860) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398212635) (lf 14965374984) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975708) (lf 81365202731016) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3154239499) (lf 1116976278524854288) (lf 3154239499) (lf 3154239499)) (node (lf 565315) (lf 1135017065582231604) (lf 565315) (lf 565315)) (node (lf 15101304993) (lf 7248535564) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 909808493555515404) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301641) (lf 83567179104280) (lf 31337759301641) (lf 31337759301641)) (node (lf 120410416455883) (lf 9298167921729048674362) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 120952655151146) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 891794094777925652) (lf 3260741) (lf 3260741))) (node (node (lf 1319055) (lf 9298275989428408090648) (lf 1319055) (lf 1319055)) (node (lf 133605092909203) (lf 8265069198701746569292) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 107759388057668) (lf 16577880279) (lf 16577880279)) (node (lf 3260781) (lf 1098976173398753330) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1409392645) (lf 109955995164724) (lf 909835983628353606) (lf 1409392645)) (node (lf 31339772813337) (lf 524334) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 122608834625544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 3758407688) (lf 2105583) (lf 2105583))) (node (node (lf 5570207763) (lf 100059853537296) (lf 5570207763) (lf 5570207763)) (node (lf 13691822274) (lf 16912449588) (lf 13691822274) (lf 13691822274)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 107756703383564) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 8264961083723387158552) (lf 1269787) (lf 1269787)) (node (lf 42336231399437) (lf 981897974504865856) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723048) (lf 105015306682418) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440975) (lf 1098959680724369428) (lf 3440975) (lf 3440975))) (node (node (lf 2214797329) (lf 1134992876326256668) (lf 2214797329) (lf 2214797329)) (node (lf 103367511432038939215052822) (lf 119860592590926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 122608834936902) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3252619) (lf 107759387836472) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271621) (lf 1597504) (lf 13745036271621) (lf 13745036271621)) (node (lf 67623924949035) (lf 918834384642424884) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890977997) (lf 14966161416) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034785) (lf 120952453529608) (lf 8658034785) (lf 8658034785))) (node (node (lf 29139004497941) (lf 963883575726948368) (lf 29139004497941) (lf 29139004497941)) (node (lf 118211393151111) (lf 109963377180726) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 105015306240038) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 891820483057057804) (lf 3244331) (lf 3244331))) (node (node (lf 14698111115) (lf 83570400428056) (lf 14698111115) (lf 14698111115)) (node (lf 12322920488879339946054) (lf 1135030259721961536) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 118753631862840) (lf 16577880275) (lf 16577880275)) (node (lf 3277145) (lf 6979813414) (lf 3277145) (lf 3277145))) (node (node (lf 10847144907794593103878) (lf 981870486714056732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53332287348809) (lf 123159932829786) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255332443) (lf 1004421478253002834) (lf 8255332443) (lf 8255332443)) (node (lf 3473791) (lf 1098999263142838328) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13624369291) (lf 1597552) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311925) (lf 109955995140148) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 12818284556) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 990899676335603720) (lf 3293443) (lf 3293443))) (node (node (lf 3691192343) (lf 7379400274593406222360) (lf 3691192343) (lf 3691192343)) (node (lf 57729259970569) (lf 1008908577555349562) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 12818677798) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 7248609292) (lf 3359035) (lf 3359035))) (node (node (lf 87971467575444) (lf 119856968712216) (lf 87971467575444) (lf 87971467575444)) (node (lf 13826097352) (lf 123158724870216) (lf 13826097352) (lf 13826097352)) (node (lf 138555110105330) (lf 134148203995196) (lf 138555110105330) (lf 138555110105330)) (node (lf 3514795) (lf 882803388063350834) (lf 3514795) (lf 3514795))) (node (node (lf 133603213631667) (lf 918820093407363100) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903762043081) (lf 9298276023513268551766) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732084829) (lf 1098997069152944216) (lf 68727732084829) (lf 68727732084829)) (node (lf 107212584632344) (lf 108858631045180) (lf 107212584632344) (lf 107212584632344))))) (node (node (node (node (lf 90119) (lf 13087506460) (lf 8117477227315245695044) (lf 90119)) (node (lf 31339772698647) (lf 1134992876326748188) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 12818104328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 108856348868616) (lf 1056891) (lf 1056891))) (node (node (lf 13892706443) (lf 918820090991050768) (lf 13892706443) (lf 13892706443)) (node (lf 1614019) (lf 112157702848564) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 105013292875796) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 4026843148) (lf 3490065) (lf 3490065))) (node (node (lf 48932092846089) (lf 10200973336) (lf 48932092846089) (lf 48932092846089)) (node (lf 120410282221707) (lf 13422362688) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 12818677802) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 1098959680723976212) (lf 3211591) (lf 3211591))) (node (node (lf 1269903) (lf 10469359644) (lf 1269903) (lf 1269903)) (node (lf 1089988771729391762) (lf 13691125836) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1099000917779185732) (lf 16577650871) (lf 16577650871)) (node (lf 3375473) (lf 111055640952888) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1543577607) (lf 548916) (lf 108858899759174) (lf 1543577607)) (node (lf 66524279136281) (lf 13690830894) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 115455096930312) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 97860293378056) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 102258876825616) (lf 10134659219) (lf 10134659219)) (node (lf 47834057990151) (lf 1135030259721961524) (lf 47834057990151) (lf 47834057990151)) (node (lf 133056612319426) (lf 972858889748545556) (lf 133056612319426) (lf 133056612319426)) (node (lf 3408159) (lf 120952453529612) (lf 3408159) (lf 3408159))) (node (node (lf 6107144219) (lf 837753097870065688) (lf 6107144219) (lf 6107144219)) (node (lf 59929625468997) (lf 14630469696) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 122607492759602) (lf 7852679251) (lf 7852679251)) (node (lf 3162451) (lf 882803388063301670) (lf 3162451) (lf 3162451))) (node (node (lf 6509830161) (lf 100066027552796) (lf 6509830161) (lf 6509830161)) (node (lf 135804250415303) (lf 138552290541646) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 972888576562495562) (lf 141303956283609) (lf 141303956283609)) (node (lf 3506553) (lf 108858899480632) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205138888510980100) (lf 13690830883) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94905178124558541550600218) (lf 100063074762804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733389981) (lf 81370235961356) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657838145) (lf 107756703416328) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182836931263069331474) (lf 15033171984) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8486430125394151096454) (lf 8265069186607118663734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135255904018630) (lf 4228349990) (lf 135255904018630) (lf 135255904018630)) (node (lf 3359023) (lf 107759119400972) (lf 3359023) (lf 3359023))) (node (node (lf 51129237069845) (lf 7896107267041817853976) (lf 51129237069845) (lf 51129237069845)) (node (lf 13893198023) (lf 7600977402648716738632) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 12818677816) (lf 16309182643) (lf 16309182643)) (node (lf 3490139) (lf 97860293378090) (lf 3490139) (lf 3490139))) (node (node (lf 10994736881380117200906) (lf 1134992876326354972) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106505241) (lf 15033303136) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255135803) (lf 122609640210514) (lf 8255135803) (lf 8255135803)) (node (lf 107212852977692) (lf 891820483057057852) (lf 107212852977692) (lf 107212852977692)))) (node (node (node (lf 15944059559941) (lf 981902379597906006) (lf 15944059559941) (lf 15944059559941)) (node (lf 532543) (lf 119852807749684) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 108858027065356) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 972886377069330440) (lf 3482023) (lf 3482023))) (node (node (lf 5838921751) (lf 8043483061248158040088) (lf 5838921751) (lf 5838921751)) (node (lf 14564270279) (lf 109963645616186) (lf 14564270279) (lf 14564270279)) (node (lf 16040943819) (lf 12818251818) (lf 16040943819) (lf 16040943819)) (node (lf 3277117) (lf 81367618895892) (lf 3277117) (lf 3277117))) (node (node (lf 120956816408724) (lf 138548666662936) (lf 120956816408724) (lf 120956816408724)) (node (lf 1728595) (lf 8043744296414825070664) (lf 1728595) (lf 1728595)) (node (lf 16913465589) (lf 909834883244310596) (lf 16913465589) (lf 16913465589)) (node (lf 3228003) (lf 1098976173398360114) (lf 3228003) (lf 3228003))) (node (node (lf 133053390676114) (lf 8043708243428550230044) (lf 133053390676114) (lf 133053390676114)) (node (lf 123709622395033) (lf 9298276029010826690656) (lf 123709622395033) (lf 123709622395033)) (node (lf 68727329366109) (lf 120953527591004) (lf 68727329366109) (lf 68727329366109)) (node (lf 83567380529176) (lf 990907372917112892) (lf 83567380529176) (lf 83567380529176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548462108) (lf 972885278631592004) (lf 77978150488493595035746308)) (node (lf 65424633258023) (lf 112155286732846) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 105015306240008) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 7247855624) (lf 1007735) (lf 1007735))) (node (node (lf 18143082815497) (lf 1116978477548142608) (lf 18143082815497) (lf 18143082815497)) (node (lf 1613893) (lf 1008919572671742004) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1004400583371014164) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 3758440460) (lf 3293461) (lf 3293461))) (node (node (lf 119307280507029) (lf 83570400329752) (lf 119307280507029) (lf 119307280507029)) (node (lf 8634058124478226456770) (lf 109958679560256) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 122607492333618) (lf 16040911055) (lf 16040911055)) (node (lf 3342663) (lf 882786898073387028) (lf 3342663) (lf 3342663))) (node (node (lf 1564823) (lf 85766202359836) (lf 1564823) (lf 1564823)) (node (lf 48934106587207) (lf 8265105227498765598796) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295481) (lf 1004418178912763974) (lf 66528440295481) (lf 66528440295481)) (node (lf 3482023) (lf 6979813432) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 878304194132918326) (lf 111057923014730) (lf 4764852231)) (node (lf 66524816023577) (lf 14630469678) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 122610042732552) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 97863514603528) (lf 2023647) (lf 2023647))) (node (node (lf 12013723795) (lf 123151745286160) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821732469624815622) (lf 900819985864589366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 105013293416468) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 107756703416332) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 9297996766251510611992) (lf 6107389979) (lf 6107389979)) (node (lf 13758980293) (lf 16912449600) (lf 13758980293) (lf 13758980293)) (node (lf 8255332435) (lf 107764957872184) (lf 8255332435) (lf 8255332435)) (node (lf 3359063) (lf 120952453529638) (lf 3359063) (lf 3359063))) (node (node (lf 15100813465) (lf 102265050841116) (lf 15100813465) (lf 15100813465)) (node (lf 135804116164759) (lf 981897975981359182) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905708437720) (lf 111057654505546) (lf 136905708437720) (lf 136905708437720)) (node (lf 3391869) (lf 972892974139195448) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006739467) (lf 14362001443) (lf 1006739467) (lf 1006739467)) (node (lf 137451705688218) (lf 900822184887795764) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103322218653) (lf 14965587980) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304157634784) (lf 118753161871368) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 86321931657363) (lf 1008923970718318608) (lf 86321931657363) (lf 86321931657363)) (node (lf 48933166964805) (lf 136351656640566) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 122608700391462) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 972888576092618764) (lf 3162419) (lf 3162419))) (node (node (lf 51131384569877) (lf 112160387203096) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893165199) (lf 8265060189303468556360) (lf 13893165199) (lf 13893165199)) (node (lf 68727329415221) (lf 107758515421244) (lf 68727329415221) (lf 68727329415221)) (node (lf 3277149) (lf 108856349229098) (lf 3277149) (lf 3277149))) (node (node (lf 32439284441139) (lf 7896107269240841109532) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 16912449648) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 990910671653404760) (lf 16980598971) (lf 16980598971)) (node (lf 107212584452112) (lf 990899676335603772) (lf 107212584452112) (lf 107212584452112)))) (node (node (node (lf 9887797105876965343236) (lf 136352529055856) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564859) (lf 138546787123252) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 118753631862796) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 118754235842568) (lf 3227913) (lf 3227913))) (node (node (lf 14429659287) (lf 9297861658262689251352) (lf 14429659287) (lf 14429659287)) (node (lf 50033081294923) (lf 113262180548666) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 107764957872170) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440961) (lf 81367887446036) (lf 3440961) (lf 3440961))) (node (node (lf 221207) (lf 9298122867041077215256) (lf 221207) (lf 221207)) (node (lf 63228026183699) (lf 8265123239698251857992) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896983) (lf 1004418178778546244) (lf 7986896983) (lf 7986896983)) (node (lf 3178857) (lf 1098976173398392882) (lf 3178857) (lf 3178857))) (node (node (lf 64325255864371) (lf 117658213859356) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008925627905540248) (lf 122608700391487) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852675792889672658419804) (lf 7248609375) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 107212585173016) (lf 118754504278076) (lf 107212585173016) (lf 107212585173016))))) (node (node (node (node (lf 106662426919046) (lf 117660831105070) (lf 990899677409542212) (lf 106662426919046)) (node (lf 135252682399922) (lf 138546787024942) (lf 135252682399922) (lf 135252682399922)) (node (lf 138003407790235) (lf 107764957872136) (lf 138003407790235) (lf 138003407790235)) (node (lf 909407) (lf 891794094777597960) (lf 909407) (lf 909407))) (node (node (lf 1224996691971768328) (lf 4295393296) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11953940559313576148996) (lf 14630469684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876611) (lf 1004410478975811604) (lf 876611) (lf 876611)) (node (lf 3490073) (lf 7248101388) (lf 3490073) (lf 3490073))) (node (node (lf 972865490711134356) (lf 7379517368183718068248) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8634058124478159274122) (lf 1008918473160097856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 1004410480989077554) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260747) (lf 909808495837659156) (lf 3260747) (lf 3260747))) (node (node (lf 2214830105) (lf 10469408796) (lf 2214830105) (lf 2214830105)) (node (lf 65426781003847) (lf 1008918474234003532) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528305946681) (lf 1004423676470984774) (lf 66528305946681) (lf 66528305946681)) (node (lf 3178869) (lf 909834881834975288) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13355901063) (lf 109955995140131) (lf 1098997064119681112) (lf 13355901063)) (node (lf 33539064487979) (lf 16912449582) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 6980100104) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 108856349229064) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 13422362640) (lf 14161436819) (lf 14161436819)) (node (lf 113812943986823) (lf 1008906378532094006) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449944167) (lf 122605479493652) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 118753161871372) (lf 3309863) (lf 3309863))) (node (node (lf 14698127515) (lf 10201071640) (lf 14698127515) (lf 14698127515)) (node (lf 120960038027460) (lf 1117012562409111616) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 111057050353720) (lf 16577896691) (lf 16577896691)) (node (lf 3490135) (lf 108856349261862) (lf 3490135) (lf 3490135))) (node (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 9076798002144061571222) (lf 123159664394326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615731) (lf 1098989367538212938) (lf 8389615731) (lf 8389615731)) (node (lf 3539325) (lf 118754504278072) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2885804043) (lf 14631329882) (lf 2885804043) (lf 2885804043)) (node (lf 33539064504349) (lf 963872580610506804) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520860) (lf 97862910623756) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 134148203708424) (lf 3219847) (lf 3219847))) (node (node (lf 10470228117) (lf 1135043453861691408) (lf 10470228117) (lf 10470228117)) (node (lf 48933166964745) (lf 900822184887844922) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 122610042732582) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 1098989367538040844) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663781805736280084) (lf 113259898847256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15101190349) (lf 8043708267617806041160) (lf 15101190349) (lf 15101190349)) (node (lf 112434676557187077582389300) (lf 6979838012) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3408225) (lf 7248216106) (lf 3408225) (lf 3408225))) (node (node (lf 63225878437907) (lf 9298059818845317169180) (lf 63225878437907) (lf 63225878437907)) (node (lf 12691900407449987383320) (lf 1008923971792142422) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16846119099) (lf 122610042863704) (lf 16846119099) (lf 16846119099)) (node (lf 1597456) (lf 909835981346619452) (lf 1597456) (lf 1597456)))) (node (node (node (lf 1140973579) (lf 900803493189845008) (lf 1140973579) (lf 1140973579)) (node (lf 96718788228421268288241696) (lf 963880277192015924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450695200) (lf 12818645004) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 134148204068872) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 1116976278525034520) (lf 14429642887) (lf 14429642887)) (node (lf 99739700883462732043010058) (lf 12483166266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429734148749317144652) (lf 122609103093802) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3547567) (lf 81370840236052) (lf 3547567) (lf 3547567))) (node (node (lf 778255) (lf 9150593950447406153752) (lf 778255) (lf 778255)) (node (lf 12470512453668770955282) (lf 9298276015816687157320) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 1004423676336767044) (lf 16712130803) (lf 16712130803)) (node (lf 3342697) (lf 882803390479368242) (lf 3342697) (lf 3342697))) (node (node (lf 33538930286613) (lf 136349911810076) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 122610042732607) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 134155384815720) (lf 139105067245789) (lf 139105067245789)) (node (lf 878301993364799516) (lf 1098999263142838332) (lf 878301993364799516) (lf 878301993364799516)))))) (node (node (node (node (node (lf 155653) (lf 918841536836894748) (lf 891820485338775620) (lf 155653)) (node (lf 93091568025198314593337364) (lf 9150593952646429409308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072694859) (lf 105013292728328) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468946140) (lf 3758194696) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5301723147) (lf 1134990677302771728) (lf 5301723147) (lf 5301723147)) (node (lf 581699) (lf 927853678659469364) (lf 581699) (lf 581699)) (node (lf 17248821465) (lf 134153237331980) (lf 17248821465) (lf 17248821465)) (node (lf 3375377) (lf 81371108376588) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 900803493190074392) (lf 31337759285257) (lf 31337759285257)) (node (lf 129206509478091) (lf 1135009369001164858) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211051) (lf 122610311200810) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 972858889278554132) (lf 3293509) (lf 3293509))) (node (node (lf 1564833) (lf 85765397004316) (lf 1564833) (lf 1564833)) (node (lf 133605361344659) (lf 117661435084876) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 122608700719172) (lf 16577880247) (lf 16577880247)) (node (lf 3309933) (lf 1098976173398786098) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630618117) (lf 112155286732835) (lf 972886378143219782) (lf 4630618117)) (node (lf 66524279136309) (lf 136347495432238) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 111057050353672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 4026843144) (lf 2105567) (lf 2105567))) (node (node (lf 5570224147) (lf 900819985864507408) (lf 5570224147) (lf 5570224147)) (node (lf 1630279) (lf 1135024762163740724) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 108856349229068) (lf 3490077) (lf 3490077))) (node (node (lf 1946378259) (lf 819738702581776408) (lf 1946378259) (lf 1946378259)) (node (lf 59929625469003) (lf 1117005965339246656) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706664) (lf 122607492726834) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3457359) (lf 3758440486) (lf 3457359) (lf 3457359))) (node (node (lf 4362346521) (lf 6863008536317934354460) (lf 4362346521) (lf 4362346521)) (node (lf 103367511432038389123694614) (lf 123159127523406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950812216) (lf 1098987168514957382) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3375481) (lf 1098986069003108408) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40133315338245) (lf 138546787123235) (lf 40133315338245) (lf 40133315338245)) (node (lf 94902964506261946789871642) (lf 12214255668) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218715) (lf 134153237331976) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034753) (lf 6979780616) (lf 8658034753) (lf 8658034753))) (node (node (lf 29138736029701) (lf 981897974504865808) (lf 29138736029701) (lf 29138736029701)) (node (lf 127007486173319) (lf 9150485880549023481910) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 122607492284454) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 909834881834975244) (lf 3260715) (lf 3260715))) (node (node (lf 14698373275) (lf 1116976278525181976) (lf 14698373275) (lf 14698373275)) (node (lf 12322848423038629232654) (lf 136347495825472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880243) (lf 122610042732600) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 7248248870) (lf 3359067) (lf 3359067))) (node (node (lf 10847144912192639614982) (lf 1008892084880932892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 66526963769431) (lf 14630649946) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332411) (lf 990907373118521426) (lf 8255332411) (lf 8255332411)) (node (lf 3506559) (lf 7248609336) (lf 3506559) (lf 3506559)))) (node (node (node (lf 111061010333835) (lf 16643981347) (lf 111061010333835) (lf 111061010333835)) (node (lf 68723839311901) (lf 112155286831156) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 6375833612) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 107759119400968) (lf 3318163) (lf 3318163))) (node (node (lf 5838675991) (lf 7526974227183351070744) (lf 5838675991) (lf 5838675991)) (node (lf 57730333745161) (lf 102262098100282) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960523) (lf 14966161446) (lf 7449960523) (lf 7449960523)) (node (lf 3440955) (lf 134148204101644) (lf 3440955) (lf 3440955))) (node (node (lf 990879889489084564) (lf 123155503644696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15034073292) (lf 13422690376) (lf 15034073292) (lf 15034073292)) (node (lf 138555110105330) (lf 134155384815676) (lf 138555110105330) (lf 138555110105330)) (node (lf 3539297) (lf 972875381952938034) (lf 3539297) (lf 3539297))) (node (node (lf 102266796662930) (lf 9298077833243826683932) (lf 102266796662930) (lf 102266796662930)) (node (lf 119311441666201) (lf 9150593986731289870426) (lf 119311441666201) (lf 119311441666201)) (node (lf 68727732019293) (lf 1099000919121363032) (lf 68727732019293) (lf 68727732019293)) (node (lf 107212584681496) (lf 945866977925742652) (lf 107212584681496) (lf 107212584681496))))) (node (node (node (node (lf 155655) (lf 963877533110681628) (lf 909834883848290372) (lf 155655)) (node (lf 65424767508519) (lf 9298275991627431346204) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 14965587976) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 111055640559624) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 10469212176) (lf 13892706439) (lf 13892706439)) (node (lf 1630403) (lf 1135019264605519924) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 81370236108820) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 107756703236108) (lf 3522833) (lf 3522833))) (node (node (lf 84628054144109948558278664) (lf 963853888912785432) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 129207314800843) (lf 963880277192015936) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 14966161450) (lf 7449960527) (lf 7449960527)) (node (lf 3227975) (lf 7305793440084505690132) (lf 3227975) (lf 3227975))) (node (node (lf 1564827) (lf 1134992876326207516) (lf 1564827) (lf 1564827)) (node (lf 1089990970752647314) (lf 136353133035596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 909835982755938374) (lf 2039929) (lf 2039929)) (node (lf 3408241) (lf 115454224334904) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617319431) (lf 1597492) (lf 945866979670638666) (lf 2617319431)) (node (lf 35737953542169) (lf 13825065006) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555816989) (lf 122609640030216) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 97860561813512) (lf 2056415) (lf 2056415))) (node (node (lf 10403094675) (lf 1135009369000722448) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821735768226848834) (lf 138546787516468) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 1004421474092253204) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 6979780620) (lf 3440927) (lf 3440927))) (node (node (lf 3959644179) (lf 7527109335172172431384) (lf 3959644179) (lf 3959644179)) (node (lf 51132458639373) (lf 15033172032) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 1099000916571226162) (lf 7852679219) (lf 7852679219)) (node (lf 3195219) (lf 1098976173398310950) (lf 3195219) (lf 3195219))) (node (node (lf 6510092321) (lf 9297978754052024352796) (lf 6510092321) (lf 6510092321)) (node (lf 119311441649815) (lf 8043744299713359953998) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 1004421477716131914) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3539321) (lf 1098987168514752568) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205143286557491204) (lf 13691805772) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 104466155454618) (lf 1116992771199516724) (lf 104466155454618) (lf 104466155454618)) (node (lf 139103053766813) (lf 122605478772748) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 108856349261832) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182836929063844724740) (lf 917520) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8486466154191170060422) (lf 119858981978166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 12818284582) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 107759387836428) (lf 3457327) (lf 3457327))) (node (node (lf 51129505521677) (lf 8265042148516679974936) (lf 51129505521677) (lf 51129505521677)) (node (lf 16040714443) (lf 112163608428616) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 14966161464) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539291) (lf 1098976173398310954) (lf 3539291) (lf 3539291))) (node (node (lf 11142328850567594852366) (lf 7527172387765978988572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 136354475212896) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 115455969452114) (lf 16980599027) (lf 16980599027)) (node (lf 107214597963811) (lf 909834881834975292) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 42332338626565) (lf 1008926176385433690) (lf 42332338626565) (lf 42332338626565)) (node (lf 516155) (lf 123151745286196) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 111057050353676) (lf 1827035) (lf 1827035)) (node (lf 3383707) (lf 108858631045128) (lf 3383707) (lf 3383707))) (node (node (lf 10268893331) (lf 8264843990133075312664) (lf 10268893331) (lf 10268893331)) (node (lf 14564270277) (lf 9298059835337991585850) (lf 14564270277) (lf 14564270277)) (node (lf 16846250187) (lf 6375800874) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 801722101290909716) (lf 3350935) (lf 3350935))) (node (node (lf 120957017759892) (lf 8265105198911463276568) (lf 120957017759892) (lf 120957017759892)) (node (lf 63228026216531) (lf 8265105225299742343240) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 1004413780731969604) (lf 8121147507) (lf 8121147507)) (node (lf 3260771) (lf 882803388063383602) (lf 3260771) (lf 3260771))) (node (node (lf 1089973376620322962) (lf 8265069172313467502620) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136904298930329) (lf 1135043453861691504) (lf 136904298930329) (lf 136904298930329)) (node (lf 68727329366077) (lf 122610311331932) (lf 68727329366077) (lf 68727329366077)) (node (lf 10200834072) (lf 115455700910140) (lf 10200834072) (lf 10200834072))))) (node (node (node (node (lf 1138823) (lf 13086654510) (lf 972885278900027460) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 113254932578350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 12818251784) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 81367618715656) (lf 1007727) (lf 1007727))) (node (node (lf 1224988445433233416) (lf 1134992876326060048) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11953940561512800755778) (lf 113257214492724) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 843843) (lf 122605479067668) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 107756703268876) (lf 3326229) (lf 3326229))) (node (node (lf 119307817394325) (lf 1116976278525083672) (lf 119307817394325) (lf 119307817394325)) (node (lf 8043708269824413548682) (lf 1117002666804314176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407344877774) (lf 122607492366386) (lf 131407344877774) (lf 131407344877774)) (node (lf 3162443) (lf 9002893894868871446548) (lf 3162443) (lf 3162443))) (node (node (lf 1826967) (lf 900805692213329948) (lf 1826967) (lf 1826967)) (node (lf 65426915254355) (lf 963882477960216652) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621122665) (lf 972886377539240006) (lf 70926621122665) (lf 70926621122665)) (node (lf 3506545) (lf 7248248888) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 1098989367538319434) (lf 4764917767)) (node (lf 11511056563710617616408) (lf 15033172014) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725987057741) (lf 120952655151112) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 1098976173398310920) (lf 2023615) (lf 2023615))) (node (node (lf 14161207443) (lf 136347495432208) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768159698950) (lf 918834384642506806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 81370840555540) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 108856349261836) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 900803493190172696) (lf 10537361555) (lf 10537361555)) (node (lf 14832738507) (lf 1008923970718318656) (lf 14832738507) (lf 14832738507)) (node (lf 8255332403) (lf 107758515421240) (lf 8255332403) (lf 8255332403)) (node (lf 3408215) (lf 7248216102) (lf 3408215) (lf 3408215))) (node (node (lf 123156108116120) (lf 8264979100320919928860) (lf 123156108116120) (lf 123156108116120)) (node (lf 135804116066455) (lf 9298140911126400680014) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200477912) (lf 122609103339594) (lf 140754200477912) (lf 140754200477912)) (node (lf 3416479) (lf 1098993765584617528) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812045835) (lf 14362001475) (lf 1812045835) (lf 1812045835)) (node (lf 35738222026805) (lf 918836583665713204) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053652125) (lf 12818137100) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 120952453562376) (lf 3162371) (lf 3162371))) (node (node (lf 85772108734610) (lf 1117010363385823248) (lf 85772108734610) (lf 85772108734610)) (node (lf 57729259987013) (lf 138550679928886) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 122608834625574) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227955) (lf 990902974870536204) (lf 3227955) (lf 3227955))) (node (node (lf 51131384569869) (lf 8265060162915189489688) (lf 51131384569869) (lf 51131384569869)) (node (lf 16040714383) (lf 9298077857433082495048) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867061) (lf 122608700391484) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342685) (lf 118753161838634) (lf 3342685) (lf 3342685))) (node (node (lf 32439150206995) (lf 8043681221830785957916) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526426767385) (lf 138555109113976) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846315739) (lf 1004423677678944344) (lf 16846315739) (lf 16846315739)) (node (lf 107212852920336) (lf 107759119401020) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 9887797112474236461066) (lf 702645106632753168) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1564855) (lf 918844280247222324) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695256) (lf 122610042732556) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3260681) (lf 118754504278024) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 83566373748760) (lf 12282159251) (lf 12282159251)) (node (lf 58829979639883) (lf 8265069188806141919290) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 107758515421226) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 882786895388934164) (lf 3473729) (lf 3473729))) (node (node (lf 221199) (lf 8265123213309972791320) (lf 221199) (lf 221199)) (node (lf 12470512453668972421186) (lf 9150593976835685220424) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896951) (lf 972885278027612228) (lf 7986896951) (lf 7986896951)) (node (lf 3211625) (lf 7305793456577180106802) (lf 3211625) (lf 3211625))) (node (node (lf 33538661834773) (lf 119857237147676) (lf 33538661834773) (lf 33538661834773)) (node (lf 1117015867454570648) (lf 122608834625599) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 114852675792889672658419772) (lf 14966161512) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 1116976278524944408) (lf 1098997064119550012) (lf 1116976278524944408) (lf 1116976278524944408))))) (node (node (node (node (lf 872488965) (lf 119859854393390) (lf 107759388131396) (lf 872488965)) (node (lf 1107989974220161174) (lf 12214255662) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675210) (lf 107758515421192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 990873288056143880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 109955995041808) (lf 1204243) (lf 1204243)) (node (lf 11953940561512599404548) (lf 15033172020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 876579) (lf 891794096455729172) (lf 876579) (lf 876579)) (node (lf 3522841) (lf 97860293378060) (lf 3522841) (lf 3522841))) (node (node (lf 118757524684948) (lf 7527091320773662916632) (lf 118757524684948) (lf 118757524684948)) (node (lf 1679437) (lf 1117004865827602496) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 891810589130145842) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293515) (lf 9002983966861419020308) (lf 3293515) (lf 3293515))) (node (node (lf 2214830097) (lf 963856087936040988) (lf 2214830097) (lf 2214830097)) (node (lf 103367511432038939215151174) (lf 9150593979034708475980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926621024313) (lf 108858631249990) (lf 70926621024313) (lf 70926621024313)) (node (lf 3277173) (lf 972885277557686328) (lf 3277173) (lf 3277173)))) (node (node (node (lf 108861718642823) (lf 109955995164736) (lf 1098999263142936668) (lf 108861718642823)) (node (lf 33539064422427) (lf 837769590141796404) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492374438441861196) (lf 14966128648) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658067553) (lf 111055640920072) (lf 8658067553) (lf 8658067553))) (node (node (lf 1220629) (lf 963880277192015888) (lf 1220629) (lf 1220629)) (node (lf 127008023060679) (lf 100063074844726) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1099000914557960212) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 120952453562380) (lf 3326247) (lf 3326247))) (node (node (lf 12550627475) (lf 963853888912883736) (lf 12550627475) (lf 12550627475)) (node (lf 1695823) (lf 1135026961187029056) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 122609103093816) (lf 16846332147) (lf 16846332147)) (node (lf 3178841) (lf 115454224334886) (lf 3178841) (lf 3178841))) (node (node (lf 30239724199943) (lf 900805692213428252) (lf 30239724199943) (lf 30239724199943)) (node (lf 9076798002144061472918) (lf 14362214486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615723) (lf 1099000918181838922) (lf 8389615723) (lf 8389615723)) (node (lf 3359103) (lf 1098997064119550008) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2885902347) (lf 15033172003) (lf 2885902347) (lf 2885902347)) (node (lf 68723570860085) (lf 1008908577555300404) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763637916) (lf 122607492284428) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227907) (lf 891820483057057800) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 702645108243398680) (lf 1237015) (lf 1237015)) (node (lf 57729259986953) (lf 918836583665762362) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 120952655151142) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 118754504278028) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280076) (lf 8265069170114444247064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15101190345) (lf 8265069196502723313736) (lf 15101190345) (lf 15101190345)) (node (lf 13724918087124272316468) (lf 12818645052) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3440993) (lf 134148203675690) (lf 3440993) (lf 3440993))) (node (node (lf 92487031301390908245950482) (lf 112160655638556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709622509769) (lf 9150593984532266614870) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298289549712696230074) (lf 118760074477656) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 117660831105040) (lf 945864778902454332) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 1140973575) (lf 10200743952) (lf 1140973575) (lf 1140973575)) (node (lf 11806492703664705601568) (lf 981894675969933364) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12987084341976450662432) (lf 6980100108) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195149) (lf 81367618715660) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 1134990677302951960) (lf 14429905047) (lf 14429905047)) (node (lf 99740291179273090748661770) (lf 138550948364346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408012) (lf 115461539381290) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178821) (lf 81371108671508) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614215221262) (lf 9298167903037351002136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020456222074355730) (lf 113263388508236) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 107764958167108) (lf 16712130791) (lf 16712130791)) (node (lf 3178861) (lf 882803390747803698) (lf 3178861) (lf 3178861))) (node (node (lf 64325524332597) (lf 138548935098396) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 14966128703) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 134153237332076) (lf 141304224719069) (lf 141304224719069)) (node (lf 878304192388087836) (lf 7248609340) (lf 878304192388087836) (lf 878304192388087836)))))) (node (node (node (node (node (lf 286725) (lf 10469269532) (lf 891820485607211076) (lf 286725)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 81370235961352) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105000128732) (lf 4026630152) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5301723143) (lf 85765396856848) (lf 5301723143) (lf 5301723143)) (node (lf 614467) (lf 13690830900) (lf 614467) (lf 614467)) (node (lf 15101272225) (lf 134148203995148) (lf 15101272225) (lf 15101272225)) (node (lf 3440913) (lf 1098959680723648524) (lf 3440913) (lf 3440913))) (node (node (lf 48929945329673) (lf 918817891967991832) (lf 48929945329673) (lf 48929945329673)) (node (lf 113813212455051) (lf 9298276008120105762874) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211047) (lf 12818645034) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 81370840268820) (lf 3342661) (lf 3342661))) (node (node (lf 1826977) (lf 85766202310684) (lf 1826977) (lf 1826977)) (node (lf 1089990970954113218) (lf 119860458373196) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 1098986074036666436) (lf 16577781975) (lf 16577781975)) (node (lf 3342701) (lf 107756703416376) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630683653) (lf 112155286855732) (lf 972886378411655238) (lf 4630683653)) (node (lf 35737953558553) (lf 138546787123246) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 122609103093768) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 3758440456) (lf 2105535) (lf 2105535))) (node (node (lf 5570256915) (lf 12214255632) (lf 5570256915) (lf 5570256915)) (node (lf 47834058006599) (lf 119854284357684) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 1004418175557320724) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 111055640920076) (lf 3522845) (lf 3522845))) (node (node (lf 1946378251) (lf 9150404799263056248856) (lf 1946378251) (lf 1946378251)) (node (lf 51132458688525) (lf 1135020364117164096) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 105015306715186) (lf 1990771) (lf 1990771)) (node (lf 3490127) (lf 97860293378086) (lf 3490127) (lf 3490127))) (node (node (lf 6509830169) (lf 819740898383806492) (lf 6509830169) (lf 6509830169)) (node (lf 119311441748167) (lf 13825343566) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 945866978798223434) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3424633) (lf 972886377069330488) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852274697) (lf 138546787147840) (lf 40133852274697) (lf 40133852274697)) (node (lf 94905178124558541550665770) (lf 981884780365135924) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977949) (lf 134148203995144) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 7248216072) (lf 8657969249) (lf 8657969249))) (node (node (lf 83417800140907063963435012) (lf 14362001424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8486466157489772093634) (lf 112162400469046) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 12818251814) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 972885277557686284) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 1134990677303099416) (lf 1286173) (lf 1286173)) (node (lf 12322920488879339945998) (lf 138546787516480) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 120952655151160) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 134148203708454) (lf 3391835) (lf 3391835))) (node (node (lf 58827831894059) (lf 85769423683612) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332287348761) (lf 136354072559706) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255266907) (lf 1004423677276291154) (lf 8255266907) (lf 8255266907)) (node (lf 3539327) (lf 134148204068920) (lf 3539327) (lf 3539327)))) (node (node (node (lf 15944059559947) (lf 16644595832) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723570810909) (lf 113254932676660) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 14965768204) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 107759387836424) (lf 3326211) (lf 3326211))) (node (node (lf 3691175955) (lf 7600761203478323494936) (lf 3691175955) (lf 3691175955)) (node (lf 13490512069) (lf 1116994970222854202) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 134153237332006) (lf 8255266891) (lf 8255266891)) (node (lf 3506491) (lf 81367887298580) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489084564) (lf 10201464856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15034073288) (lf 136352864600136) (lf 15034073288) (lf 15034073288)) (node (lf 16645005554) (lf 891820491177246788) (lf 16645005554) (lf 16645005554)) (node (lf 3162467) (lf 97863514652722) (lf 3162467) (lf 3162467))) (node (node (lf 133053390700723) (lf 113260167282716) (lf 133053390700723) (lf 133053390700723)) (node (lf 136903762043033) (lf 1117015860944175200) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926889558109) (lf 120953259155548) (lf 70926889558109) (lf 70926889558109)) (node (lf 878304192119652376) (lf 111057654333500) (lf 878304192119652376) (lf 878304192119652376))))) (node (node (node (node (lf 155659) (lf 1008913529384468508) (lf 909834884116725828) (lf 155659)) (node (lf 65424767508503) (lf 4295393326) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 12818137096) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 120952453169160) (lf 1056879) (lf 1056879))) (node (node (lf 113259295359110) (lf 1008892084880637968) (lf 113259295359110) (lf 113259295359110)) (node (lf 1663171) (lf 13825065012) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 122605478920212) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 111055640772620) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107210772) (lf 981868287690702872) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 120410416439435) (lf 981894675969933376) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 134148203995178) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 7453367392674450538516) (lf 3260743) (lf 3260743))) (node (node (lf 1826971) (lf 819740897712701468) (lf 1826971) (lf 1826971)) (node (lf 8929206034056095482002) (lf 138552156323916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 1004413780866187334) (lf 66528440393833) (lf 66528440393833)) (node (lf 3441009) (lf 118753161871416) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4764803079) (lf 117660831105076) (lf 972888577434910794) (lf 4764803079)) (node (lf 66524816023605) (lf 1008919572671741998) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605901) (lf 118760074313736) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056383) (lf 882803388063301640) (lf 2056383) (lf 2056383))) (node (node (lf 12013707411) (lf 109955995140112) (lf 12013707411) (lf 12013707411)) (node (lf 98530627489893313900199942) (lf 102266795671606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 7248216076) (lf 3473695) (lf 3473695))) (node (node (lf 6107127827) (lf 102264782405656) (lf 6107127827) (lf 6107127827)) (node (lf 59928551661581) (lf 917568) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 12818284600) (lf 7986896979) (lf 7986896979)) (node (lf 3227987) (lf 4026990630) (lf 3227987) (lf 3227987))) (node (node (lf 10805813401) (lf 837755296893321244) (lf 10805813401) (lf 10805813401)) (node (lf 135804116164807) (lf 8265105228598277226574) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200477940) (lf 990902975072010314) (lf 140754200477940) (lf 140754200477940)) (node (lf 3187075) (lf 972888576092618808) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143287027277828) (lf 13825064995) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 137451705688242) (lf 1135007169977434164) (lf 137451705688242) (lf 137451705688242)) (node (lf 139103322218701) (lf 12818104332) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050849) (lf 111055640952840) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182836931262867980292) (lf 16643981328) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489704943750) (lf 123157516910646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 107764957872166) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 1098986069003108364) (lf 3506479) (lf 3506479))) (node (node (lf 33537050976269) (lf 9150485864056349065240) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893197967) (lf 7896125307828606435400) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 134155384815672) (lf 2007157) (lf 2007157)) (node (lf 3178845) (lf 4026990634) (lf 3178845) (lf 3178845))) (node (node (lf 11142328850567594819598) (lf 7600959364060951412764) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769417) (lf 138553498501216) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599019) (lf 122609640243282) (lf 16980599019) (lf 16980599019)) (node (lf 1597475) (lf 945863679390810172) (lf 1597475) (lf 1597475)))) (node (node (node (lf 42333143965709) (lf 123158389456992) (lf 42333143965709) (lf 42333143965709)) (node (lf 516151) (lf 7516717108) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 115455096930316) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 108858899480584) (lf 3178761) (lf 3178761))) (node (node (lf 10268893319) (lf 702645112269930520) (lf 10268893319) (lf 10268893319)) (node (lf 118760746303684) (lf 112162668904506) (lf 118760746303684) (lf 118760746303684)) (node (lf 137454927306954) (lf 14965735466) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375425) (lf 801722101559345172) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 963853890657894424) (lf 270351) (lf 270351)) (node (lf 50033618214931) (lf 963880278936961096) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 945863686705791044) (lf 8121147479) (lf 8121147479)) (node (lf 3309923) (lf 990889780730888242) (lf 3309923) (lf 3309923))) (node (node (lf 33538930286643) (lf 927827292662120476) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903761928345) (lf 122605479125012) (lf 136903761928345) (lf 136903761928345)) (node (lf 68727329235005) (lf 1099000919389798492) (lf 68727329235005) (lf 68727329235005)) (node (lf 13087473688) (lf 990910671452045372) (lf 13087473688) (lf 13087473688))))) (node (node (node (node (lf 1204359) (lf 107214597963822) (lf 9002983993249698086980) (lf 1204359)) (node (lf 93696104730989123407757334) (lf 426030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 14965735432) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 81367887151112) (lf 1007711) (lf 1007711))) (node (node (lf 1224996691971784716) (lf 376848) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11953832472922519257092) (lf 1135020364117164084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843811) (lf 882810540257738772) (lf 843811) (lf 843811)) (node (lf 3375385) (lf 108856349114380) (lf 3375385) (lf 3375385))) (node (node (lf 87971199107220) (lf 1134990677303001112) (lf 87971199107220) (lf 87971199107220)) (node (lf 8634004080183119200394) (lf 1135017065582231616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 882810542271004722) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195211) (lf 891794097059708948) (lf 3195211) (lf 3195211))) (node (node (lf 1826959) (lf 918820090991247388) (lf 1826959) (lf 1826959)) (node (lf 48934106587159) (lf 9150548943038434689100) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077785) (lf 1004421477447696454) (lf 66528306077785) (lf 66528306077785)) (node (lf 3539313) (lf 134148203708472) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4765048839) (lf 981891933365026870) (lf 990910672257384536) (lf 4765048839)) (node (lf 11511308765289750364184) (lf 917550) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332555702301) (lf 122610311200776) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445859000902036996286) (lf 4026990600) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013756563) (lf 138546787123216) (lf 12013756563) (lf 12013756563)) (node (lf 118211393167559) (lf 927841584031465526) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564549) (lf 122605479460884) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 111055640952844) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 918817891968090136) (lf 10537361547) (lf 10537361547)) (node (lf 121509793849541) (lf 1117010363385823296) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 122608700391480) (lf 7718199347) (lf 7718199347)) (node (lf 3424599) (lf 134148203675686) (lf 3424599) (lf 3424599))) (node (node (lf 319523) (lf 837755300114546716) (lf 319523) (lf 319523)) (node (lf 9076798002144061571270) (lf 9298276019115222040654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200461528) (lf 111057922941002) (lf 140754200461528) (lf 140754200461528)) (node (lf 3441021) (lf 990910671452045368) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2885787659) (lf 14362894422) (lf 2885787659) (lf 2885787659)) (node (lf 35738222026781) (lf 927843783054671924) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520908) (lf 6375686156) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3187075) (lf 6979813384) (lf 3187075) (lf 3187075))) (node (node (lf 10201768082) (lf 1117015860944044048) (lf 10201768082) (lf 10201768082)) (node (lf 40136939708425) (lf 8265123229802647207990) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 122609103093798) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326259) (lf 111057654333452) (lf 3326259) (lf 3326259))) (node (node (lf 85835946946058649289785356) (lf 9150503878454858579992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8781650092016033906830) (lf 113263120072776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300533) (lf 111057050353724) (lf 68727329300533) (lf 68727329300533)) (node (lf 3318163) (lf 120952453529642) (lf 3318163) (lf 3318163))) (node (node (lf 63225878454323) (lf 8265042150715703230492) (lf 63225878454323) (lf 63225878454323)) (node (lf 12691900407449987498056) (lf 8265123247394833252438) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250203) (lf 118760074444888) (lf 16846250203) (lf 16846250203)) (node (lf 13086654480) (lf 107759387836476) (lf 13086654480) (lf 13086654480)))) (node (node (node (lf 9887797112474035109892) (lf 83566373568528) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11806208975238779568160) (lf 927851479636181044) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12986944728738600517664) (lf 120952655151116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293449) (lf 1098997064119549960) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 83567179055128) (lf 14429642899) (lf 14429642899)) (node (lf 50033081278475) (lf 9298086856935755857978) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722662989) (lf 122608700391466) (lf 62129722662989) (lf 62129722662989)) (node (lf 3506497) (lf 972858889278521364) (lf 3506497) (lf 3506497))) (node (node (lf 778267) (lf 9298140881439586730008) (lf 778267) (lf 778267)) (node (lf 12470404365078690807826) (lf 9298167929425630068808) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798679) (lf 1004421477313478724) (lf 7986798679) (lf 7986798679)) (node (lf 3228009) (lf 7969876243231931924530) (lf 3228009) (lf 3228009))) (node (node (lf 64325524299827) (lf 123155772080156) (lf 64325524299827) (lf 64325524299827)) (node (lf 1117012018962432152) (lf 122609103093823) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852675792889672658288700) (lf 134153237332072) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 1116976278525206552) (lf 120953259130940) (lf 1116976278525206552) (lf 1116976278525206552))))) (node (node (node (node (lf 1409359877) (lf 107214597963828) (lf 1098986069003403332) (lf 1409359877)) (node (lf 135252682399894) (lf 12482723886) (lf 135252682399894) (lf 135252682399894)) (node (lf 8191345281055680184474) (lf 122608700391432) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 81370839941128) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 426000) (lf 1543675923) (lf 1543675923)) (node (lf 112163609419970) (lf 917556) (lf 112163609419970) (lf 112163609419970)) (node (lf 942115) (lf 1004411578487455764) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 1098976173398310924) (lf 3375389) (lf 3375389))) (node (node (lf 118757994471574) (lf 7600878297068635340824) (lf 118757994471574) (lf 118757994471574)) (node (lf 51132458688581) (lf 1135019264605519936) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171752) (lf 972882534818578482) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342667) (lf 9003001981259928535060) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 1008892084880834588) (lf 4362346525) (lf 4362346525)) (node (lf 103366625961301253300994070) (lf 9298167931624653324364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66527500640313) (lf 122608834904134) (lf 66527500640313) (lf 66527500640313)) (node (lf 3309941) (lf 990899676335603768) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13745036271623) (lf 524323) (lf 134148204101736) (lf 13745036271623)) (node (lf 67624059232299) (lf 100059853537332) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839366271999406604316) (lf 12818677768) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658067521) (lf 115454224302088) (lf 8658067521) (lf 8658067521))) (node (node (lf 29138736029715) (lf 109958679560208) (lf 29138736029715) (lf 29138736029715)) (node (lf 118210990497927) (lf 1116992771199598646) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 12818137126) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 6979813388) (lf 3162411) (lf 3162411))) (node (node (lf 14698111123) (lf 981868287690801176) (lf 14698111123) (lf 14698111123)) (node (lf 61028197556295) (lf 123152819290176) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 118753161895992) (lf 16443662547) (lf 16443662547)) (node (lf 3211609) (lf 118753161871398) (lf 3211609) (lf 3211609))) (node (node (lf 56628540203047) (lf 918820090991345692) (lf 56628540203047) (lf 56628540203047)) (node (lf 9076798001593970114710) (lf 136353804124246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 972892981051457618) (lf 8389615707) (lf 8389615707)) (node (lf 3383707) (lf 120953259130936) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5033517067) (lf 15033172035) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860061) (lf 102262098051124) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232406172) (lf 12818251788) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3260675) (lf 909834881834975240) (lf 3260675) (lf 3260675))) (node (node (lf 1677910035) (lf 6715317487938654404632) (lf 1677910035) (lf 1677910035)) (node (lf 57730333745221) (lf 927843783054721082) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255283307) (lf 122610311200806) (lf 8255283307) (lf 8255283307)) (node (lf 3178809) (lf 120953259130892) (lf 3178809) (lf 3178809))) (node (node (lf 121506572230805) (lf 9150512885654113337368) (lf 121506572230805) (lf 121506572230805)) (node (lf 15101173961) (lf 117661166649416) (lf 15101173961) (lf 15101173961)) (node (lf 13724936101522781798452) (lf 14966128700) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3473761) (lf 6979813418) (lf 3473761) (lf 3473761))) (node (node (lf 92487031319405306755432466) (lf 7896125283639350624284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 118754504335448) (lf 2072701) (lf 2072701)) (node (lf 119859854393360) (lf 972886377069330492) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 3154255887) (lf 963853888912556048) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705568800) (lf 1008916274136809524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15101305049) (lf 14966128652) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 81367887151116) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 819738698689445912) (lf 1253401) (lf 1253401)) (node (lf 99740291233316286277107722) (lf 9298122885732774887482) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788191944845590604) (lf 122609640030250) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195205) (lf 1098959680723943444) (lf 3195205) (lf 3195205))) (node (node (lf 1319067) (lf 1116976278525575192) (lf 1319067) (lf 1319067)) (node (lf 133605361377491) (lf 7896134317226884448332) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 107759119622212) (lf 16712130775) (lf 16712130775)) (node (lf 3195245) (lf 9002893911361545863218) (lf 3195245) (lf 3195245))) (node (node (lf 64325255864341) (lf 8265105201110486532124) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278171) (lf 12817891336) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606975708) (lf 134148204101727) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 85766202220572) (lf 134148204068924) (lf 85766202220572) (lf 85766202220572)))))))
set_option maxRecDepth 524288 in
private def p26362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43ba867c291219d1c76237871c9d1b09d474651038eba1a663d486988d571aac0be5101804e0a6a87fc0cf0d2a0a6a39dc7630e751b763d486dca1fb04e40b150fb8aba0a6c382879ea1f31a4c3cf50f783660fac08f429b85060a6a87ac2750b0203c410e50f388c6192c23c50438282410a878c5d1089a180a1c5c291071543be07990dea1db067c12b812902b543ae0d0876502b61a9e37d86a6a1b706b486d50e98ba6093a23ec46308f9439e237846b07e1387613a80f10431383e3ae87a78f521e9a701d0e71c1e054c0aa8e029c1f38740a78e0ea1cf385c70381511ca93b6e190832f1db5439631086290bfd438e1418027019a1a5414d438b8a960e2a870c13702c5437e2378587057a0ef21c5c0bb07154376177834b059d436e231864b08f2422413e50d988d60fac0d9864f091109461398250a1af05fc0c481168d931bb436442a3866e0a8a86ac187032a045a869c0b107194346237846b07e9433e236846f070d07760dd81dca19b06bc08b50cb852202c41c550c98ba60942863c4e303723a62862c2910715430e25f802f09ae4306026904d8ef219de3ab86768a6301fc0e744c3898614c410984a1038a19a43b8425384e6094a812c2730ba6094a809c13902d14006229845506d13b8625884d69db306e402b81ca9d9b3b3480982dd20013b5682682ee9d9b0b8c16b90249d930f545b64a4d879a0f1c1e58b74864b29341928ec906423b82192ca4d064a0c7c7664ec585c612c414d4325864a2932538c34d0635293676c8ed506563b1247fc92711fe245451f823314992456113822b14e123fe493891511fe08a448150bf8c52187c2da50bd81e60eea80dc3270646406a85dc025053942e60bf8189023142de139853d0a82093a02fc1b900be072a14ec4b50539195e19784b509c60a0c0dc8057004a195a382c7570e091b2e0bf86c38312047a349c7570d251a5638386898dda1a522eec4a3094a17722bac1ab0c8e118c285827100fe08e43ac875f0f7e1e4c35486cb0f7a1a243c890b5039e025c04c85210a4613040168057003a138c25681cb0d8e1b0c3ab87a30cc61dac35c801309420714073857502fa187409185b904a542d6285827100fe07323c6c7b30f6a1e32859c63f04f542c6231864708f53a6e2598e9aa15f425432686368da70a34238846f059d04863d786d2823b04740c08120a15b02ec1c7421584de0852855c6710dfd42a61e38952a10f09ac84350a780420a62852c13b026e0c52851c46f20a2006c09a8198a1431bbc84fc7bf0d954276231847b02b2426e3ad90998f6a1a8284bc0f3023d42562e785cd0955424e0ba8096a12317442268604a11f04ac205508d889a181a845c463035a421c23d90898dee1d863b18760a10f06b413f50858b9604cc12450838a9602ec0f4416d8a7612ac2be856682d705ac0bf816c9d33128474c84fea0fb07e405080cea0e7131401b82b28ce31ec433845b7805e03fc02645b38b6e18842d9506d8bd60cc427f505d8e121bf274dc5ed09fd3a663be87af0ecd3a5e141829c9d230a6427f8e8f8e021e063d187808d7f17b42af465783961afc32b86fd05393a362c580fd04391c5638a87af0df90a5614182949d1312dc013829c8e3b162c07e83ba8e2306840be84790d521efc3ac46918f121a4235ec40b02fa1d1c3da86aa8d6f169c280c69b0ec61eaa27ec5d108411236280848d09f91ad6270832509fd001e05680ab03310006040807f0002001a304c4d7001341f435a4007803a182435b831d0012001c00183331db23a6c274906c8d6f41ec304c021003a3b3214fc28b053d181e303861f0c1119a633486bc8ccb1aec32dc7570e210a861459072800301fc02280811d223a3438e801d00023a3c7444001803a000435b86bb0cb6199436087111d2e0a8238ec31d003a00240018e9909c63a5c36386650e3a0bf482e506989fe41a435f50818c3a148c3de87bf0f153a563d787149d2341ec74647098cae1c22150ce9105413a36010801d1d2a3a5c360865b0d6e3b2c7468001800e000426081c2a0ff1c2483ec7af0ee541ee14582a2a0f31ebc35f50778032036283ac70b0e2d41ce176829e9d2f001c00184e303911cc607981988cc319843984e918012000425f82b09d1f0a2c004800700063a4427181c905461b1c18e83330cca3a3c38e82fc8eeb196c3ba470b8cb61c2a150c28b1d2e0b9c15050718e321e8c3974e99803a3a62837c28b054141b60e482fd20c61b1a835c4ff0e2a41a63d7877ca0cf1ec435b5065815e0362831c6650e39418614582eb0541417e3d786b4a0bb0ccc76b46df8d6a1ebc36f46d58daa416e3d186c2a0b3130426b50578162036282ac75f20a71e4c344505181ee03ec00d504f81f203d400d40ed81de03b400d4abf8ba204ec210466d80fe026213ec26b04f919ae285864708ca01fc0d5847b0eb21d7c336866b0e8a1a243c8840b012e0ca42904927924e2afc118822512312afe4938abf04462512493c22f044208b4493504d859a0d64167504b815e15040f45049830206240b44b9792ae2e741e38b96a08f06bc7d8c0f1023d3e6e8238fb1065e3e6a823c32906463e8a822c32f1f993fe60c1818b02d13af675e8ec1065a3fe275ec32f06563af2735c2d505c60b7c73550438c4e187c129429785060a5a820c1ad04f5) (q (ReplayFast.packedGroup 6 0x42128e3c1d30491471605781e4a38703f41de51c181e60ef2859d0b30bed46fe148828f083d46f62bc8214a37707cc842430b8616050c2115169a2d21c8a8dcc6ad0e5146de8858098a36b00b4260906c8d4310e435051b381e63a428d8c7750ed145fe1a48347097e45fc17f51af825a09228d6c6830e0d46ae0e5802d2353198c363514f8182453a8d3c7190cb9469626b91a38eea1bfa8d0c62f0c0917662ec8252a2631744898519f8276111c0b4519d894e159a8cdc27d02ba466635286f6a32f020404b501b89f2406a09ac135026e006a8cac0e30221464e3c58520a32304e4812466b8266172c335518f8c4218a4302518d8d061e1a8c5c721068d46262c18636a30f0bcc8c2c50f068d15162a28636a307143c0e651818dee1d8423e517fa0c61ac28bec02500ed45ee2e884450c09406e03f850b203544e61329138a2f301fc04b5177887218f423d515384ca454a8bac1290b82092a398c46f0e6145ce31f917184fa17e48b7c79d0de145b6069801aa2d71c9c3b8476f8ede45a639b83a2a2cf0f8484b5165808e026233ec07709ae1dd433e5163835a448a889d1130a4145862859140a2bf1dd43bf51418c9245028aec6990d0d456e0ba9142a2b3064408b5157836612228aad04f043d454e0cf8439224545462ed8424a29f04940ad514d8af203ac1d1514b81e208728a4c2f1223f142488f514781020d2416e8522a28b01fc8a1c27d2252025a8a0d12d222a148289fc7450d3d1a9e35387baa21305748848096a27b04cc205513b81e2087a849d09302b944e631f827c868714241a151378276108a89ac509068d44ce2df840aa2630c0c211512f860e0192292c1450bb6108a28fc5250c1e147a896c19f2257192413e51298d161bda893c64b04f944963b086cea247192c13e9121a11211ea88fc081068d44768298098a2371e44291509b82ba426c23d51198ba2108a88bc509054e0d2288ac6f90f2d444e887847c8d371a6c37b511188f6443e3b08794a21b3b1404c510b8e421a12884d0530d4543763308702a18716fc20450bb8322047a859c79d0eb5429e882909da0aa0262847c7050d61422e3b68758a0fb199c3ac506d8cc61ac2820c17d0ee1406e04b85211d8b1a343cb4e91856e0ef2538c0810131245605d854b03d51f1e00b80d88aeb09cc2ba47c5851e43723e1c28f14e11c4623187108f830a0c748466b885219aa261c1b709851efe16e90c28f7b068484e47b5896641b23d9c26b21151ec6194901a8f5f0cbc85d47a980423b12151c28f054514c613885308f47088c48a479384d642ca14ec28305391d8e14190a68eaf1194847474b804e41f213fc26b04fd073613881cc839706e40e541c983720722180c287060119b60d4866c88f7118c23d42ad850a0ab2159c2850565085e1378216838b06dc0e241c3836e070a0e7c271039d0bf614382fc848f09b412341df8376077a37dc26b208109ee135827a84f309ac13c427784d609da14cc28305310de61448378855f0a1415742b1850a0ac215ac28505690dd6144837486fb0a241be437785120dda205c46508150d1e23483468d5b1bec35646f98df61be2374c6fb0dd11b4637d86d08d3b1bec34e468d8df61a320bec76302f91a963b186a48e4f1d8c39346ed8ec61d2a345c7630d151a6e3b1869a80271bb400946838dda1a0a33cc6ed0cf11b5e37686d68cc71d5c33146818eae1a023c8c7930f211c963c987248d9b1e4c36646d98f521b6239bc7a90e6d1e763da87b28e8f1ed43a3476d8f7e1db2333c7bf0ccd1d163df87448e671efc39947218f7e1c82371c7bf0dc51b6e3df86da8f131e243ce47538f121d4a3a1c7890e851bae3c486ea8dc31e2437047518f461d4238cc7a30e3119fe3d1867e8e7f1ec439f47678f5e1d9a32ac7af0ca91cae3d7872a8c3b1f0c30e47998f8e18723b8c7c50c391dbe3e0861c8edb1ef430e45398f3214e2250c76d09411dae3b584a08ed31da425047678ece1282359c77109411ac63b784a082fb1ac40be46af8d5e05f2356c6b302f91aa6356817c8ccf1aa40be40138cce004a331c6630025197e32f80128cbb197400946598cb2004a32ac65500251a860d0846308f61d6c3da86a10252056c3d985c10bee1d643df86e303f20922883c34b063509161368244849309b4124424b84da092a204c46508110e76233839c8743119c1d043a588ce0e921cfc467073d0e8e23383a2868b11a41a2434388d20d0a1a4c46906910bee14382fa85ff0a1c17f42f9850e0be21bdc28906f511e6231847888eb118c23a447788c611da879c1ad21e543a613990e889fb11b427e50bd88de42f2864c2732191434e14890d2a20b06ac85850878c96421a02fc4e900bd429614790a4a15b152c8564e8985063a22842c26d210941ce1429072957f113455f435788e20d5a20ec46d08390c6e147831a862b0a3c18a4313851e0c4a10dc2750435087e13a821e870f0a441c3424f84e6093a126c27304990e3e148838e87130a441c442cd851a0b321dfc46f077d0ef623783bc877711bc1dd421984ea086210ec27504390b3e14682ce85970a3416542c7851a0b1a164c28d05910c5e147831686330a3c18c438d85220e321dbc46f076d0ee623783b8891311ac244442588da1092210c46d0841107e236841e884711b421150ef87ca) (ReplayFast.packedGroup 6 0x192c2df842b04c6488c8b785f6a58311bc23692b8a57f02bc06a52bd8b5e434295dc53f219d4ae60588388a56f0a44856519b8c9e114c8ff515b887601bc0ce863b04ca456c8cd52b593fa4ace21589f4a563176c0a28252a55f122c14d51718c7e16fc8b845358a6a17040ef4b7191d62dc447652ada346135246bc2df096249e246ac8d711a94aae01b81c2a4fb0164193927c8dab077c36a923ea553174420e52a787fa2e1a952c95307a62e22951c0ff07e901ce02c832900e54a8614480a700aa195294fc45708be04ec212529d87f215fc1f9529b898200b40e1528f80b213849475299897e0b7401782b0a52f11fc5c4529589824752949c4bf05ba135a948d0670cb14a3e19482fca51b13e45b2528b865e0a628fac58b23e90c5e00a8316a0d70164270832920d60bf2944c14104994a1e29f9285881a434a6bec3d5140933f6325847a99e7067c8cd4cf18412352a640c0a90a6e0dea624c32109c213fa530c107009920c600781de8f5b1be43d6479f8c8a16943d686f904fd1e6e322827e806306dc02d803100251afe33487068d271954347455b99c632149418ce3190209d413981e703ca317c6248527013a35f4605862f0c4e18042ad8cf319fa1a4c678455b83fe138c2ad85ed18c5156e52981b704ea286c5398a4f106206fc11487670f36156a349c02704e608042f686bf14c229cc3cf82570d254956082925499c709cc13a8ce2a50709cc13a91c4a4ab0b8c8714d7da4aa12bc25b8d7ca4ab09cc13a92550962338c6fb525583a2495235fc52b0d7d4a06016804ca4ff138c3da527d87fa0bfa93dc151199d43e616e92608d6b1e0435a84e121f149e62cf84d6a4ef0bb48375275897e135283ad07505f9359e60d82dd1acd490692092738d8e1a04667527182aa17c44ed526f847633ca936c05719e549ae010829b2156012a934c65b0d61499e01087070dfe19e43ba804d04563b82610c2d505c63082932c7250e711406280810e870f10341c35263867a0d92930c02f0099497e2538564a4bb009414c91ad199d496e00b80d6a4b31dd491c5257805e0414026525584e609d46c38ce31a2d494e02b8072a4a311fc1b4524f8e0a0a6a926c73b0ee146c68d884d6a497138c3b346938d26033a5cbc391172e0f141e68954a4930f4c5eb4c8b895e07e464552478cc21c3a5f2c3c717c9235e1e683d311a5235646a8883078e235a922c4af0b2e1efa921c469011205f28f6c70b0cb1322e2968c8aa1f301648f68076a0d3042c0264ce787262efa666c4bf0559331e02c8076998711fc1f94c8b8b2e1572627c68b0131302e139827503db02ec2a581ec819b033487c855c94a7294c605801d189d294e5298c8b199a330c0c98273030a06346058117198e0414481890104ae058c46e4cc384e609d410081f519ce330c671c54103cd32fe12b8a6094a7338c13a8273238a330c5298cbf19ce18bc1398627199a1804670c1f70bda08ec5304a53a486338c9228a53197e051c6278ccf80ae01da529c27504e647146618193030a036c8348cc71816047c1f78ce120de333c6668cbf05c608ec0f78a52a0d3338c922827504e64714661856b197e338c27185df189e338466684ad20d24902922c31d20f6333c1978c4ea487338c33d9079189e333413a8273238a330c65f9241847648fe2718ed8a47b0b8414d49919326264412c89a2a4770b7425f802f056548e616a84bf1dc148de1d390caa46b14dc0548378a46702c406b523182120332917ca41120a089c531522d86720a7a915c52d0ab948a629f90d2a44f41548fd52258a1614828fcc3cd23f1488e1318792a44309b42e0876ca43f487c531825914a5487e12e826315b51b6e12c80eb0af2074c11082150f261b6c377521d8c92450e0d49142a4371be43cc521987060efa2a2c5490a8917e62e085f8a42f11fc1b0521580de06740ae5213836603cc2448621077916862b783c90b41484632a868f0199483e0449184a2ef03cc08c50b3885616fc31e81a122ee099c85951cd835602048e6847ca41b0b7c770520b805a008402690ab052d482632891fea25344a413f5207825248162e08248a407113c3278604a40318f4215847aa3ff06c424451fd8c9647ee0d5847c842f15e40758216a3f303942b783a097c70f4c1e38be2a3df14242904ec988662f3a5eec22b01c615c410b4a4d879a2eea4b6ca4d12f625341e4896c949b29347648bdc92e347bc4b4494b92e2252a8fbc3d1079e23c24b8c3d112e147d607e83be96e310ac479494ba3ea2dc41e9894aa3eb0f141e3894e92e30f3c1e18970a06315bc2d2500b864a1ec4805832f206147ce1e98b96a05f02e405a81989dbb40bc76e8323202925664ac8435087223924acc959086e23ca8f8c3d116cd47be1e78948a3db10cc17f51eb834a098c31f822d04f547a613981390331479e09c8252a3cb04ec1848422a32b011c8ca512f811644ba8dec0eb2379478e8d28298a24f06b4893513d8b9644f28f0c139219122a611088a8a3bf15042b351dd835242d4324909f0dde09fa8edc19d0c7601bc80d51938eda464a849c19d0d161a9484951d9a0aa025a8ebc66106f541f623183c701ca41f423e51d5805a0712088c0470221474e061819b02b547460d09176a39f16fc2fc40f581ea08628e6c34723971c943af51c983a6))) (q (q (ReplayFast.packedGroup 6 0x2e5a17bc46b0d1e35240ca8633043e2b3c1118a9c855311b423882ab055219543b3805105ee136c18d8db4949b18cc3128bd908d611bc3478ddb149a16d45e64bd99bb61a3c312846f0c660f1c1e985b5177d2e5e34780ff08d611bc1f98b5f16c60f1c6ed474d8d1e03fc235846f05a24bdc1f98dda806300c43a692d31b011d36018874b863a41ea0efc33920f500c60188d810d1e03fc374874b1b6a00c46c0868f01fe1894235846f0c66376c2d6833303bd1d2e61e80311b021a3c07f874b1bd21ba43478ddb17b2041c1fe92f88dd311ac23786e88e9700c46c0868f01fe11ac2378339170a1ba45cb474988de11b41c490cf002e129436946e985da0fca018c0310d53009463f4133826634246fa865718fd157e70785a680631a3c07f846b08de00c42c690d11bb614d61e98a4c83bf2e5c8f98b92806337ec018852b096e3a5c38187890ab237d42f68d5e8297051c06d4031829637ec25b8e970e061e2437e81210e0e1a3c5fe846f08c211b46e58291215a349497f852d0d1212dc14181f90e9602842af855d033604ac29a81df03ba10cc204825f01c61d243a686dd0dd21ab45ee803122e9052e6fd84b71d2e1c0c3c487070d121bf409082830d1e2ff4237846d1d36372c14890ad1a4a06ec29692bd1bd24b0465b81f90e9602842ae819b0296077435484390abd1aa6235846f08c211b42388bd7176203ac8fc80850e6e1aa25ecc68f0c4a11ac237863308da376c2d6924917ca2f62924c46b08de11b492452bd9bf61c0c3c487070d1212dc95e85df25dd49261e69248a5df11bc2368291215a349423592c108b632dc0a3874aa57b37ec237846d052242b4692852d0d1e03fc23585590b1a2ee41fa93009d3737ec25b8e970dfa1cac295868f06ea03fc3128633257a4c02347ce9b1b6a37d4270868f1b020c849778de9261a372c1fe9313261e37ec295837b001e001417f871505394c3e9868dcb25de37a474d8db507fa1a3c6c08df526263204692930f196e4c4482553138642138439786610e321c0c17f800305394c460ca8633043d4c3e3478d8125de37a49868dcb1d3636d46fa832109c2009c14e86fd1d2a49f463f530da5de37a46fa8e9b1b6a1a3c6c0832108de11b414890ad1a4a4b0465b802701420a7438386890192054463f52ef88d611b4977845b028e1a3c6c08c7f004a3a6c6da80591bea0c8414e930b8e0e1a0c03b52efa5de31fa97cd2f9196d4bbe2ef868f1b02009474d8db51bea12d419092ee90ab13fc3c2870505391a3e316862508d611b442a868f0672180422b468f8d1e372c42a8dfb1bea3a6c6da862d0c4a11b46f485ff07fa4b462f58bc88d1f4b043478195030e41bc176811890ab4b4442a92771bb5215642a83931b3e4c26173906ea60f061c0c7846d017a05440b283fd13e94c161918e96a607116c0a38076a60311ac2368bc30c4a18cc6ed85ad078a2f1a97fd2c1196d4bf6253838e9d3711bc2368e9b1b9611c497e831b00320e2297ece9b1b96129c8674e9b9d3631fa978c46b08da27f45e4842d179d3a6e0c3818f1d3605a46fa8e9b1bd24bc46af92fb8be205544fe52f19d364b5e31686250c093a6e34792d71d3632da970c7850e0a1eba74dcdf50c5a063c6af825325c2342402b84e308d611b422b845b063a0cdc0a380d31b02009403b92410d0634943c381eb1d3615046fd52e19bea3424271846b08e2177c1518d81004a12d419792c50f814b5e6fa92e125ae3604976c33320f54b5e01180a305124b5c3d752e182a237a40a3846b08da11640a883351bd125ae2ef845a8d1f4bb46ed846b08de0fcc4b58db50d1e0bac6cf496ba5e20cd4970468f90aa1a3c6e5896b1b0231fc235846f25da376c1f982d125e20c746fa8059004a0a2425a84e105321bf43828e95251e0bfc154836d0fda1ac24b5d2f106724b82347cc7f08da433c253847108de0e2400c831b1b6a0a1c25280170da6367c9608cb70a7e37ec1c58d2503f206ec04e846b25c225ac2ef845b028e008c02c80c70d1e19540178c3ca5db0f0431286330b6a4bb297cd2c11b954bde1708c3ca5eb11ac2368456a5e70b9c14f496b92d64bc64a992d320f636024b5d2e112d632dc18e8df5066a0ce46da8c7f1b02008c25a92ef9d2e1c043c08c48810b0214043865492d725ac970845501b54bb642a846b08de0fd49768dda972f18942358633172d4bb64b483c512c92e5e6ed85ad172d4bae0a788e8a5d310ac49f52b788de11b495b52e788de11b423882c70592128c00a831a96e30cb474b4977815e035a4bacb7125ce25d421c8976a5cf10b4219897ca5cb11ac236896312ca10b447452e1a5c2242a971c5410ad14b8696e8d491abe07ec0f78cb7257e349296fc187031e05928c1c089230521560ca846f030e258496f88551b024b84150811ea5c30ce496fcde908de11b45dc846b177610b44f992dd830e063c0b4485590aa36d419a846f25a62e1242ac42708da11bc5dc846b177611c45d0885505e60bdc5de85091bea31fc3d780250e0e1a0c964864700e2068496dd10f08f54b662378bc0a5af1a54064473f8e7e1bfa96ac0a30a5641b2969cc7f065e37d2968d2bb1b954b3e33f8672a59b192428481a92597446c13f52c98c8e4414887d10f0a45446e88d86f4a58f11ac238804d258b0b441b352c3835a) (ReplayFast.packedGroup 6 0x171c5f784610a2e146437f87750dfa417c26b856d0ee21c9c1a480870112070a008c187031e058c0188059181200740a68c9b06460b8c25882990dfa3a5400882fe829b11ac236833908b1003e0188187031e1184154800f1962328c5f78165197a0a1c02c8327095e0ffc64d802516e21bf438386ff20be3a5433c86830eea0bdc1e085c7073a0bfc24e84e509ce323c604802d05c6053432a8ee1009a0714073858f0b3216542f3810e873b171c257802516e21c0c3c486fd0e120a1c5f7846f08c211b41fe8401194e0a448568c93037614b4274858f0b2a1d9c27282f50ee21cec301839d07420b5401a82b08c0711ac2378471175e10b44f445c78982323a274c52d0aba07cc64a42f7997a32c4018862508d618cc17b43ff997a00c4312846b0c6649dc17bccad0b5a165c35e8bcd085a27ea008c4e11975003e15482f7001e004430e86250c6616b4301401185ee0aa4007801125821874235846f08da0ffc3478de487ff00c4316862508da165c6e183fd0bfe4b446f040298d6a1a5c6f24011806236f401480110b3234f2014c6250c6618742d640118062004430e8dac80234b046d4801116ce0b94613401188de0b9c6738d8e801f0bdc15480310d524b04008828309620094196800f005236a46de852b1d2e1bf40528767037233ea052c4c119ad00a6196803109620a0c960846100b20ffc5fc8dd1014a0b8c3d480290dfa1c1c37f905f1d2a1a0c3ba82ff029a3364260802d252a070c90584d709aa15c428580e30b2a100a1ffc32d004a49f438a8e96814b4b04616400f85ee0aa4354801100624b04248800f1b52374427284e7185a0cb401284b11d2e1bfc3ba87070cf21bf438492c117f211ac230847105c60d9c1758d93005e0acc26b804d0b1e165492691f880530b8c25880290e49003e24c82f705521aa4008832d004a00c425884611d2e1bf438387090e561a0c2748bf71b7a309c17183ff06f6003c00680a5014e171c286814d0d3a1c96048926a8d3b46e41a3414d865a00940a6809300e1171e236847125321a745ad43ff85c62fdc196802509623a5c37f87750dfa417c24884610b8e0ffc66b802d252a070c90584d724d613542b8850b01c61654048809320811a761758d8e8bcf1a743cc44e98552138470082a905ee1aa4008803107fa13a423685e718220b8c5b045e785520bdc3548011065a009401884b11d2e1bfc3ba849105a2135c27080310bc716646a64011806235b46c580110b3234da25dc4c119a500466c592c11ae600c41e08059064e12bc1fe852b050e2fcc230874d06ea0dec00880e90e4a49f438d90630f121ac42ac84bb097a12fc2f185e70edd1d36397871905fe1c962708d848d7b11b45e344038806100482046a98c660aa431285ad05ee00c435486030d6b16642cb8d448d5300c46f286330c4a16b430186978b3e353a347cdd107fa2f0c1e28bb88c0718b4312846b08da2f1c5e6842b0c062f5217bc2a905ed0e6e1718c3685ef0bdc00e8c3685ef36c417b8059050e37bc0188ded06521a3c9608dc7095e11bc23682a11af630dc1718763170a2e1c425839b0df91a3e6f780310c4a18cc2d68dd50b2e2e3217bcdef2582371c295803108ee12bc6d88059050e1894237863308da0cec6f684e10c3a16b46ea8597177e2f1c432836f0d660bdc009461d8c4a18cc17685af21cd11de2608cde85530aa419d82aa87370dbc1b9c65505ef337c0168c36855711ac238836485534aec018862d0c4a11ac237846d20f641bc18e82d105da0b9c1548da91b5a36c46c7839317762ee4215860525b10aa695d82a90556373c6e18c2d1b2612b400e802f097e0bdc386837305650bde38c82f686e719cc3bb92c7079a135a17bc67f0d690aae02c846b08de1184236847107fa2f0c5d18859177223245e281ab0102142432382ab17ea368c6cb834909c20e5c1ca87290e4a49f4356861d0e36029c29991d685570a1c230839307362fec6f0847d095a13843ac87210eda14cc8bf42a980b20a1c95d846f1baa371c6f68c371b3612b4270801d005e12fc1c982b30e261c3432d871905fe214c3588373002504ce86a86e88263150402dc0af03d500ce66791ad053900c60188d8120f6357c0188d810c5a18940c3818f067237a463f81691bea181497d403180661aa40184033896a37d2018c0312576372c34780ff0066027405180d7196d00ce526874d05361bf417b8b971b3e00c423792bb1b960a24236847100662e8c42c8bb9010a0aac32a805b00ba342202dc46d08de2ee434781a717fa41f43238bc4806729343a6829b0dfa2e5c6cf803302661a3c17b81a7006235241e092bb1b962ff4230805b07fa0d0423b8759187a040c333405b8d1e069c395870900624aec6e5828917fa118468481b9010a016c1bc84930a4e14dc1598d25026214cc01a86bc826311bc213842b085a2f044f9919103d602bc96f405b85120db415440338d1e35240198cb7020a30f2019c47108de2e8434780e5149a0bdc5cb8d9f034e0f045fe8461017a016c019802f021a1a5c099866680b702f4347847108de2e84072884f149a1d3414d86fd05ee069c01883c12576372c1448bfd08c219540988be5021a1a5c333805b1a112f96238846f17421a3c0d3874d17fa49ac03d907d0c8e2e9a5ecc037098a0ac25cbc74d05d6)) (q (ReplayFast.packedGroup 6 0x61c0c7846d18a605940a88333181a046408388eb11ca10a4476450d803e495a17ac62508d611bc31982f486db06ec83642f5a1aa163a042c085095a3392042ccd505fa1d2466c8289181a02f4174930919a61ea437e87070dfe1a243ba808505ea435486842f5981a0b8c174858d1dc102161448497181a007c05e8bf1032a11ac237818708c211b42388cdb0232041c4b0896512b6258c3f680c906da0e5c04287670256068417a850d0d3912ee2c690d0892f028c050849719b2152c662449788de11b404e80a3071e336224ac0a324610ba62608c0d05d20f0426081950c4a061c3198cc9023e16d408585c685d30bf42608cc9017a435408284c105d233a466d85e909760b8c0108bf10916125424b846b08da11c495d90d119b21634051829b12ca256c4b186fd0e0e1bfc04286890cf21dd4064804d09b204ac216802b0c8e1c422f4c2fd017a04ca174c2e903fe0bf2174c2fd032a061c17480bd0236130466d8cc9021218cc31285b50b8f167c4b442e98982332424582e9256e303417e80bd21aa33642e386e90975171e051925485d3130425f8cc90bce171c66a84c1091612e42378471058e331460682d105d2028408290e30975179e05e82fc8b1f16bc1fa44e98cf21c4a23bc31f254d0cde1cd829485fb003c6268031032a18943198c61043e314c17e85af1912166417e8c89154207f463342fda096319c62e81ef041229120a6c1b9095a492a052c22d021e1a6c13d400f801e00c417e833708ee324425682a319360094197814d014a0a6223bc337001e324417e8cb108ee32f42c784e888ef00c417e8337001e3244658847709d34bb464d44778662138c2e384ad004a053427484768bc717ac5ea44e98f82149c2ef8568866f0bf400784e9066d165619787c10bbe0cd497a44db866a0d92052c4e300ae0cbc01280a48737468c7704337a5da00c425683370736341467b8283258233fc3d787030dfe1e243ba84db0a56156226dc03109b63b8491c82d125ce33e22acc5eb0ab1139e16f920d23460a621cdc1b9066e4bb401884ad08d611c4960839b09b616546b9828909ce1dcc96284d68b2b00c497692c10736136c25684770a4e16546e885370cae34b411c805a8b2b4b5c2b444db806211b423884b9098212fc67492d70ad2129c18d80150da6335223bc28309c606e426d439b89c606e4256839b0506163c23b8dc70a56136e84787ae8737138c0dc84ad1ae612ec26d8d7a866f4bb401884ad0b1a4b041cd833719ee35cc25d8d7b1b1606e427184db85120cc42f5852b1d310cde17884db066e34442cc8cee87374b5c2b54337865e00942ca83370735136e16882d505c64b9c611433789c6015c1978025095a11ac230846d08e21f0419b82990bd217942b686fd0e0e1c0483c86830f0248fc0e48ccf24a613ec1368433087201fc28b8bb122d646121cdcdef0736136a2cac32f004a4b042c78dc7073614ac19b458f85064b8493f44db89c6163425687c1066e177c1ffc5270ac90cde27181b9095a0a0c14c86fd0e021d9c3c084cd09f50bf60078031032a061c236847119760bf425884af1b0a380483d833720de4b5c2b4856b094e0c6c00c80d707de047a17ec031001e32ec9608dcf1a1a163c17e846d08e20ffc18984db20f6361401285950dfa0a6a2cac1b90b290ffe1ff831d0062003c65d92c11b9e34340dc858f05fa11b423885e30532361419b86030ee61de4340859509b6179a301c2fd0c5a189426b858d1a9a166470086050ad5178e37f87750e0e1a0c18e8cbb0b1e0bf4686846d08e2135c2c685e31c02159c25385e7999e0c6c0a390768b87006406a4595851241e43b38ed90a6e14ac11c8d2b026238022c7c2d125ce368c16e8c4289d30cd415544e789c641e43b3923f0a6e14ac11c8d1b0262362a272c433073b10e45e142fd89823392052c46b08da139a008c2e30ec5003e0528c27001e004417e84e100b2077c0528c1f065e139401884ad08d611b41ce84e78e0e1c04341878100ee13fc0a3896a814b003c00881df09ca0bf496080310c5a063c0528287065213a46b984e71aaa094c67b8d370262346c054853703de08ec36a44e7806212ec2568d8b0a5635542738cf689d300c4007801105fa0ca4270805909ca12b4235846d05c61d8c3e087070bbe1a0c98140a5895a02946b6832f05c61d8c38386ff0cf21dd469e8ee10b1a167c6d690d101fe4a0466b44e78bda431a272c01d004a12760ef8c1e85fb0bf41ffc01d18850bf66218db900620164143862d032a063c31982fd20be353410f8ce5252a0824695825323890bf624e8d4d19ca06dc17e809d015e198c69586bb07fd0bf633d866f093a11ac23880d901ae051c07f807705fa013224ec02d19c91006171926687ff082494a43fd898213521cec46b08e23a5c14d82fd863a0b441b042f786460b7c14c414b829601da154c1ad0c9609fc84490f28023003c651801103be326c012803109620c8c16a829919760164380878108d611b4154814708b6177c62442a99936009401884b105aa021e98582988023003c64f801119360ce49794011994632ec270800f1946004464781b70062171c191802509623a5c38282870d62170c043814d85c63022043cc8f036e171c191802509623a5c38282870d621bf474a805905fa1bfc3ba84d5191e) (ReplayFast.packedGroup 6 0x298a6c9cd93148934462348d109ce718e45a14e6b9f4e3ee416a8f9c9cc3096c5734adb84b62b6a3d2c56f0aaa48843d285a09c1f18ac31184530c093806322827a97c32714571825f168525be5f08e0112de25e2700c3d3079a2f6a4b7c3c512dd37ee26382ce9beb0c8c78949b7936e29bc572825b138d2cfe3218645167d37be6f782df05ca392a6f7cfd505c2395a6f4c267169137967f88fd105c6394a64acc9507960f545df4c95992a25a26f0c42d16c12d165a28a6e9bb7131c1634dd183ea3daa6e7cf971de607e47b04ce591c2099c4a34b3d99ca25a24b6c9cb085a2cf24a5c94b12d934f66a48d3c9377095413082631375372e119822f12092b161178ac49b7b12d46244c3d84c630f2506c26104c628324d2c26104aa26924dcc26104aa26e26dcc98504ca286a4dbc9b71342095c52f49b784c209544db498d84c2098c4c64a0b84c2098c5054db580720b2a66ac56f054e33541d14da983a646f24b0c3c512c12f065e08bcc9b4715544cd4d9f87a62cb26cbc5992071364e06189aa9b1f1c9c37b4c53845e314a6c5c4a5094e1452280c0e30ae214026c2c22d154136062b7921a9adb0bac1df458f87be1d22289c5130b1d359e881810c98433fa46108fd69abf3eec7ce832f1d513556311863107de16d26a6c3bb076e03ec1654d4985220a341db4d3da0a20ef2696c13b02c934960d088889a3711242114d1185e61a7266dc0eb19b534362aa890a8d4f16fc09585f70d4e056a684c5c1048d336e153857919b533fe36e821499f7192c0d28435224247aa280c5010b4933e600c8017011d33de07583a099df27e40618a9e99d343ac23d4ce78cb632c2672c0c313f5336e8b483488e4b038c39246718ce2196266cc64b22421bea66bc64708f933560bc8348991f3b346474cd3878e2ef2664cf9b1d5e3a8c1908ea6998b17c42f68fc28bc317843b64c5384c2314a660c321053932f60a2813d071903f607e821e99770f7c2da4cb79cf2407416b902a996313149554cada0663b8c191901c8f27067c1328792994f1d1c3784ca3993e39d473782d31ccd327e64f900705b6405264fc2d705c2409a350c63d0d412f865f3897f078e2f82451c8a3044a226a64dcbd1165e08a45684b45928608c45a24c958792258203cc64300f1324e22485fe97f3324c5e8404fa156013a35bc5710d6e2fe226ac02d18910026260929b00121352649c96707a62f2a648c55517a5323e7398e6b1cc125c65e08970991715c407190408d8f19dc363465b8d76196c8394c8986520d1a626c1ad189931fe15383a298cf02bc0f44c61800e035262ec2dd05c6401a629d0f321121bea626c64b23021bea2afd02f071d01e61e7855f08f901d603c800300e93126010804b188742ac3b14c3d8aaa08bc7cb4c239d6e0c847594c2186463b02349c693019d3046810903506463b92606d2ad053130263d285a489cf12c42734bfd834e41f23e1c4eb0f851f0625a87c08edf160c3b7468f83521a3a2acc4b30ab10bde01282f697f7109c9834bf9834646525fbc1a922891a8612e86a08acb06ac2b24bf5804a4c12203c4b1080d235e26088d696e300945b84bf3896a31225f8c27124852fbe6108d6697cb10b47644bc187a647c25cbc089230d2afe0d49178949b06ac89148eb8b064862472c3e12425232612f9206918f174c901487588964792432c19f227121660d8919e90a71124898484f8366459a3d7c2830f5d1ea614187a88df7192c37d484b88da2afa008c4b100211fb602b84e303911ece25b923c8edf12a4828801b057e0ef23a6c00701b11d262c591c28e4b15c410a46e988f6472c1a446d58276108235ac5d50d691b4e01d82c88d7b06240c081648d6b04ec1bf844b08411aa626382ca8d2f00e40cc468f84ee428429841eb8a8a07aa087c1a5021d195e0cf81a9034a21d230ec7510e5d180e4e08a69018624ea2f4c25504ae267a102c1d30409171e28480810dee1bd434587270f22451c04c458f8a2212aa2b2c07f23b2441225dc64b0f65125e04085090691118632685ac880f0b5488044058a8215921bcc3ef0acd00d695a89f6801f0bf40078ce906f2149c01a858d0acd00d62028cd30962021416a80350536496437f4379810a101466982d5006a12c414d84070df9003e042840519a60b5401a84b105361c0c3c4837919b2125c0078cdb0a561184871855d01fe12ea230c1ff1991101e042828505d233040a68ce4880b02f4007813319b50de60078cdb06f210141768cd2880b0de4168846f08da0a448568cc5092e003c66d846b096200d495d90cf19d2149c0fc90fb21c616349514379801e336c042906f19a612c401a82d520de334c237846d052242b4662846b07e24aec867858d19d2149c0fc90fa806b009c17e400f98a6171c66984b1010a163c66b82d917e20ba4235846f08c211b4238800f00460bdc37e87030e121cac3c4803519b20a4485692bb198a322c674403581460e4c5dd8bb917420acc1bc8407080a0d0419f80350a5e231c5de81ab0c8e41022e3cc53078206540c3818f001e02f40ef8cdf02ca054460681190b2b041c474458f810a0b642c78ce5095a0a8c6608ce509c6314c00780230b2a334a2c7cc53001e337c660808505b2163c66984b1004e0a6c3838c530d060cb493d458f817a337c1e0819508d6)))) (q (q (ReplayFast.packedGroup 6 0x41c08c85350f7d49ee18e8364a4d700b466f5267872648ea92cc2e30061495e05180a11a424adc6e350899672422486f5255827606c422381669a9b15fc1db47358e8e1cd21d2c3d707b603941d2414382863532929c0f3249706bc08c45f5a49617d2926d123087d45be74680bb0e3938062fb916f1c011b560618a9c8bb748c4255830d084514f629e853f0da905160a285db04a1492e3dd86f904f93a462bf83e31d2141c623284671ad635c463480a906fa41c417d453b9a8a14fc29d8193077549265b4928d1699353609f801a86ff0dfc2c18d4c8d6f08ac35b5199a33209ea921c18b084948f62e88424a2a305148a8523988ca118c5e152318baa175c25551f3896e47ca90dc4f91b05486623484631749484e17d81510e361d4c21f520d8e163332903c02505f61c5414c52038e1233346ca42fb88d2119417d51fba1ba0a6a8f9c29b21ba47c623284670a560dd230ec46508ce14ac21e861d06e910f623284630879479623284670a56479414e443d8bd610f28f2d0dd06e9475e38482aea397119c231810707b246cc395873c85f311a423284e105f133362348467199947163a183d885f7016417d51c3804e0a5c86e91b2a373054421f51b388ca119c0518376a35b0bec74a874e9e270a2c78951a3805e0aba8cfd07900ba072c0968654a32b14dc0ee44d98b3e0b9426c518788aa181a1c4c411071a0e242c191c0a30b138417f5181803a012a200c4c1005a1bf4200905f23a945e61f38afe99b306b466c51758ac2144a8b5c2750b0218da35bc3d50d6d44fe89f9214a2532da453c855516cd434643488670aaa20b26edc12b2429150e2a385430c6d36065c78a870aaa2e326a2c53d0a7618da6a0cd451a82066266ac64b035a43422bdc57d0af612aa61ec27f02f21bcc34c811096f706a45bd4bb7884e12ea5bdd129013104460d181108d371a6c86f4b398c8e47ea187c30f06ad2c9e32685fe960f18642914b05876200ec1664aff8afe0ef21c2c385084900ce197803295ef0b1c6ed8aed899218da46dd21f11b52b7e1e48b7894fb19441f684888d8706a488a42798362114413c86c302d129ee2858bc0944309741318ae0919f42e40b2427987da114413c864f112b181c30285cd0acd1e960d4827c84f311440d8835b20260fac1f083ed078221642b587a5119e09e454b8a83154a2de4556427984f2236c5108255112928865828aff16f22bda46dcb1704aa2bb213ccb6904f222565978b2716f22ce213cc645045e3e5c7508e3704f2324444a80930b8e2eaa467caa1160e236c5a48b7b176e2fb412a88bf835222fa3d2c7a515422b9c4678b66917f192445f48cf97a22cc44678ba90c7606a445fc5c704f91e962b588bf19aa30f45978b2909a618e45bc8adf1442142c3d248bf8c7215ac51488bf243e09c4285917514fa29ec8b584650b7e36028bacc3d161545ae531889d035244aa66aca9f151e2de454c4bc18c822f025bcc5090c82134c291878f0f2a1cdc66a4b6fa252025a589c0f1022d22fe5898b6f117e2a047668b7899ab1c9c66a51698a1244528a3c081243945162768312a1c7190487140d1a306483c39386ce8197003c018400581a20014065451b85e6142431d84f9085e16fc28d87950dda1c9c205902b82ea0d1a5f0d02b17c13b26323863d168d0bde25882f69ce7190c7394b3f83463b223d9c641167d1c9611587248b1700843d940fd8b1603f2475c0f711d521d62eb887488071194201469d88d21a7276ad0391da91aa61a886a89acf069c6b3506d8a6a41b45e6513996c62d9c1e28b5e99a7334c5e55131965a27042168b2aa2471d443805121943e288c12b898aa2370f245de4cd399a6259a888c64722221482889d11321bd37be00e832f0f8137966f78de4a22b444c8954e119c0a0b8c7514e0b9c160b547085113a22a4142881c3f907e203cc1df51018c8e4b6a2a5c0ed023d013e3b18021009d02ee2a580baa1f7192488d912ca1e70f9484b450184561402875c1a50466437a873d02f0711438e66b84d3221d2f06269852292e325c45e08964a1bf192413f4ab1825604a455850d1a302421a768c2d71da1433e5e089711281431e32391129b3f2cc46cf893aa15b06b484dc64b08fa4224893507d820e3bca836cbbf078e25a24b0d115225514d629a896112c94146324852091c7275c1e988e2a0730a3414582eea05740ac12c8265136940ae5818257140d409e12a8b06a02b1b64102500f8312064403280eca01713ac1a683128f6306ac80a4325864a402c3d88331065a403a56ec25d15b9405603784372135226e45b82671135245648a91f4a00f00dc0e24ae584c62b922fcc4f90bf13fa60c084889e27437c25549cb84b609744e54ae784c609745734ee58d121dea739c6451ce528be040807f145d3b8e21d843117913b362aa8639035208bc91187ad2061046e1f0811a9d9306940cd8888938710ac4e14ec1835a11f2572c25d15c93ade1f291b29ceb39d449a40bb81760e32753c4450bfd228e45188a9915222d41188878915308b4117888291472a8444d823310ed226644c88a311692266454822f04522262454c8a9154122562aa88d0910f22541318265110d225644a826111413a6e161803c8f4b119c3d24bc181fe25c45e083d516c5235607f88d49cf30aec01e4e758462) (q (ReplayFast.packedGroup 6 0x624314842524d612a442d885110c621a42b182f30a3613e42cb90348e8f0f043a3445d878211743a3d19b10151176434845d10161144426445d87320c7414782910e8e11748a8884304b21ff23a3c74707820a2c14687db10c6212440c863b09f2327c91288431d8a19b23a3d00306ba1d1c42d82f310a11d1e3a38eb589f2218a3a3c28d051e0a44816839320450e667ed839906460a2c14682911f9e0e4c7e54399851a0a4475a83931d710e5e1468291072e0e647ee46ab80de15921cac46502fa1aac3b8874707293f6e146828f05223f6c1c98fe49fbf14244314edd86be212268bc28d052247d441a47a18b7e18fc2fb46d7851a0a44936455d896e14b468b86d70f421572769c581043532fe09c824c86fb3f7c16a8ff08603119c232837c846b09bc13582348027004c38f8300937732fc4dd4ec79dba3b4c80483291d8d4af613288429da70c841978ed2a55b0a2c1468c8f25594ade2008010a56b19448ab52ada0722122955d05d0535310e621804ca00f131480352a98b5e4a9e3148600a5471124939523d851e0a4491e529d80fe4a460d58096872b0e5420451d98356476423d487181e621c2946c44524e54a061f9929d077d21ce0d5911090e30a3414883e107711f763ec91f50fb921be43788710c8e21ca437c6410c8621ba3fdc7fb23ea2032939c28f05224aa2937c80b08722182936c0f307710576037815ca4d715fc6a45003888e400a871c3cf21c54066146829101e60f941dc4a7d836629f2801c13b237d398e80c8e6305ba400a932c28d051e140c284835710a1498e145828f06760c94426525980fe2062928c3d3078e4944433857f10ad495e146829101c60394908525187820f1c6a48856a42320d48fa8856a3d313e488851c5835e47a265fc2650fd926ee3f689bb197d34b60d78d2c871b18dc20b838ca36f0cbc69351959be20cbc63d518986660a7a887c53f0ad12af632685b4924b249455e8227044629ba834c6310c4616d2574c94704ba24aa55ec9130442250a525c26715d124965258925045a2af281fc4c90afe0b3a7d8c57f07750e0e14682bd01ee0eec1c184aa9ef312c42608c0c906308ec41881ca9eef03cc2bf83e707753cae0d0842d08f51e362b783cd01ca1424040834724ca0e8228ec5f30f1a14720eec52d03e607721cdc2e307360042778c40d0175347e939923e8a1b14343a5832f1c5e347c1988f79063a1c4c77882eb08fe3dec7ba926325313bc63a5832f1eee1d2c1978f630ef6347c168874b065e3dec79584ad1bc7130493c450d865e1d2c33c8e2f003a347c168850d1eea0bac7bb8f2b1ec6375e01690688a1b0cbc3a586791c5e007468f82d1050a00bc930804b01fe375c03481b71ec6004c286809d01ae3bc26eec02f05121c2432a83712475375e3a5832f1e5536fe1a586d29a3f0cbc3a583311ef20c749288d1e9ab3413426b4d1f9a3e1d2c1978f2b1c5e13042568f7705ca356426b859f1ec535663a5832f1c5e347c7bb82e51e5600b400e87790cee01340858f629a3f0cbc3a58f7a871b150c1c64d01a38a1c3a030c061069e0c52274c4e924c132a6209914498e310540af8458985f14fc206838c98170fbc08e4b0783663ec24d7c5812275264612b912c82bb04a412f815c922b245474643b5894e15a20e0cd59076a18bc31381c10c090ed61da8ca904e606140c68c7102c6053c3f6c9911376272c4d743b5832606140e087ed030a06340b441c18382077c0f641c19bba07046f183b519c6347a1dacc71004a0cbc6808193030a0ed40a38d59029e32a43f6c11f01b50ed69208d58838334040e0832f18e107060e08d1f0a5a12d41da8e97004230ba1dac4e3096a0a0c52981b70dfa1d9c2608dd68383138c25a82930506294c0db92831816156c6548dbf004a015c3d780a30a561bf432a90790ece07043f6424588de46220b7c1290489033629580a30199026e1da82ce812b02540b7809a8b4f190437986f50f4e1e4458385a69bdb09bc07186ac9bab06140c981189b8f02048db84969b63184c12445f98c7617e26cdc4a50ad1361e2c085b49af70f4423e4d6f8a163546323910f167134ce05d91f492af34cc6c289569a6708bc11989069a430a2c61b4d178152465255ac937156a088c5324cdb8a12336a682c4b5096212dc81f4cdf92a62e141e68b8c992f160410e4c7987d6047261bc47f0649070e94881c298370d2c1758335242d07b60f68d1714a634cc104827304ea306c6a881ef147907b60f68d32983749bc6a841ed94a609cc13a81ed0ab6338c9418d6f24da361c64b82890146008c0ff8c1b036e00b4082921088e306940d4888086e7138c27f41dd8982082426b877320be04840e2800d03b904ce0998d7b06e6496461b4373826635ec17e8027006212c414d8d050dfa337c18e81331af611b4238837300a20c546d8832318f134166828c3686e704cc6bd82fd004e495c14181b706e534160998d7b006212c417e802705321bf492b828324d6341463c86598372015c32a4133806230dc83d8c7905fa008c92b8ded095a0ba41998db109c20164143846f08da11c493581331b36021417381b7058e0b2432c8013094a005c83386b3071e4a546e382070a6e07a4690413398f20bf401185e71bda4a040998dd4a503179c17e84ad032a11ac23781870782) (ReplayFast.packedGroup 6 0x1fc60d486b68fdf02045bd466b8352192433547e78c9206a42e388648fcb06a486f47e3835245a23f0c2590f491f7e21b9162842b36c410a47dd854e1c8439983490c3231fa254c4a923f91f6e1e387dc8fb316a42d586368faf2ddc4eb843316e51f562be84ca8fa7098c4f247d1887212ea3e7c4e30f9b00843e047c984be29ca3dbc1a1033e06744594425884a107c2e8845e8ebb1d74131826113f91d76551826513351ade32492ca8d371a6c72582dd1fa91a6e16b82d51cad19ae2e390de8c87011c5bd410f834a1a6c08745bd896e0a6a1cac3ed0c850a061ca92ad050211fc931428190c20a04421445d85ba3e62140c281072a3352148ce3b05aa3912145c2d705c63ea2140c8630cd60e5442181ad19ae1d7c3c8864908ba0a2c14085230a160a444d788168523210c33581ad072a335c3af87910c920a04291850b04422052140c28b08ba26bc1ca866b108606b484d8cd705020a4440b87d90f9a207c2ba825510650a4633583950b7a210c0d68cd70ebe414c3ae873705160a4422e8f770442205441787d70cda03ac2bc87fc8cd70e54956828b08ba0fb4430445d88ba1fba321c44f256916f6424828b0b7a0fbc81c45bd88ba1f4c421839508ba16f43f887f3167206ac3e4828121361f8c2ba87e704aa1f922dec28b07d2206a2aec1f30ab912a682a866c88bb210c116882c851f19441f485b4851b160410f428b851e0a2c22e828f05164a8c14684a910b6202c216886089530a344338395101621844218c53105911e60108c4288bb115440e428d88ba21c4145835f051a0a448fa87ef0d6e212222ec45d05160d6c428445d90ce0e54145835f10c621245bc885685170a2c42643f78b7a16ec3b4439989a635ba147c28b0732219c1478291109a117441c886922a218e442d84650b7e12a41fb885108f219aa1fbc86905220a3c1cc883922a2216c2df88670c720fdc2548291051e0e6441c915110b6119422e828b109a219c1af88630fa221221fbc4a910d20a4414783991072454442d85bf08ca219c31c845d072a218421583f70eb23f7c3b644a984e220621fbc64308e90a2e43388630c820fdc434839910720a2c40c926308a621841ca842708ea1f3c43587da85170a4414783991072454418e828b0952116419244a987ee21a432783991072174c41b860487ef0a4414783991072454442d845d10ce18e475a88630b7e119440c82710fa90e6625483f71d6a12a41cc87b708ba219c31c880b2006216c23285c104da206443187d58a16464a3e5cc111db640441948ece87ef21343e587b7051a0a441fb827923ea1fbc35b8edc8f970e6440547b790ce12a431c85c104da1174430846308f30e5440c87db10c62ce4285908a87ef09e41af83f687330e6423c88688daf095c13e447988f2051c1368867051a0a3c14885c10c721b5c213926f0866216c22e87db10c646fc20e835b0312062c314885124b249941df84690ee2215c1af8727222e212236bc25f10ce18e42e08399072a1174868882d0bee1edc3d385a5045e210a338c47f067519ae1ad886089530e64434447988f21b5c42644798732051c22f926287330e649398427247a048c148884b25464a341368867072a12a440787d50c8606ac23c87650ff219c433587b185a20da2338c463051a0a445fe8ded0ff519ae25482910732212c40187d50ff24a3440781ab072a219c3219273084e11e43af90530eb24a8c40284630f9648f4091826d05021f8480c880d0cce026404b802b00d201b407485cb8ce20132254c399247a048c951928d10ce218442687db0c861ec412b8842873309b4433839910b611942e584a90cd621341af845d10921f7c43143f7872a0fdc95646b790ce1f6c43188350c82134c35b481d85160a3c19d47df8c821f4628484d3210119ae42884a907320d6c42644a98dae0e6222ec867051a0a44335439990c6117418e886f0bbe09b44338395050212a43e8886d0732118c40e87df0a1606ac59c8d6f0eb2431c26684cf0eda17142e48e988953218443784a90fb519ae2b78571242112a62e5846504da219c1ca8b390eb219ac2b784a88cd70e5459c875908ca219c146829110ae47d441a8571095312a43b6445d909a218c42d88610b961194437826d10ce0e5421484750ec211743b884a98a16206222ec56f0ae2117433584a887330a34148856f0ae20e6267fd07f252521ae1408574906f11fc40dc39525591ff616e83a28ff301fc3fc46fb84c608bc37d47dd81ca043a3a3c1ab21391b9639386ed05e640ac89946d7872a0a2c1478d211d8d12a614682910fb904be09790c288bb0a34148881723ea206a1ccc86b23ea20da1cbccff0dc90e56931839507820e5c1cc88570dae49443f74399878a219a1cbc395078249ac1cb87fd10ad0e5e1e09038872b2184254845d072a21341cc884304c220b21cac45d0952109c227844310d2216c2df812b257a0d6c42183970fb6218c428826b033e19241ca445d88ba12a61e084a90dae215a254c3c1095249ac42b44a987820a34147829110ae1fbc4338d490772345c92b83d50c5218c40c4819104de2124212835706be1f6c42d886310a221340d1925924ca0bcc254869d02561d1a64fc63f16f51ff61e188488a3719242914395810214241ca44a9851a0f046a48631051e0a441dc819106ae))) (q (q (ReplayFast.packedGroup 6 0x3f2a586ce111d592bde7cb8f930b2e3e3a0eec599095e077255dc5810b5d042670b81091ca52a660828f0488b338dc83e8f8e884b109422c49d58c52187c2d748839fc60b8c7264731835e1cc2424c2e31c0d1f6617484aa8e9b0eb4164471189623032370c13502651aa643e889f0186223234bc2251575050e0a184208c6f019400d46338e860f5a316c19703d1106e20d862589da0c6a2f3c439085627520a0c1410bb704f400d45d787a233522cec18322b1157e13a80f1026512262c083ef1579104618685d724860d5a207c64f088a12221d7c3af081e10440c3800f0d511516327844f0911046e0d980f30235150e2579058871f0fec1c745358032035a24ec57f07c616d2007c00f0d2d125600785da88df003c3ec446d801e31821c6c00f071911ae00791c485fb003c87341eb801e07aa17ac00f0a850ba60078d448513003c57b4235801e45aa0ccc00f0e99065e0078544832b003c817418f801e2122003c00f000d061e00786368267003c0cc4127833e095c8cc90ec8197003c2a1855e818f003c34b82ca810b0f0c5df4083898a1d9a018ca9d078a2a62014cb0d078e24d2007c5e7001e220c3128633006216bc17a80291541003e01882fd0bce063c0658133183e061c0ca85e7022e0bf40c780c7032e032c09992bb001e077c6b9400f801e0bf40828085003e0134337905f252a082433a86911106125404184ad0c5a34aa063c46b08de0b4483783f308d9020e0518289020a003c042801f036e0ba444180cb08d6013433786750cf2417c32a86910dc21dec94a929b0106031c11a84d7041608a4093859d0e2225020cbc2fd0bce063c065849d0265063e0c38195022e003c17492bb08d611bc01384b1031e305c1f983f505a2300a0c7c4b1030e065408b82e908d611bc1718535031e0fd42c68ee10ef21c143d4418f832e06540c3818f1a8210043d44c17804e220c60b8c2d1866235c7728494984f12942b34c038b1a469414d453580620b941e0808505d20654235846f030e0bf408c88610a6a3562441cc031106353c698820105f9307e0ef8d369107300c441862d1a25220e60f81f505f9220616c839290ff220443f83c51105307e6988c0385fa07ec0ff8d6505fa07c40fd8d150c5b18cc0ca821f0c5a063c2a0825303cd2fee83c923e87270e4c19b9247246917fe1118aba89cb4bf418d446d9aee0b9460f4337872641ca155c4b1004e3a5a065c5e721aa032c3198195043e329c68b8cff0446364c17e40cb89ca00c4174846d05560c74235846f1a6e12c406583f507e616341688336819711b469b80cb00620aac18e80ff182e0b8c90544e588da0aac18e85ff032e0654235846f030e063c08f906d1aee35042728c328bff189431985b488db065493b81870bfe046468b846d25760bf49768c75020e30b46138bfb180531d623692bb1b8636b45fd8c749a2f329c97245ff8bfe49dc0ca8187023d27ee4fb89f3078a27ea2ffcca701b5139601892b7019511b6312862d084e17fc65392f1194e11ac23684e5256627da272c46b08da139267fcca708d611b454e8a9b085a266a67bc02b0b9533a61e48bba994f109c96e4c938ebe414c9484b1d844e2b2249bc957163a24dc1188a64991742a45c24085805a00bc0424c7f88a248222bcc57919ed314e47c83d3147130468ef80af209626bc06b4bfd99fe48ea066c1ff020a0332436c86d01ee0ee25e0d08322a1164637a87910c76142c8a992250b22148a5bcc43522c52dde2e88c9295db18ec27c92248f2719ec66745b18afe16c2355c07f10dd1a36219879282bb067421d815c8cfb06ac03f864708c6142c39487210da21a343ac878b216a073c04c8097167211ec9128523005a007419884e3095a0b9427f877d0f0a41e482f86770d0248fc94a804d199e04a46f645e5886e1aaa2c8c4f50a1606ac433807f0c8e118c13886f70dde1d84345909f167211ec04c8097216a073c2f2801d05ca015c260876d0b2219f232dc0e301ca196a34bc03b0d2d298603790928fe308bc3f849e58272059a307c0970c1e462c34249cb835e435c0b14871811a006a3c9c12b2186329c3c9486f8356429a436c3b70e92160c0f442b1a4d20ac2435c63b09f2473a434c099012e00bc00e8059009a4b3c03b4867886a47a2431c1a3008e44345e0465b8cb6401a430c01f14c1176e2638aec85030a042ed485b850248c20a1c281028504d614081348af70a042bd485785024552428c28122e9152e140854a909b0a0480745138502144a425c28122d9212614090ae90870a04851416d850205b241cc28121291b96140904e81db0a04076401b8502006a255c2810955168626985a08be710bc28484f90c7616fc37287b90be5085637986ef0dba1b8c10a4837804a0a5a41ac63b203520ce0d4827e8fc318fc3f0451b8a16146a417c1a71af520b6191920686ff12941bf453b88de14ea40fc1ad211120763258ec08137132404d481b87d62c1a40cc5d11a3511c625b8b70870b06b4238413f827e0e1240bc64b1d9120561739188901f09bc645480d834233a2353c4330d4d202e12a89ca900b023473c4803a13e14c23fec23307a633523fdc64f22f51fe689390a1039d1fce28591148987068485841c78492071c1254243804a333a0e3c1c70985084e07991788423090c10882132081) (ReplayFast.packedGroup 6 0x242c53487fd15393b7e2a491e69d9327e44e0888d0fc6279a74dc99b150e10c454d4e75829e3b7a15ec62b0579398e1f483df05912bf6551842b153528865108b3304aa2bf2581cec904c609545814cc5835e33126a0cb2d1a8209548c88af899d318846744cbd94d212ec54e45479202245c12c8902849f4ac405d824f049a151c65e4dcb8a16444a6a0cb2d04c227da674c6290c620912662c16b2026016a059cc6701660462042c0852271303603780948ccb19948034bcd8c5218c431a8244810b02145e64b09961235025bac323065e40ca533caa1121208cc5334a25941e289411888f695a72dd4606822f04422b4a65dc2eb0079310e2568021005a310a65bccd517112dd66068ab9044a2cc243acb75045e2c4235ac8750d6a12aa524c697154229b41148a48981b2a84534822914892efe5df81ff03e63bba5dfcf0b03e23dca56cc1b316252b1641c8600818f003c09980c70116006a34bc697044208bc56c45898b1244ea520cac5154229041148a6292d302bc0f5445d8afe32ea066c599095e033218bc969127608bc48542c7977e32dc198832f1cc50a4616382c909460c5a145c45d05160a42559d0ad19d1246e917891b126a088c5594b1d808e06ac84e882e96372c7458d45ef998a3f242f78fc08beb18fc2fa408d81f6023258acc19188a17b461f489b962a372c6068aa0811b023474d4887910e226c4444de193b637824dac9b51c092c5673a8b1488bb3e8422e8e389aef06446bb4ed19da225ee786897b12813c36118822d1681397672e8eed9dda0cb41978fc09ddb3abc1958eaa9dcb479c95891449dbb40949588db09d7b3af47598fd706623f4a76dc1f704023bb2768caa114da08cc488497b845e25ea767c6290995292e4be83cf130500a60148a4b07a20f0c49e497392e625f41e289829cbb3e8c7cf83311d4538661ae903e97d70b9472e4185830a064c08f403180622a82369c0fd058e1b4c264821e8bbb104c2ee4be78b12086a5aac4b1096a3f12319c7030b2e18ca58fcbeb079a2f7a3b7c76f15412c5e28590c68f67437c13f87b317cd2b7656e8b1e95e309541318af08ebb1d7470c8a6893b7276c58b826713792c265aa8b0904ca27324edc26304c2276a760cec105992c3e58b8b1108562c3a764cae304ba2d0a46dd21f11b62a0a3e9c7d314ca265c1328a8c89db13b425582b906253b0e12c8afa8fa71f4c58f8267137d1f4e13087d29d83177424a45d583121752698c6311a613ae601390fe857b0af441c4007800e035a735c6510c9e15aa6c3c6511b0d30ce73c8e6a985b30b46198329065e3c3a189c4ed06253ad627c8bce863313b418c4e858c9a16ba4a4c94914f2030c4e84d8b9b160ba2276c4eb09d93a0e1c08fb09b0b08cc6c24e8198be0cbc6a54e799cf23e841698fa89cf30b6416f8f989ce318548b9454d8c6218ac2a685129cdf06140b1486b8b12215a2eac18102c516860c190ba8167064c0594511885e21aa208c6410b4100ce012803281371444208403b8076026a09fc5d5027d004e14380129bbb18ec28e41c3836e070a24fc49f1bb9387e0dc919e814b0694052438981720e22467c1af119d04f609e82529c3704a48e9499f9c36387c1318265133d3916372821c9bd337a44e44d219a422c3c4de90b3162d387e53682671389386e5038b4304c22aaa70ccb3304ce2702700c6391c01384e1188b309c2308bc1168968981b08b44a74ac5981a08845624e0d83a604a410a45ff8bfe33a667489110442248a674c227045a292248dd22f044208b448d4b1d963a25525e6cce91799382e6a581ed065e317a4dace39065e391a2f4c9b50bd229b412d8ae28bd317a41308a5c936b27142f489b4966b2f3c57c82591659292e4a083cb16691f263e48a509017202c5254df59bea38341908e129beb0cbc1918e70810b0f3c0424de1932a298c1328a829b8715fc55e4245848a061a6d8c063062936b631586049af7392c7c381051e0135de0c480650dc935ce129813d0c5a093a3ebc43913a10af62c382bc8bcf1f5c2f38de113b50b3e01d80f3059d359e9528b8c9acb12942b140cd803e03326acc02f005a3cea6a7ca8905522992611cd4f18451d36007874d0265353e19490449a933f5c72c82e31ff935167ca8ea1065e3e1a6a0cb5316aa273421c8b5322c62c2269bc589043923ae2c4914a8edf0f4c54e43838ede0e0c4754d318c5234c22d6c57b0b59270e21c89c29a6313bc2c440b3816618b2695c00f059d348658b8a630aaa2c52677ccef12cd346e00782cc9a2f00640474d15a0ae1092645cc8b171132de65b8e0b05c63b42689c4a5218933fe3268234996f3b0c76582dd1c1121b6841886c8bff29b42ff8940994f22c443e8227114d0916122858709551a5e34b8b40878f24ec59483c716590af615e84ca98eb2c44023894098c3069c43c4c5d8b322ff2619cdf51e3530b67408e8506423a0a60fc4950595235646a8f111c3e0b5c78b48d591aa0b8c16a8e1a91ab386416e8f0c8b1316242c284aa90ff235443f44ed89da061a60bcd67105d00a60148b10981b2acc1128b1490933afc4248eb28213042454cc10b15312bde57b8c0d1ffe166c7f84c0d8b32167c7fa4c0398063f5416c8fca98070b4c16f8fe2977f32dc62e8e6705aa39ba441c113022a04ca34dc69b1106)) (q (ReplayFast.packedGroup 6 0x4f48c3908d08a6079c15ec6010b9a18bc2d48c2d19922b14276836883cf18042e985cd03ce16a47428607084e359c6a78dcf07f20fd415e8600827b384c47f864d2552384c47f864d08a617fc2b084ab0b9e181409e842708aa478431284ab08a6087470988ff0ac2173c09e864d0c0a1154848842723c218ac27784eb120211bc4c9892d09b5264e70988ff0c9a12ac2e78e6e925b0d2c177490183da24040f78c63065e3582480d1b718b118ae2ff8c61124a42c43ac87450c560bc4277462b8c56294489e8a6a8c5718ac89e8a3d044e2402315ca47044e243a277c3650a2613ba312cab51b5a458c4838255125912ae51285fb0c56384c47f816d0ac212ac3269091043a264c801833b0a6a18941a584ca9327114c70988ff0ac205b455e89930955289670988ff02da2af42b084ab0c9a114c302845513270da41758f0d06c923ee4c98a25045e08b447d502fa092087a709ce13062d24561fa83f905d624527b2d0490519384e32685810b5e0a347698c110ba9384689290b4862f0c5c7b28e111c253d96550823314d137be7ad8e931c4e37bc7a8436d9ec63da41978e9c843b0874801907a843b40bc83d84551ff240cc824918f20de114c199927705ce0ef481a80d7013a087455e88ff0ace41b47dd8fb91f4e3ebc72085271eca3aa425684e1050a12fc0178059003a0db281ad049035e047a819c54108d625da817d18720f540b625a8086870b0e1413f4e6fa00218122d4c621254d06360c68e6e8b4719142d144538b52114c0b5502b92a62d345c688c1187a2c623eccc270fb12e4623384651721383e8918e969b6321c444145a98b52193c22988948b53114c8cd85a91b62383c0c783ed24b6121c3ea8e6306a6001a2d4c5a921c940368068242a047333c806d18d06e53e2e284900c88ef3e2c7c68f9108ee3e1a810c3ed06d1212e425906ca03b0bcc3428721223d406e2d387e482f31d7c0bc911c822303941e581108f3f06941e6856f04661e7a80cc3e90b65218e03f850b10c540462c0828ea01f18ec27c91ee987b068c02383d50c8a08cc61e8b7a8fbb020453887dd0d09403604081a3046643ac644d1130dee1a2c3938c89012d402627181ca810f0094043496192c2146a6d6c227045a290a311c6231b5906560ca8c2ea00f111c8ff500388aa05aa736c2c10779276617082d31cd905660ce806f02b1238e47189d89adb0fe46b683f49fff053c0194a6d9cb63f641718ffe834f069c48881a514d93fd65c683d512a501e630c8078920710bc77189f4834f069c0d6890288c315fc23041c5898207127f7ca83150213e453a4c2d8c4618ac30047cb8f9613941008c2c9c13174c327860095b716cc55e8568871323941c4926c859b125416649b195b609844d84df59bea38227efc02d1c6d1576104855c9efb01648c24c2389c6308a699cd331d192b565998ad504522f527b7cac7171a08a458c4f419f223dbc7a08ffb03ba3fda7a4cf7d204240747a481dd1f453b3e68284ad0966407a747cbcd077d02de2a080b69d133414744901f09664072744c4ad095e408256dcadb137936c631391a0984712cc27f8e8f1d1101260108e9721560122610c4151b612dd65ba8329201913966118c20817302e4031841909c9365e2cf8d969ccf167c3df4e5f94de12ec55445a789a6169a2f0c5170bc131861c28c6095e30e1472f81a311652b765788adc9cbf0e146308940938718f423e496d938625b218ac41906292b163008ecf158938267338e5f06523822436c74910d90a56258829498c306ac630462d9fbe18b27f0c65711c12ebe231846708d22eba79dc2231581139e2cf84e68bb7093494485da9d07132c42d48819fde3dbc7f58fe11fee22047a04137826e2a82309c35914590a8619c82a088bb11cc79d441b8ca2117207bc0f71d0509b6031841a838f184c0e3421184da08427f4c19d22110ac614282b0982f0f4460b4fe58aea130a7e0c5050a0e1d9a57ecafd15393e3e2c190d29753256c5d287fd17513b7e633815502a639f26eac13502d1319e7798f9102a23a820f2c0af18ce3b7c0f24d2b9baa42e417791771a5502de0f481e7016e4092235c05b18ce03c4235476f8ede242a532c3c10d95264e4c98aa094ab2a34532825914a9286650c8a0f1f8229b25e6c621179934960d58d249b9f3e3c7de81f71ec92efe5df8dce9f7f18847f4413d83d204f40f34fb79f863edc2cb8fbe9def3ef47c782011ded264e512823311e904de4c9823311b9019609b80649807298437b437d98060df47e84fdf84e607927eec00f1cc538c616a8e309f970d6c1644bc19f9605aa574cbc103cd078e0f18ae8992700e404741a1834211f223acc9308e93f6e32085209a2f1f1c0cc8d1701b13f3e0d88451202516b632885ac9f97035c05681689f832c5c5374fb19b16159a7cfca1704aa287a6f4ca6915c2096c4e04d219a42298a574d2891c8926ee35f929492eb0d4c1774933941a37a2405c97509751fb6574825504c624ca3e4c7c90fda26ec40547c993761f243f647718a161dc279dce730c7a191c5f64871811621c24d8c2551361286666a8aa91b96286278dc1ed03820b8416f8c389e2f2f341dd41199e22046209fc13f03c93c460b0815f02653c3e130825b15c13b0e7618bd28c6f0aec1a9834b0c6d3c3628984ca9ddf) (ReplayFast.packedGroup 6 0x16d48364209a0f606320c2c18d05da06120cdc19b167e3f820f6c4b123c5077646b82df249e1de20c6c1ed0506294c0db818d03ba35746f88c39096a00840168ce318f646546838d2300ae490403b8147029e1974659809d01b107760c681ed19c6294c139827503ba318c62c8c550412317a0eec4b103ba14ac2ad8a251829156e529827304ea4adc6078c19182608260f7823b041228f2295ca53187e4adc6a541dd84e609d4740832f1ac2342c69381dd03de08ec51e41dd94a633c4693418d831a156c0f68a5318f631646428bff05c6077462f418d83da009468286270c5e18041418a53036e06341978a471872303c6228b150982138c61187c11d32301478d8bef0a4e14ac91b8c28948f0cbc0128273144a341c6fb8d5d0bda408c0a387c8944b0cbc0128a5300224adc3808d2f00ee33aa0c6cd050c4e18bc3008a5304e637c46fe8c3f1ac2342c17180570f92051c0c680872506349c0ee8e80943311fc17583688b0f11fc1f8858707e520c60f9922a82a720c40a981511d7d20c673a8ff688eb191c23a452d833e1e6a090c5ed0966138c1b9877d20f20484296883081070a14041499381aa4afc0558c96839f142c0e74971897e0b6426b446b9072181202dc0af20ca035c02d8ee510e211aa3abc75706520c843a58eca8eaf3b5c3a58b7487cb0f941b44383894e0e0a2c3c3ef20410d0e010834287130f841c443158c9e1d5a187c5871cd9022e045830e84832bc42398c6080c7018c18a41ad835a3492108c24104211ece84387b2914b09cc6b9473595ba2952332c66517b11026204873523f11d5e2e88ea6868f08844524159810204ac17981590d3e1c843a283470c2a1d5a4a7c1af1ba9132618e84788337066c0ce819f10f10eee76f8c671d56053c77c42cb87760ee426482ca922b489c94842a1922a3c744a782a11e2a3c8c25a8e211dd23c844368efe929f0a8478a80211c4124561508f151e4624541978e86922b3ba41508f151e460f047108f210ec700b401084b500220b8c26086fd1ef2312423c839b20be14640d1850125291afe16b8cb10d7e1d8a480c4e31c3d0a8671082a11e4521b61728de3209a375a150cf211d0e3bfc1508f1920c23c7408e85b305ca167c08582e7129d210e2f8815520450a8678584ad003a0b743e78f1d05da0a8478f816b0c0e49c23e7c59f02161efa09fd08315d2454409f47a3805e47b491d45478fda151a3c6cf3d256e3e3207cc0f904311dde17084b508f11dbe315824c8e7707bc0fe81808d2b463c311818e80eb1884314863100e917be7c38f6d03e63f62001c7730ef241e433b81cb000601322f5c5ef1f2e3e442f58f9489270b94249848f24f11826304929483b717140ed91ae8c5709cc0bf818b02720662067c027019e1a5474b462590da0e2a276c4ed09e517364659163116114ee82384ee89db26bc27644ef8272079412644ed89da079409c90bf04a113b609c827309de13b4279c1af21f913be1f783ed06cd13b60698db089d7074487a44df9fbe3cba26ecf17032609120a0c141204912ae67483b6891b309c16543c79aee34c410f43a1865e36f2002c15300090e169499275253248ec3c6926086870b846eb42bd8e7605f495083a084871604742418183023a7a0f3c0770e01060671a81810a1a3e120c0cf4d003a3dcc7c281811efe12d403b870103cd06067c28f4d1ee63dac7c18f2d034e06020f3c0111f05069e168906e830312b400e84c1005a05b426b858d00ee19cc35c804d0f464a5203bc05720b619fc03b416d80ae1dcc3bc877720f21a0403bc781247e01dc12f8372827b04f473d8e6905be39da09ec13d05c20b8c81d413da03e0b9480b40fb8d8a1bac1344053843a04f407d818100a60c7472e8cc9089a17ec2fe900b1c1601d60c3846f233a05b2029c21d027a014c7d18eaf028e01d4383868304863d6a03ac13d043a014c7d18fc50022391a029c053027a08740a385df1f4212b47518f512046007471c4053827a2d542ef814700a63ab401290231eb1014e09e8b55043a177c0298e05161a1f3c74940538bbe051c012805309fe1f043c282e30d02090c71340538bbe051c24884e309ba137c71382e30022021c38387010016014c02a86830f0201d424680930a32004437e905f05c633b41cd84791e4a203c94a4181827a08740a381811f763e7475480331ea9060609e821d08a606048c79049157a39746b3897120da367c19d8359077a0bc45fc82a50c920e1437b872706862ea20c0c13d043a114c213845503022af42bf8c8b078e351425d8d411979060607d85fd089a115409e821d08a641b46b38cc9201614ec2b340fb827a087422991870c0e16a42138e8501f61dbc6cf8d671a8a12ec6a040fb827a087407d8fbb1d9e357c10e8f9d1d52177c0a3900d1ea903ee22985a91d0a0fd40f38627034e35b40c0819101f612ac42141a7827a0af48419233034e2efc1b6cedb1ba23bfa0d3d18708a604f430385a91d0a0fe415e908305a2069c8f08427043a114c2ef8d4f1cbe35141b68a1909e637bc11d8a510552297215ec4530b523a141fc83f5211a0bac69941e788a642342d48e8503ce13ac30085cd0ba604f415e89151b9e016c77b44eb878245bc83642bd88a616a4742876f027a181c21391871a9e423410e82bc895714d487041e7843a))))) (q (q (q (ReplayFast.packedGroup 6 0x490208cc1a916dd031e5398aad1436477445040518232323a01cd035088e01440798039018d0146028811c8233046416f89d880a314ec028411982320b6c16c8e6482332fac8024051840a09e414f811900a2111c22981af023e411c0778481148e39e42d98ad2840b114c2b58e6b0409046608c8447084e114c5b48b5f11762d840d485bf04262d9c8238a4122522b1453c4213823222ec0d4845316d213b45078aeb15861b6c53c4051842609e414f8453035e051c823854b00a209d427688db1fa23aec7f9832f205909d6894856b14823ef2109c45304f206bc109815f053e09d451e84a31b3616b409e82911d8e360213ac27904e9084e13c821304eb0a7c6474213a49603bc240844708a613cc523415d9aca28f46474119835e09e4229829f02ba046458582751945046608f82911099031e1de926d1f1e494a01cc0f3035e492c08c80d302be00e443880c7059612948694205a0d20ba42b4415d835e425a093c35d1a55044609388f90222288c1168a168223288c44b812711f2068c0ae821304ee1bcc37b86f10d321a2c3ce82c30ca208145148047022228c41ef8a71012a28b41ad8a2b00de262c2299007079228ea102c20505850f265198511146d0b0e50b812711f2084c161898b01b60612161c12711f2225c51a85d71452068c10982770dee1c9c3798699176e049c47c815d112e05ac82480bd0fb628c41f18aff1d2228dc15284971459084e0938a1704c2098c4c580531475081651b835d145a225c48e8ae8824f28dc44b815d144606a41028a350ca229f41f68427024e262c276827908a6401c56e8a2b147628cc27c9170824f057453e842703660fb45118649112e049c5148213147615142078a2b146601bc0958cf304c2285a109c89704ca456c45f8a2b06b628b2102c8971446081450e8213103e088450b4213824e28a4511815d07820f0c51882130afe285c1108a99058616841e4898b22a62af451d43c981e61b82102c9af02b9049e0ae83ef1aaa42fc5118127143a206c8238cff146a262c8a98a3a824f28dc5118649112e06a40ae83ef0b66153c60580bd142e0884093827f09da1bcc50f8f9f202905765118a37079228e444b87df11f22bc451a815d145a2c3440f84bb040a0f142138a2b146210d475b918f147508161e4861302bb225c51b8af1146a05743ef88f9035e288c51c86d50fca207c25d92cd0de60f0421385970db2411c80988cf143a287c05e8a171f3e08123efc7df10a628aa3efc897146e288c07f8a3904662ccc3ef8a3490a728e451b8a230466225c07f8b33146a214c1e4415d944628dc44b8b1502ba03fc5788a351667314c40f4af1962a28dc511889707921f7c5158853923a2bc23efc35f0791057647c8a37162a0f2451c8641024f288c44b898b024e057451d915322b62cca0aec15d146a0fac40d8c791c121b2c82590c882bb225c3f286f70e4e1d8440f91051e560f04213843714661b2c2928a2b10a62cfa093ca23112e1f9437b87270ec2262c50f912102ba28ec0938a35103e441479587df0782109c5198a2b0d96214c88c8b3fa29228b2093cc79024e43620aec8970fca1bdc352915302ba2cce5748a34824f02f42138126962b288c586c6d514712bc61ae8a2c95d30d7c5154ac584c638021e4ca3914522b141ea88f9079228c41e7884f14690e2607981b306960d3c1c4813295bb288c50f912104b2114c51d4ac5946e288c44b8a291472406c36ac22f142d0e0617885248287259436a89f68037006c1c08142948b2914490822112152916116822714892a0654f8c9117a1132e12d8e1a88d7463c265846a94c70d7c837489d913a298c540914714ed2b068428249025227d254cca23146e28b4335889694d7227c54f8a69228e2a3a0c2c0c30c1101d60c28074800f06140034695830a1a523ecc1850fb129760c28fdc8957061425542cd830a0b320cac185032929560c28fb08233061408c4a53830a3c42528c1851a2d25a60c28968818f06140634a47830a3b0218cc18506310c4e0c28312947f06146c54245830a09123a6c1850e9928f60c28d1a910706144414731830a307a24ac1850e610ebe0c283ae81970614065400f830a003a237c185092911b60c2846e873b0614236438d830a0e3217ec18505f907ae0c281ea85eb061417a42e9830a0ba2144c185051106660c28198832f06140cb418f830a063a0c3c185030d04ce0c28132806b00d45f2839d179128960d19164941f0fb46c349ad9c82077c7ce82e31f7124760d48509010232243f2408f830a496c0478006920f0614069815f1b6101e687184d300f1238e48382211239235e6d68ab48dc306140d786e08ef3051c06d87711b0215ac150477192a6030c54346598cb21e4a0f0c1e11c8918d618b914b15a50a461a582908c5f36e45074627a0ca33144bb46099e0e189c78486091e023bcc2568e1705da0b9c73f8f0515323c0c00e8e668c4f18248378f008c13385c7838f091cfe0cbc77992b71dcd180648b826511b9156e2ad8601147e0994527460184ce0984560455b934e263c13189ac8a5709ac1388a2284eb2c6459984f9165d09ce46888cd09f22302104c2710ee106362608608830b0614837818c8383016427091b48327238c8fb8d7d11d906160c28635031a0b9c0c982ed077a0704313820906be) (q (ReplayFast.packedGroup 6 0x9c2338463052a31ac17a8c7305c2041c1ec87430e061ea463e42f5983631b411d8c82852b09e463482c30e121bf42038c7c84f348b417382ed180231ac0998c7280c7018c234846320de1b5483d413388ce118c08382db1a02046e23484672345018e13c811b00c60084099406380c631a213cc063180104ce17e84b700c6320c63b832b1c1e10f208dc11b00c60bf463481331896009c13c8c73079231f213cc0631906009c17e823b18da11fc60d8c6b04f231bc8f982d7180109e62328463081a2f0a11dc2910e2a3302099c06319060bf4232813318de47c4396866126261c2c3818c6d1802162c1618c73183631aa099c063047604cc636423b80c631942328463081a3bc4942900b18ae093c62d82f504761204580413385fa018c6418c650bda11942318321170e2e3c3fd8b888237018c17e831d066a320c6348c6d09660a4474a86fd1d2e0084600409ba41a1c5a031c2fd08c612bc1d384b300c6009419791e51d2e09e4381875310a6026c6d38dc5066a4a5c19a8dc108c6046c5c440cb88d2118c5a68b6306b62d5a04dc2fd074e018c01284b3065e3a5c381875310a61bf43848279095e026c6d780cb0265026e17e83a7095e018c04d85ed09660cbc13c8d5708ca0a5204dc02509660cbc74b87030ea6214c37e870908ca026c0658133052b0cd42068b868267374c14a8de6819702e439f8d99058630d204dc02509660cbc74b87030ea6214c13c846508c636bc04d8dab08fe2f0c5c48449179d026e259832f04f20a546d94063895e41bc30982fd074e12bc6b580631ae247c4396870b0196026c1b0834b0b5a35a204dc2fd074e018c6b891f10e5e1d444298d790c2635ac06584af02660c5404d413385fa0e9c0318d7123e21cbc3a888531af211fc6ba86131ad612bc234846508ce2d845dc8ba307120d2c4b18d4d07aa2f1a04dc46908ce11fc2238d75023604cc04d827300de27ca099cbab09f22e9a04dc41308fe12041a6834b0136137208dc46908ce2e145a68b7d06960e246a68ff481970c7419a861d1af1018e1d382fd00c635e4198843d0ea61e0c93f8cf480c7184c6b5846508c610345e186131ad60cd4206900b00c2120423f848305ea032c869806306961d2469a811b0b6223fa031c06306260ecc099461385fa0e9c1948469251e1c6c3a9843d095e41bc6bc846508c618cc5c38b89088a184c5c7463385fa0e9c1948469251e1c6c3a9843d095e41bc6bc846908ca18cc22186db86b62e8a319c46508c62f0c2248bcf0c2717b46a945bd86520cbc6b545ad983a11a494c8d7e89e701642348465064e46b42d643a7874e360c257906e874f0bf401283a70c26377a1d3c2fd096e12bc2798da10b7a373405c82791b6d02e61d3834b05922ebc05c8487001d16f62798da105fa12dc13c91f11b6e198460d870308e237aa279cdf3004a13cc17e44af8b7a12bc6c180250c66377c3ed8df28c670bf4309c3c91be512be16882fd05ce0bb46d08df3095e377a2dec2d105fa11a423384630b7a0b9c17686db0c26165c1eb873d0e821c2474a8751199a4a3c42986328c2711a42338d9d187600bc157870f0e1a1d4c38c928f0c26214e198843c8db712cc2338d9510a63762319cd8d05463662309c1df25da36ba2dec2fd09660b44234846508ce118c4678d7f004a184c2de832f059620b46ce86fd0e0236cc3848781055a12443da8de7081a0cd436d8632919f0b4417e88cf004a16f416587db0792480c37e48cf983a0bf42598467119e35a462e8d34919f0bf400e84b305d635d4450cd3510da3342257cccd095e165c384877312e1225e1738d7e90a730c462e8d428fbf10d416547db8b7a184c16882fd004a1f6c2798da08fb712dc4168025065e0b2c37e87030e121d4c6668d8d0e7e10f46cc473f88ca118c206847f066a2e6236dc35d17311b561af8359174918ce2348b7c8b7b184c16882fd096e20b4012846908ca0bac2de86d50e0637cc6d98753065e10f41a586331bcd1b5617e84b7105a009423484650b7a0f243818ddf1b561d4c197843d0696374c319c40d066a2e02309c2d105fa00948f98dcd05961bf438486131b220bac6e483c91b81184e1688ccd1b910a5623384630b2e0b7c1eb873f05290f262338463079116b62328463064e46e229dc46508c6309461a8327242509e6191827905f513ce16a85bd086b417466643c985be18cc2de42fd9bfe0f2417e84351b7620546c48c87004a0b2c380832f096a343c03b8d62886b0f2421a8d89096a20b46434435a6120bf21e4cdf905a2311c17183c885fb369417e82d11bf20b541e4d06f1b110ebe01282ca85fb311c643846908ce00bc15787090dfa1c3438c801d251e36ec16592ed1b110b2e25a928a858711a4233802f05ae0aba148c32105f109e674a86fd17e909d61f090bd238206cc32883af14f9084e0238a2522ba04320b3ca2114d2296412c8aa2807300e41f684530ad503e601c847f01f206bc0b380f90312433207cc03907d60f841f68279035e0a7c109818b027604d417e8275027604e40af8453090a0a441b1835112d203e419287351ede11da13ac039042604d40c581130079084e13c803901a6220c43883eb06c505a63f28d8f092d00e613c8039035e41ec0b4885906ba047c42682ef00760c4a0b4c1af0d9612040b44205803a) (ReplayFast.packedGroup 6 0x6462328463076e0ee4314818908422f0a0aec3b71f7e0ee2054c46508ce118c5d78b9306062f5a01cc06303220d3c01c846708c62eec0548191069605740319287066a016c05e80130136153c0b8861108c635349368245065e25545648b9d0523359c28040a9866a31c40c8834f069a057405e888301520f04031854f08ca05c430884631732255456484130a0211b45ce40a980c606441a5928700b6004c04d832f1b42373469480a90e5a1c2c1618c408323486402d8063250e0a44115847f0772064401c4291866a2864009809b08d20914140c32f16f9091604d8013004a37346948ddf1be602a486e831282bb018c943815d04561c7460d91f4845711a42338ba082bb018c943801305261194233834b23ea08ac122815d177109162338463177505761689287069647d419a84130b0e10541a7834d09061204222855f046a32540ae422b8456018c943834b23ea119c231835d177508ae0319287066a11a4233822b16b2485c38e422b80c64a1c232846708c60d3c1a591f516d62db420a8483088e157c06d41d98026026c197832d1bd5016e031805b0a82189a02dc541066a016a09dc00b23ad046e04d8013004a0b543ef40138236069c0094131997237ac2798db6802735fc0098d790136360c19884ad1aa617c413c87530f060dcc67a40139b06046c0098c1d08d2118c6bf82e51aea11fc5d240138236026c0988335183a35fc16e8d6906a23344256801d08d235ac947871f0cd21c642708059050e018c23281b7005a4a542608013040e1dac04e852703b208ac68c85fd0c5904c608d82d106d2046c04d80630276111409885bd0456149c29f854120e23462098c47f026235d2115c56900c504ee23f8d750136046c2328b870b7a04c61a58d6905b235fa08dc11b1b06026c08d8131027608ac122828105220d6417c830108ca118c5e18bcb089a3ad2180c46317110be608d822b0276026c098816b04890a46140809b0262046c09d822b048a11a42328463176249ec5c1844b02d50a0604d8131023604ec115824508d211941ae835f08a6360c92a8bb3170213e45da4245993211a4122835d06be2df42348465050227ac4f78d83066213e46bc844513e109162348463048a0a044f6424588c60d64122828113c10916031846508c60a045008a031b060cc42de84f91af20d341868413140e17f41224281829e354a115c13b0136119c231822b050227fc5d78359172601bc469428188d2119c1af835d13d22dfc03788c2845704ec08d846908ca119c115828106ba111c5d6428188ca119c2318bd7089611345c98bdf24362f6a115c11b026208ac6bc413b8262026c234846508ce118c09d8b6b16da2d641ad8b4f117a01bc92a89d2827704ec04d80cb117601bc4e8413b88c604ec5b18465088e2d8209dc11b013611a42318d79050204ec5ae834b1ad60c9c19d8b528277046c6bc8131013611a423281b102ca04ec5ad835b06962d441938d6a8503046c6bc8131013611a423282810362059409d8b5b06b62d441988d82850304c435e806308d211942318b7316ba14f409d8d2d02ca060c140851309460c3c1ab8e8f07f2105c236422b884e05aa08dc13103be05ac04d907b063a0ccc19c8291060208ac0a88daf05f61c5c385811b05f23662115c46908c608ac1af835913d90c061488333063a328417d87170e16046c64e82f985ce032a148cc0706720ccc29d422b88d2118c4e7835b13ad04c604d822b052204c417c40398906066401c800685f311a4232846316b62d7422184471696273c03788b8826304c4984834b1b0616f40654291813604c49848d791b060cc460e8d7f1aa633d400e84ad108508ae04d8131261230741758d75112e026c6c1801d095a2282098c06308d21194231822b1ad249dc83d906f06660ce41af835917622ebc292874902622bd45658d1d03a62a4a13cc46508c605542f88440845709e42348d7f097e333438987090cf21dcc6c184ad183a007493084d719a234d4115866484f349dc83d831d066609e4386871905f636ac6d98c251b6e12b400e87cf1a7509e6666811b1875026e13c8c6920f641bc641831d06660b441738c6d18d631f404d82f884f30c0418c8c6f062a0a441e082791896018c232846708c631f460087a90dfa1c0c395874319020f5c62d858d209615ac06d853524b61c74229884a863309e46259233062b0a4407f846708c60c041ec87430e0631f43d48c0086030a4416f8c7c852331cc6418315063a0cac63b8a1918d6300401082c305ae1c4c33c85b718fa018c18a831d18e6320c1958c77143231ac60082c30e1e198423f84b504f2312c1488c6f06320fd48fa904b18b602a629b80a906010c66233858d17f90c56600806304f231f4641854f0ec63142189c2df09620a6a17ec2df096247ec8d9427998fa0bf413c8c6b06260bd4634431388d20bb414f8c01063a0ccc94c8c8318da1c3438c82f884f3300417e82eb04f231dc189906f18d10c4e171846906250bf6233846318e60bf4634802718fa12c416f829b0e061d0c1ec810718010c4e0658b57063e0d2c63642fd980204cc63582e7053e0c7406582e518f90a4623f80630a7e286463582d5199a1c3438c8c83052231b4617840d070e006422b83a90bfa0c6213cc27918010bd616a8295886a101a13cc27918d2))) (q (q (ReplayFast.packedGroup 6 0x119c39686610e161c0c95782ac80b703dc065806300b602e4045848300c211fc01c8ca51b8204cc61540f780c6016c05c808b0906018419a848108fe00e40098293013611a41a58c211952003c2378731024e03dc6528dc118563734083832f12a103de045805b069602e419a8ca90902120c610800f0e620b4423f80390026026c07b8cab1bbe0cbc8e140f780b60d2c05c83350072004c04d846901ee0a0465c40f78116016c1a580b9066a32a424084831842003c39882d10026026c8e191cb065e3102065c06300b602e4045848300c211fc01c809b0026009464e8d951b220bf46ce4061866a10340308194817300e407b8cb50136004c01c80f7195e0cb405c8cab02620b7c06540f78262022c05c80390026026c30d846902360cbc07b835b02b6495406589e71642053c5d3415b811603dc1ad8131023602e4009809b0c3611a42328b5b16462ecc0ad814f829e054487d82df1ba5056e009809b0f5e1c0c3a9832f08ca118c21f80331a0503de04d80130262046c197808b0172016c2328363069a0d2c0ad815d11ca40ac5c386510afe03dc1c6415b8136004c08d832f01162c6401c846717222e5492a822b13bd04ee11386428263022c234835d06be07645be411b8172026c009802508ca118c0ec8deb1bbe37cc09d924d062502e604d8013004a11942318131065a046c0ad8151087e1d3c3a9872b0e0646cc3d7829705a2016c6d080b91b99056e1e080390026018c2a78c8d1972301c3b18cb48237026c009832d0072046c65a809b00260cb4234846508ce118c0a8843f0e9e1d543a987090d061c0c5b8848b056a002c8be4131986a004c6a38de70f52100466e411b802612c404d802505aa10d414c405b80b60b0c01c809b00261194231811b1b5e32840a8843f0ea61c0c1558db28237016c01c809b0026009411d813080b7022c23f805b1b56026c009832305f63a5437e808b08fe3764045847f00260044618405b8116016c2228443084e004c04d811b06460bec74a86fd05ee026c0098323004a018c2a7861b0c2e08ec5c78ddd1715046e045805b088a110c01c9255084e004c04d80630a9e185c234817102f618446508db7065e27745be8b8f029e0d742fb924904e61ee41708c4e80b7004c04d819100b6022c23484650db5022e23284631786026c031854f0c2e1844231811b084e056c19a844901162f3c122814f0bee1eec37c88651659022e045846313ed091601c809b00260094650823b1971056e180809b02b601bc23188ca82b7026c009846301162784197846913da119c4ff803906d20b4415b8cb91b420a546f9411b811600e404d8013004a186c233846302b60da41b282d103b22e4c4f08b9b16320adc09d82cb0e061d4c1158caf193a09e408d422b8136186c0a8814f1b32046e08d90fa827700e409d809a82b70a441819218827732e40a88dea8117022c23284630276112c5e1413b807205aa045c03902d60da42328463178648641688427028e004c04d80630a9e186c30b846708c61134045824517262e6c5cf82b7027636dc6ee84b1105904ee04d8013004a11a423384b5059620b437e808702763632045c44d24320b4421381470072026c009802508d2119c1a5840d011612d419782cb0dfa1c24043800b055e32748e18d90811700e400980630a9e186c30b861108c632e46d08295179614745e740398026026c01c819102b6018c29f8569011608ac01c80130526112419d408b81160c020bbc8710929056e0458463171200e40098293067608ac01c91510116118c22589f704561124213808b017a018c2a7861702ee05c4308846305b2056c84c86a50de21ee42fb8be9225a2d0a16cc22b08961124045846317c108ae91c808b8136018c234846508ce022c0d980f905b208ac9148bad118a27ac7bb83e100de2e042a2856a84570b6401c846904560d7c1228b7c8457018c04581b3045614fc86583e104ea103c2b5422b80c600e404582d905f211fc222822b06fe09d42b142f9883a08ac31483e121790b6616c835b06ba022c17c830f07c20c32187c1b300c6103c186856b04eb15fc13a430d88ce2e1217cc03904890b661ad80390026026c0c8805a8587004c04d8323065a36ba045c46908ca022c1ad82c308862e8a161c08b00720a4600982930675091600981910135022e01c80130136022c0c8c323065e36da045c05b10b2036a02dc465170d00e6232803903b2016c045835b170e016c42c803903b2016c045834b06b6036c23388e51709022e02d803900c611a423380a90116064406d88e517410646031803900b6114c07c83b50a6a0c6c29e856881531f1c07c925a811739ac045856b14fa398c8ff80da8117114c06d8a7d21b2123202dc46908c62e9401c81d90152016c031846508c60d2c0458191245247d456b41918152118c1818e8d1591022e1a5834f069a00e40ec80a9017a018c0c89229082e1064045830d0606091416182910afe34f2161c0a9179a4702148c463173a018c2a781710c220a444aa4245817a018c2a781710c22118c1e0846d11062e74280895483230d2c01c81d9015202f4031854f02e218442318191078248e41818245077e15fc5ce850107ca2552122c03903b2118c05e80a903220f0410380130526018c2a781710c2203cc4aa8501173a0f8c5a98b1b0515) (ReplayFast.packedGroup 6 0xbe64ee80db05f105c606d817085fb09844ee42fb84c6164413e42f98ee2079a007c34b06c2308465484830902003c39841dd8962077217bcac31616088453c42f5868e22ba170cfcf11b50b7e5a28d85122608bc4bf42d98a1601fc41a80970d161e5428d85230c822d22163c47f058d0b562198b8685a716443d242cb956a235c47142c591e208b44e442c38ca22aea15ec0db02be0ed215ac4a50afa2b6a0e1c66d142905c63b88608829b160442b401187820b440a6801105da070c7cd40118962007401b84c5050a06dc008871109aa11e40f686bf0dfa190428580910126196c138870920e615bc0b886cf0f2a1eac00990b50a420ad42d241c3896200740a68037098a0b440db82f10386004438884d508f21afc37e87070dfe142c04880930cb609c438486790eea2f641c292a10d39070e258801d029a0b44776847f09b60cf49558bd8829b0bb417582d107823e647d48e3b057a05341978faa829b008426084b1050634e4008871103da1bf4380905f0f024a6c7d5850b1ea60dcc0e1814c857b0bac75240718506008c32e865f0caa19fc34886fd00e203240238836856302840fa8692854317040e9825d04910a061728ec683d704a48e341c186ce0da41838356829700742e5865501fe19ec0a5417b803a12b40e040b1816214fc0bd41c593761ea2098c0db1292079a074c0db0c06079a073c1ad0f6e271204ec575167101ce31086290c62479c0f5404b83fa07ec15040099c823ee4798804b00123eea025cfbb1d52012c04880930139012e00e8faf01ce00b4039804b01d219ba004c4e10011027600e84ad005a34fc7d780e7013a03a433786fd0ee601341658f9d102a3e9c32d92751eaa145c142801d095a130401681b700ae138c8da876b0562416c34e812d247d03a67d784c10e12417c94d80e91f3a20547d382852532053406840e9850605347aa409d803a34fc24c80e91f3a357c7bc8517013903a69768fae81cf0b741718fa7102a3e72039c01d1f5e00b402583a10cde3e74384905f102a4a6c7d3929901a2483c02b87230e6e03a2004c281050e12b4260802d036e34fc098876b0d621da433f87190f02419c27d81c50a2e3aa400e805900124a3c663866300e646140408349033a04ac07380b90e5104c614084ad0262145c27d87850efe1c143ba801107fa3e7416e93091f4d0a061948ea8826334fc04e8f9d26123e9c0048ea8813b1304171839b03861f32004c4ad036e0b7469f801d00b20ca400482810112143c098809d0ee61df494981c309fd0276293802f050a1c2474a8655093e48ec8c2809d1f660e441c741c38ada16ec2a8863901163022098c32900b2007425681b7097e00bc16e828501061dac8da876923623a64337867b0e32419c31c90f92302331c8c281c5034604942df813081d300bc384905f093e48ec2bc81c4801301641948281067e0d0400e81b7097e00bc14284ad00124a6c67381c30a321aec35c905f20ce03a433b868120c61e043b9876921f24604663918509fe4a4c2b98371034604942df840308110ad6294814c855f3a742868f68855b0ccc177429b87be31fa14cc35f06ba233414c8ba717160bc4597829b01f227e403781a90102183c8a1429b92ce0d7c5c58b2f05362494119901117a10a6614c8b2e85370d7418e829b05330a644fc84531dca3b0a14dc35d174e0bc414d86f70e4e0aae9078110853723340d482768533099412b8bd31dba2bea0b1d0a50362058a14bc6450c7e2fb200fc023003e381a14ac91309f2245a148c07f0132442c90740059c9241bc0f382ed1f7a041c1738fad005e077c7e18fc705a2218433786750e121a449338fb51f2e0014312836c83cf0a540f381df1de9079e73e80251df60a440f342959dfa3bec2568e7d1c2a007473e8ef906623bcc1dd85f120463baa148c2e31c290a0683a929883cf3bf47798e7d1dd612d4140832f03cd0a0625a829a84f30eec4ee427384622c92122c47f253d08ee49c8223156d08ae07281a3008e1f72108c9bf042200ee1f68363051e43dc83d803b05dd08464d789a9132e08841ae89cd14fa0fb44f1888b0fca1bdc37a868b0f222624336851b05ca26b2104c38b01fa420a0f4c64f22ad05ee2b4817b01b1076621084fd1b36216a0cac6450231064606182610c11063e47888e1045e23720c1c15f23bd05f682a8b3882f7057c2b34015802a152c92d415f82f619348488453043a014c0af86230c0a1a544a7846b0b9e005488382c506760d920afc053035e114c0af817d157a152c2d0857b00ca0c4426d417d87de018c441417b9396014a009c013041105c600982bc82bb004c2f0415b802608420a7c013208104ce0098dec8263004c40741278026488208dc0130d5d03de009817c8197004c33340b980261ab204dc0130f31022e009876c80c7018c82b80750306294404585ab013615a41aa82e8813721440c783530fa9022e03a856b233a022c1aa87d88117193c1a9910280c7018c069887101f20d9a031c0db00c6014c2d5856905d20d5451f40638ad6114c1fc406196c61f5c5b4405b91b632fc6f040398b5e16040f44013802600e404580b908fe03dc065805b19560bd46ec405b80b603dc065809b00260094234846508ce0b4c030837706ea003424792ab055d018600980f701960b4c04d802508d2)) (q (ReplayFast.packedGroup 6 0x79a0c1c18307c6370c20d8bcb01da259c5e9854f153e366c67d822d01124b0c35a8bc483db0f0423981ed17f2334c0af846083db00441e0811c81c704a4116819f04c2038c0e9821504f6182c306839703d5072e4d78967045a2a7a0d2c0f11249061653d811082b7182c30a8522829348cc0089056823713040f6410d84ce0612053c15f20022754593405f81b61aa40f3405d8c92056c113805f0dea1e9407281a904d601fc08d823d00b9017e03f864920a61b343c88a250cda073c912851b09ee063202ec15b045a069402f87330d0e017202fc15b0c921a6439b805d20a61a2c37a8795021a1e9202ec26b035201fc072822d034a032c02e909f039e1c840dc8227144a2afc336806d021600fc0a491d50d761ae482d81cb00be126c88f86630cca029c1cf41498aee13141d140fb89f203ec804410d84d606a403f80e502b608b40d280cb00ba427c0e782270c924894576851b09ee402426086c50d821bac833877504d24a5426b8149079604320d2c6490d0a1bbc3c58abf0f4a4894576806f01f648fa0adc07f0c92142c0d487e52226477408c8b7b0d6e1bcc37784f7008e1b7484f81cf0982063426b91bd0ee6056c5fd4089822202244a988c1042206945c5850b163206a486f86ef213e14c437b868b0cda41ec90580f1150e0bf47c341a58112254c58c81a5042e1bdc37786f50ec21a2c84f8791163209fc5c4864b118201fc5c583010a162ce494e81cf0cda489429189dd00d612b4436427f84222d3440d8f6f06ba00ea10bc8c1035244ac5c541a58112254c58c80f113ba0984543408982222c640d28ac7011208b4543408981fe022407e8c8b196d06960448b89044e421c66a8089171203fc1e08c8b1ace15fc5c58abd171e16444604089834a09ac1088b4d1716192417c83c1062a2b1c11380e304fe1bcc37b86ef0dba427c0448651093a42fc4608b85042e46f40e881110a1601fc85a832101ed022684f872701c608445a68b8b171a0f342b8872517ba0d745be8509011616e40448ce7092e2302044c1d10112460c5f8832182b6048c1288aee862b0be41e080ff1b0e03f466f42f984222d3407f8315171a08cc00483dd170a1e7c17c80531b010c561088b4d07d2361c6d68008860308445a680ed002206bc5898f6e842308445c58b8d09a6230458c8a870fe2142c0884211950e1ec418a89af158e0fb41088b19118206a45c586490442098413f80090dee1a2c1808110862b254c18a8b19150e08b417c43158f62114c5c788c1008e2c64543830f845a034c64f42db8d9628f216bc2d71c6238ca16bc2d705c63e0216cc01102390b3e16d84e9066d0ae60cf842d19f90a8e095806f242a33cc34f860b0e8a102a102c19d00de0b620fbc5090c8e4732084c10908b107061898f1283070f8c2d941819dc60c3a0bbd06d001104d618a8378824319340af90f0823f10bc3d041138a6246ac0e640f18022272a077d2b108ad03b60088c0a81a701fc088408795422b9c5509027169100f65728086802b0bac1a98362802306bc008803d056a41a407c86cb0a96168408f9097002a412442682a30f8a28f40e0403d80220fbc08980d301f203b41b38871007a1b82076c01107de41bc19540c78b523a12059d0ad14d1021e537825914bd00460598ad3016600440438eae8167034c70e80732275021e09a856b00223ac474981e5197e3a846708e9c802306bc09a8177016603b40c1856b028e03fc008907b063a079465f808701de3d747a78f4b0bda07dc06340ef81de39247cb8205030103be0778e371f263e24176801d248a0022077c4b301de17b4715801d2045021e0b38f94802306bc09a8177016603b40c1856b01f2051c07f82ef1d12044c1908365063a07940438f351c8e3d240088fc4810f021c7d28f871ea23d8c077c1f70241021e01283af010e1c1c00580570cf2013471340ed8ad603fc87980fd225241bc5208fad1f923ac47448fa51c9200bc1978478816705dc09a856b017a06bc05980f321e6425c1d591290782087c520906f1f9239247e38f371f4a3ac419787628167060c09a80f90ca60ce408980b3057203b40778189109a44bc83d87c4816703c40778113035e0b3c6fd846f016621342ed85dd20910ce60d782eb023d060e0bb80f907e202148238a41001105de07c82d103060b440bb906f035e425c195c0f906ce0da4483821d86960cea0c1c3f1010a411c195417785a2034c07c906f00a20d9c08983f110e202343704135826a387489d81830b5104d606980f9043a0ce41f8813502ee0d9a09ac3f1026a02341b34339843a03e40d79097010a0cae5698008843b087408980f906420cac52a85fd1ff232ec4a7432ba30e0d9210ec1af0d96005408f821d05de034c07c81af1baa213431b84da8643034c43888050dc10af60ef816a84b70af48ce41eb84b607aa108c0f9042108ae1e5822a863f15f42da4083836e020a189c583070502d605a8312852f192414b41e1803207820cbd1e70272152412640b3832e02ca18dc2850f45057628c815c82b310c40ac41e38b0a078a18cc43b18050b263ea83e705910c56253854111d50c4e1d88d1316090c467389114861f240c4fe42d593ba0b545c7430da28602540ba807d00f600041259205039207548d4417182e22772181c56d01150c0633682e512c1) (ReplayFast.packedGroup 6 0x2b3a034c0550242000202acb2d1196000c57c8bcf0fc21bc43ce86ef0dc62cd4000801b153a01540d7801103062b3c15091c902462f0c0b28427089617e4044405592ca2a7459688cb00062be45e78b3510ba217c2c68055003601a4044405592ca01b45968003166a2f3c000814715f2232c00d831d153a217442f80d30fc21bbc37186f70d1617040d4921d0132289400e803f00f607540a5865900aa092a03dd2051a1204b432c406d953a2cb4465800315f22f3c3f086ef0dc61bdc3458b350002051c0d4885d10be163400d806900da031405f807b03f248146848175243a026401f865880f708b43f086f10f3a1bcc36c85c10c9217dc21386bd040607440e98c97159d01b611681e680d31f8437a87910de21e7437786e30dee1a2c37987370b8219240d4851109f22bb42fc851f0bea44542ab85530c3214142838fc1061a12843b486b30cde1cf43b9806d064e01a4330870b0d920724125824702ea05cc0fc8c81013228940528385074900060018af9165a006c4fb89910dde1b8c54e8001179e01ec05389648003006c596800315f227dc4c886f30dba1bbc3718a9d00fa2b3c00080c183a243d44b280db032100064fb88cb0036000c57c85e9000201bc044864d165a264437986dd0dee1bbc37186f50f222a7403e8acf00ce1c9c094885d10be092484285b90c2a17142e48bc3046a2ddc4288ba5145e45040ad84ad22fd01f609480e304420a844b28da900fa2f3a000ca9d165a264437786e30dee1a9437986dd0252232c0d481570186259403d8bcf00022b3c1108da900fb03cc5dd400193221bbc3718a9d0dee1a9409481a902ae030c4b280c10d16217442f90f503a209240b785c9000101ee09488c90542074408f40018c9248745fb809500f601f40e480012351047e87a8ace80072a74596800301fe08b408f89f701b6030c0f3411f82724644126825325c62752001c11f003604444b284ed13ee0b4411c8b2d119606a42c6850b153a09848b0912b12c21bdc37784ad0d16427c001866d031a14c2001c1a912c212b403f850b0c9208848ee8b7b0d1e138c0df81bd0006135a08fc01b165a232c0888a9d00fe2d8c324811f12ca08b4321411f96c606a427689f704c244b44b086f70d1619b417189af20de2b3c1108f86821b0d6c04440a781b6043200dcb2f003609fc54f822103962b4200dc8cd00362ef40c48bd1023e1bdc3b081a101a6029a0d0cbcb078a085a053c18917a2047c37986dd0dee006c5de81ed04d6233405389f9033a068488d8b6510362b4407591bd01ee0744094812b15f605145e241a183122f4408f86f70d4a1bcc3d3864503da006c5de80a713f223348188a9f150209840f48427088a113c0d2418983da006c5de88cd014e27e40ce8a9f04c206840c48c0b07de12242d986cb20962b4486480eb15f6383413b4189814e27e454f826100362ef45b2818917960f0c62641898342029c4fc8a9f04c207b446681b307da0e540e080890d4601bc0c441a183da006c05381a1179606cc53e83ed0ca20c7c10a8b6505b648b46194215981608462d081988037006c0f6c0a70421006e05389f900363ddc2bf836b01e62f4c0d0868d17962f14147827483432f4c05387d113f103ce1f38dc28037233405389f9033a2f44322811f0dee1d84393801b02fe06cc5e581ed178a1f440d0847b17a60f3c21384370ba22d9421180f3011107b60f68bca80372f4408f86f7014e27e48b38bcb00361f445e9401b97a219143b08bcb119a029c4fc819d034211ec1e7843716ca006c04441ed8ec2029c15c89f88383029c4fc88cd03d2103c2a28427034b2f146ed8088823f029c29689f8814f047c4b380f91796233459781a9014e2f4c31f81c1084e11ec3b286f903da069441941ed823e259c0c1c011035e2c4a08fca9f165e047c5b288cd008e029c1878bd2814f047c5b28453014e2f2c5e883cf165e2f441348cd4823f047c4b380f91796060c5e98b2f03da42b410a919115f5060e597811f12ce00440c18c0b17a1060e466811f12ce03e45e581ab0382109c31e847b0eca1be437d8a9e823f23340c18bcb08a62f4c5978a9f054e2f4408f83c107ba3b345de411f83062f2c22982a715022cbc5e98a9f23d61bc43ce826306be022408f8bc5088e401c30f8299226d0a9e59781831796114c5e98a9f23d61bdc393865107d20d7c803835d01122f145d38b970221060e23980ff165e2a7c11687fd19aa2f440c18cd283832cbc46680f9179606ac00881af0c96070404482a7178a10a423d87650df223344f28afb042a1e92153c0111a5907060e080f9179600440d782a71a5a2f12153cbd3119a06ac900842b0eb21d6c3b286e30f3a1be48098a9f02ce2bec91191bb0f41085612a8a9e80372cbc0e089f917a209fc25d8cd5210e109c21683c1078a1bdc5e28bbd0e4e006c079833a8383115410a4189a0a62afc08840f386b22e9c17882aa803743bc07986b510b627e4185801b0872070415f8bd30612062210bc81d179507a610b88cd035203e486c8a7d03d227e45b283e1177a0be4037808914c60d6c13f833b174e09ec1788081054e1bdc393834485f3233410b8bf7022109fe5e88269845e2a7a10bc64b0c8a2f2c53e8bd0842b00440b54189889220640c4918f077905e60d5882f02f2305a108c0db19de)))) (q (q (ReplayFast.packedGroup 6 0x30641c85d10ba617ec2dc815f03a2030453e80db012607e43048203158207c425c80270c521634147906f001a3af41cd8f8683a3174c0af81ed03a2024e06d809283a3057c0f685d10ba616e431481f901b618241018ac103d607446c98920840724bc06189b283a3074410d41ed8ba2174c2dc815f03da37a45708b2b03d642142758ab881832cb45e18af90bd227dc8e4908501822b3a0f5c1eb239227d20f6c6290c9a16d41e0881d0eca1be40af864b215a33540f681a483f3095413089b283db08844d789a4834b266c0d28a5883d331d445941af833a06ba03dc5ab00f507761f782c8837706ec158417b836e05ea0eac1a3042507260e9876e835b13e44a1417d850237d204cc271041a083c04c40e782fa4a42050c7b7035a0284073405f9146017a0bac75d01ef29e400d889f151e22fc53440cf8e8e2ce205ccfb71b2e40f42cd903681671ef40ba91d8814709c403f80b8814306a444740938c0637a4304407594ce08b407b401f81d20aa40c0400d9cb2024c03a8e4b003e49dc72980b1001a4c246088e511c9a38b41c98e24812701d47258e37004e49dc729859f0126395472d86070b66178a00fc609003e024c70180751c9602841998e4f09c2381c72a8331004e12b4663867b0d0638a474a8787204649f43da85df1ca2443c72d40a180ea41ec725409380ea077c725407580ea394c0138e07004a38dc0ee8e2480eb024c03a847f1c0e02840598e591c9e0cbc05140759c6e024c0678e5b00ea07240e980db022a452c0cc8ad307de018a0e4ce07004e12c472a8b710e0e1a0c19680251c06333c71440cf9caa009c2588e070b3211c43818789106238b40e986091c0607fc4cd40b39c0e0c8c02c81d51cb1028670387af1cb1024e050860903a638b40788e372466035c72880ab0126396c12d8d3702c5028605e816b0396051c71b802709620a4c0598e5b25c638b405081f1019e3ae418e81c8816702f40b5847f078238dc0ff80b31539075627086fd0e023a543c082ff17e60fec4b541d3a0ca00444bb4093804e16642ae8e24809f0a0c84783ae801b0b448378de4801712b41498de5075e1bfc3ba800b1c6e394c6f18e2480170a4c6f280ff023a0ebc37f87750e061d0c3c487070d061bf43958025065e12b402784790126002c006802d1e5e332c79f84930b3e139c26c8491097a14648be87c103a602f47a386a701620dec3c641d387b615640ae87590985072e078805283830b5c7bd8f7505ba38ba0b1ca4512762ae41118a6882a714bc299808a819312b400e886c81770ca404440a3866a0222013c0271f25020e1ae8162804f020c7ea8ffd03820124304802701463fc414e87070cf2395c1a18f42814701243048ffd0106028c7ea8ebf02a600cc7af40a39d7e072c0e08ffd009218240418fd5004e11fc19a8fe700b20a7437e87070e023a543448781230a0fec05180bb0192051c22d85df17e502ee0248609020a395a051c0a3014202ec7f641cb838202220e4ca190d3507067fe80831faa0cbc75f4083a4ee020a085c0590146469c93e40839cae012408e8609020a18240ef815302d623a2024ce571d7e00747fe8f43005a01247f3875700b2020c93b8ff10216070416882e7009a3f8c33784c5059e1c2474a82b31fda46141c883fb2571070683780839ffa01243ab8fe71cae3d0c0168ebf1faa07047f8808305d6034419e928f1d2a1bf43d740d186c619c41b340839faa12d42708059050e395c01681b7003a3f8c34d83af0dfa1c2474a8655010641cc8c2836f0a4e0e448658fec8093395c7fe8f43005a3afc00e8d5b05e20124048809325da3f5414184b5065e07047f881c9075e11e437e80ff02061c240e58fe30d7e2f6428780d112021a720e5c2eb06961b4c48d41c99cae3ff47a1802d25da3f5475f832f03823fc4168869b06961b4c1b38485090e2b4c52e841b04da0a220e0c10b0eed012602492ed1fa9012672b8ffd1e8600b475f8293096a0cbc1d082d10d360d2c369804901fe329a05dc0bb1ee106fe1788290837b46743ec41af80de465a0d2c19f0dad053e31f81a904fa1bdc393868b0a12451c3f18a71092e43ec03584f50f7d026e03f809b029e1b441058530811f14d4047417787ea05da0d0c735197e1f4a0c8d06f01c206bc0c89065022a0b9c85f814b022a077c0bf814903b206bc8328a7d056a1a5401a87c91101064607081150b65063e1728b7a81c341bc60580e120de03b40cc40e1a0de0fbc2d040df81be03843314085810a0fc400441898f9218220c1c98d0c5d060606d814303cd003e168800f00a105e64be90ad128d05ce4b98be3163d05be4a980c313b905963ab8cac82b713e41884157808e05e20a5c62b04a104be27084bf050a12b43b3802f050a3a5432a849f025e461209cc18105a904de17982a281f7015c07d8d1e82473b4416f80c511f617944514121845e257a08fca5f227a2a9a07bc27314cd03ce974894681c70a544a940d381a6238411088de81a708b411189a6818b04dc0c782310589029e2b3919d0a7e12aa052c35f12a5026607b86cf039d01b6202925f00d901f62d187ad0f3501ee2fe856a80db2f9c47f40038a12000a034ce5d04f1015628580038c82148a000ca9d00062be40348bc3000201540af801b165a232c0d4825522561bbc37191c90486) (q (ReplayFast.packedGroup 6 0x54c222844f012a079c49b80c500ea05640c38a69046224fa0c3c22f0466243a04ac45300be0d740a9847f012e180c0c080c500ea08bc119809511f50606677800900462474083895a82fb054c23f811c82a7193c059889482a32cf455040219f0e3e547a7802102a1026e2d388ee8133142c03f82710132026a095c17b231d043e05987c881c30cec0754097889e025a06fc1b301c20fb43288b69063e213c0a940bd8dde1b8c37b868b0cda2afc05e91608057191c795875f0f22414c3ac86e3213e1d94095842d035609c428585e500fe028c0e790b5253a1aac91292c90056130402b806b095a037c05e40e584660f34072879f23f24b54087417b82f617f400081bc82f70cd41a6900b088a0d920a8c4e302a105b655584f9155105960d6894682bf22144c0898312fa0e6447e4151896a21520a4c6e50431048685b8566821706d41ce40d9869e33e2066c2e9037a02cc2b440b98c96063c66a407580ea299c0908938804b00340138f911ff618240668fea8047391c0128e390046388a03bc3291ef900960128e46806f0d6c08940258526389c7028e39004a12d44da87af0e0201dc00640239c0a06dc05c81e7004641bc83d81df05ce0ccc7218e3b1c7a0544142803700b213840858e3f041238ac0dd800c817349dc004906f03a60b441738e2b1c760e4c0a48e3e8063077c93b80b90012057c83d803103ce05ac1dd811d0b2900c683781c902ca00440c8835f01b2159c00c831300623c3c4fd416581b6014c0b340b982be007430385eb02ca1d2c00482e5003a12b40bd80b91f863d5c0b6854282f716cc004801d095a05548118f5d0b2e2f520b2c4ad1e66055419890231e49057e0ef8133801a3cbc099927700120b9493b800920de0b9c0e98f891ec20e4c0a48f8c826705ac1dd9277023a04244744051858e0142089c113053e02241b181b301f230dc1a78198824b00042d941138366168407c819881ef05f40b240eb864a0222074c50b00fe09c40d58cd7019e2c5c6b780e70eb21d9401f8043213e42d429884e300ae037c70f80e90f25037e09980cb252a037c35d40e980fe04a40928112818f142c03f86470356125c37484390cf902f62718057003a01342e5866f0ce641e43b3807703b6402205dc0e503a902ce00080c6812f1dc44ee409590ee113c2228953121e06bc8858b968127250c4a0887911ee1fa43f5892b0c8e07aa000c15f0c9a024c04a8097000203dc0e88de8800302ec21380eb0126193404b818708da15fc2be82350ac2057c0bd8001023a03a466c8180800315f42bf817b1f2a009c21380bd01b6077c7c3801b0002146466c85cd1382002c059417b82c6077c0ce90cb0f8e05ec17b86cb1daa1f14212417b85a205ea0cec11d02c505ee166837c81d7024c32686050c9a057c0498095012e03ac07b844f01121114213823503be139417888a51a8a088455788a7159a26ac558913f227903de0e881f881d7024c3268097030e15fc2be846d046a057c45889c115722ca40ce826f01d603dc53e83950366077c2228089165604ac0bd835d1642006c04085091a2105ee585815385b6014207bc16301d102ee049864d0c09025e049864d01ee158400d81110a26140c0af858d0bbe069405d8097014200048b185cd0cfa179435592c922222c8488f8497095a1384949915f09fd025e05d81a50ac2006c088851302a622c4590819d00fe05ec04b8fe90d0a04a4095872115c22cac88f8445070105ee2b081531162144c59080bb033a0694088806f02f6022449d844f06be298c585833b008e06fa0a9c1a502be054c0bd80db0d5218220bdca7d072a077c2228089201613920a9c0bb034a158400d912d0dee1a94088852b0a26140c04a854f02a6424c0378089118e0e5457984cb12b5054e89686ef213e42d40dc853100fe067c37b86a5229e1c9c34586f90c921f8c8a38a71223e125c87d84e300d6019c143817b0636044c2b985c503ae054c29c40bb834a158400d851302be22344e089e71d9206a4526864904fa451c45f89f70dee2744393835f0176447a0d2c56100360444289809502be06944468807101227044f381a903f219240f589f7118e022448e8221045a26ac4d788e883d715d423d41a58ac2006c0888513012a057c130883f1bd221044588b21034a3f9400041a59162231c3fd808903d62caa04ac0930ac2057c326899b113e29a404a825714b207442898a8f0036181421381a5118e1fec0448a9b03d740740d741d1846a22920d2ca9d105620a444f81111fca006a04aca69113e024c3268095153a293407bc4270c0902560af899b01ee2a6c22281a5012a02220d2ca69003644b437b868b14fa242c44f806f181a29ac023835d14f103de0af899b02560fec534889f003644b437b86a50dda03dc90a8089118e113c0f58a5881ef057c74d809586be0d6c07b409382be17ec2e985d10126266c44f8a59153629a412b81d1153a29f406d890b0036182432481a50dee1a9434586ed03d63a6c0a8835f14f2011c04a41eb84ae04a490a913d01120bc4531833a83a3024c534815f1336174c52c82570ba22a6c44f842d1499024e2e9815f012603060fc8de88127057c04980a101821b8c37786e70ec2174400d8001225622c489891048127030437186ef0ba617ec0af8a7d0336024c00d81f92255) (ReplayFast.packedGroup 6 0x227c009891d0452206c4c7402f8b1a004c02f80030056227c46e915b06be1de2001c02b00260d7400980f90056017c001891700ba2a5a001ca8f007e2a8431f8059028e00ac168889f035209ac040801b0fc6451c3d284f90dee1bbc37a868b0e4e1e445389135092e000c00e802f10d2331c25f867b0e120acc2b7815d0f3d01561af8a8a807f18fc02c801301f200ac44f81a90ca20fa41af90072412109c045803f15162a9c1798d87124a09ec37b86ed00aa047a01fc58d0056227c0d48013062200fc27c90110595022e44f81a9152a056c5424059802603e4015805f00b22a5454b8043150a13e409b889f152a06a403a91130a16285202cc01301f200ac02f8059122e017602e807786be2a3202ec01300be2ab4015889f1f162474550822707d2361c52740598086096444f801301f200ac02f80550a8e297c39a8f8b026e2a8202ac013005601541f490bf23cd00fe44f802b05a21f9448e92cd104a209c01f895280ab227c00d8055123a022202acaa1002603e46c289371a1a17cc42c890e808700ac1af80128057227c009805f0036015402c802b01f20d6c0218909117e3f3c2a3404380b2004c0218aa100560a6c1ad805d00aa227c03b8259011608ac7e78a5a8117004c7e78a5680ef0164009889f00360154324804706b622fc3d286f70d16070a015c02b0026017c0ba402b8056016202ec0590026017c02e835b152d017644f801b00862a8402a80590026017c06f891700ba011c32481a9010222fc1158dc702762a94152858f0ab50176009889f00be0d6c14d8a9704562a9202cc01300862a8400d805f00ba037c02c8a1a80bb010c550801b0026017c44f805d01c6227c509915b130901760218aa10036004c07c811100b3227c02e801280ab010c550889f0036004c02f805900aa00ac53b405580aa004c02f80431542006c324889f0a1201dc29187970df228443d2805d05c2378203bc055120a2084411801300be2a0c0218aa10036192444f803f0f4a378446d8fcf00b3038c508403f8102142432481a904d61bdc37786f50d161c9c3c88a71069247bc01f84bf09ea13c48d884d70b761dcc04587090ae60aca02ac01300be2a0c0218aa1113e006c0d480ff01f229f44ca8de1084e21948ad83110dee29d427a868b0e4e424c1ad806b14ee14240408a7106921efc87d4043913e006c0d4801300be015404a80a3104229dc2848081008603fc07c89951bc221948ad90fb0fc6227437b806b00ce1a2c376872714e244d41a492610cde3a54097843300ed010e44f8055014629dc040801b0a12208441180950b1a19240d4826b113624143f287ef0d6e05a488981950de61bdc3778043007e133c26684f10e6e1c9c89a805901ca48ec38583f706061da2051c0550b1a227c00d8c3d014624243358adf11fe03f448640a3802603e400d8095113e134c02a81a9109e028c56f899904ca258450a40a3913e2a443f3899c812b015444f801b0026017c5b48a97187a2b7c48b884f154901562c6889f0036004c02f805516d230f4269891701f2268c04a8183040a0d6c54640958026017c02a801b113e2da426981a912c2286a02ac01b0c92227c02a87a50dea1e440c28a7880ab163444f801b0352004c02f826500aa265446d80f91f9e226c7f78dcb14210156132858d113e006c009805f187a134c04a80f9030601543c787a7109e26746d18410812b099444f801b0026017c46e85471f9e025447a402b86b6004e44f8a69153a06ac00d8647022200ac55191530b22266c3d287e502ce004c2138afd02d6074c0a2402b8056072c4cd402b81662a84777801b0222142c54e81ab21c620a44158a690c8e17940158089153611248c780a304ae296405e815503d502f603f86470232039c31a83c103a60472051c5e50a1606ac87187fd00fe42b4895800d12c21fe4016859f099a133c05e91dc813303c4451816d194d004e8588759213e1d843b2850b2222440432385650d5642d4298801d01f608f411f80a3002602640818593046e1b7c94a403d81662ab4132803d09da26820b6c28d1da6074c2ea41598a1606a4324827d0fe6258437784ad031a200a0a9d2e31da5054602f881b15a904de1f48651203241a4066412586ba2a5a071ca690c92038c1b4811307da0472071c07f0a16038c02e81251fde2c740b68a88824b29a40d1812514fe29d443380b316d1017607181a300fe142c02f8a6900ba04945418a7523b61b0c889899511b6246c0d890fd03a63b4a092ca251d8a414202eca690c92017c071858d00fe3fbc512813b0d0a414c84f86f5083642d43d2805d0fa6290c6c38cc31ec9017627c805d1549038e4a9850b14d202cc0d4891701c6219c8ed86c31222049446e409586d2017c2858aa10c8202547ed87970df229a487587a50c0204962a380978362072487e409581c6218c7f7407d86aa145202fc05f02a611fc241845320ee152c06d405f82fa017c03e81e702a611fc092831680fb054c23f8125084e114c04b860319de05444a484d30d52195c61e83170fca1adc37b8619121623a4530820100f9017e0be815308fe1114227842708a60d74092805f012a05c430481510c0606040c380c5026e01d204ac17d08a6017c1ae8153088a113c04a8aa102a2079c49b80c500ea09840ac8b3a812b05f4229805f06ba))) (q (q (ReplayFast.packedGroup 6 0x23c009c05305a2018487e87ed01690016001804d000a249c1e382f105be22a400983c1007e25ec01081f706b201d201fc00705da017c23f835f00da24dc0258ebc8027000c0268005124e0f1c08882df018a22a4009897b00420d64156806300e9004e493805f06ba00fc036804b15ee042403940058006013400283c105da0124009835f00f9015e0118f4f09be02b47508d7b0372030c05f805700e1004e1e08049000e01a40b7847f1992351400982011d623f241978fa4800b013400280fd00d60d7c0bb406b800a0f1c07e80090222008c026819b00d60d944b7887f1b3e24b4285864900fe046488980310d6d0016001804d01520d641af800501aa33e4085400586be0c7401182d103ce018405a81f5040201ec00280a7016e3da47938f6718863d8a053c1e704024bac758400586be0024173906d014e001203dc7c900f63394958880a8153000c026806b01b60d9416881e700c205bc05480b503ea080415780b7000a24b43e540b58046009c0568ea100623e52054c0a900f633944ac84ba815301bc750406b8222000c026805f06ba01ac06d806080d721f4035807f1d4224cc0ca8ce4809b0b4407f80a9016a0f041f580f10142000c003811101820134103813500960034013860903fe3f640e28f46809b000c44c8c9b149201fc6b7850b16722c5c06780e70eb212b400e909f0a6200b4260804d0cde19e482f877b252a089426b40c185da02d205ecebb1fa2002c7f940b58152047416c907703a6052456940af84420562054c0ff05a203c400180a90782012417680ad040202bc7d28f5d1f923ffc75840ad8046009c7ca8d451f0e137c06840a9800603c408e80ad0152072406040ad81e2000c0ef80ab015a02be09080c0815b0474078860703921f22055c133004d02a675080271f2a002c7c340a39272088448f409f9c320a3a030c06103cd02461318255115901f60a186a919de207c301407b92fa099c476407390fa23c44bf8983128a053c4af406f90fa254c03788e111e62de4476406b90fa254c03788e111de24744734017802e006a028c2d106d20d8c028834b186e03da000c5690002159a033c10502c901764928ca700ba17fa02cc43900b2097c03940598c8e01fc138843923a201cc35591d90eb204a4035806700b22032039c50b00fe21cc3558565220a13c400e8759213e073c0e6802d1db21b1c0264063854a031a030c009020e008a02dc003018608c4024c009000e079a010c123126d006605781e500e640ba00bc4f916d10056494892322a6237a008ce73052e11745a04007800e008400a801101b6005c1f983ad14a60d4c1b340118042006400887c7002e02f4263804906a60772024c3f105820d9a010c2eb002d006600881150331005600c8017014a001e00b82eb004200442438017009200540034049802e008400880a90a6a121c242801906b6324c05a4021802e02a406d83e11f96044a00cd061002f49dc0e9805b2466028c055801701b6058452981cb011e00642a6802108fe4a02010c35d06b2036422b80910489006602d801701b6072c05180ab14a6096c03d8d9b00fa033200bc1d3014603d405580ad0032016c919801701b607640e58bc10ad615a40d885ab05d228fc94087c306b20c9416581a108ed005e0e980a3002e176c02d800300c2027c010804900c500862f5802302ce0082051c05b01ad012639d804903e6003479492b71ed9018e39d8049001a3f6495b8f4680c3072c06d405b80c2004402d811506b22942030c0610022016c1f5811506ca06640c5834f01460382030c2ed00b741bc001805b03a60a2c0e081ef0d35016e0e98e1d00c2008c0068ad30166016a030c011022a03fc00180cb07da02cc0cc806100b6018c7a08d591d1217bc264845e8197004470e80ff00062b4c06590e91362009c6ac8f951a8a3e1c068c4ad08f1032e70e8ad301fe000c2b5805b1d1217bc6ac8d4508f102f61a98db4816b03443a6826d0e610296175803a81470d641a78d14813f3af439d8e5c806f027c1688037109e027c0d980f900be069c168811d21ae045c3ae800d0d36009c05a8dbf05c60d6c23f841f02723f4a04fc1b3034e0b4404f811d0b3a435c3a688d505161a6c0fd8002813f06cc07c8a50812b00341728026812318a4741408b961e0f440794081938e01744c34077968e289c02ec07f019d016604880cb0202027c67b40559c222ce2021c8931026204404e8a08807f206c95f85c3029100f601382e320de3e1a01dc367043a0da2017ca6d03fe1822015c047128a22fc4af401382f6117a001ca69002600ac001835f0075000e00d8649113e00bc001802b0026017c3f287a51b0a089c1f48d870ab500ee37b868b113e000c015801300be00ec4d18a8d035e049201dc02b00261bd43c8801b000600ec4ee900f00b100ee00d889f22b60222017c02b0026017c0178aa1007a00ec48b403d807a00ac009802f1542000c44f803f11ba456c052403f8056004c01dc35d06be00ea01ec013005e2a84001802b113e017c5568913134200f41af886506322a2a017c0030056227c009805f005e2ab44d0835d10ca2a5437b868b035e0152017c58d0056227c009805f005e245c0a8835d152e247403b402f805e00fc0218088807f000c015889f0026456c01f805986ba266201fc0030056) (ReplayFast.packedGroup 6 0x2e40b888712da002c1338b47108a211c0f5400b938e20043ff81ea801300dc00481a71bca001c2b5802e8013003401382e3135e41bc34d8de5014a001c60d845b0c1204fc0f88f6c800b04440018001000a002400580530261002e000800302220014004800b11b6276c04b8241001d002e5b4802300363a840138f951e9e3cbc0058031099e13c40dc84c10b1a15547c3804f07fe3e5a007c00100362da431d81110006236c13192b1162220f4457883b161e07aa005c0231d42009c7ca8f2f0062007400b811b1f0d002600d891b113603f40598b69004218ec004887b126a253413182d28013090400d850b045a2c4441e88af107600a443380e8800b000c000800500be00240118011001e011c00580970fd9003e02f8887012e024445b825d11550026002805f0012000c000806d001e07f4025800720de04f2007c00f0006002445488ff01fa044403f801305be142c1e3800500be009c2698983128a00ac36184f912ae0c1c182886a801f000c00488a911fe03f4088807f00260f1c002805f00da0004006804b0e76002c3f68007003241bc7e7800e802736141188047166e00340fd802c800b002400180010482001401180110026014c00a802503d2251403c8942804b09843d98193013623c200ac241008e005486788b500b6222200ac2610f66064c44985a71121004e00280230012004c00a8a4b02bd001612080090222000c00088ff05be0014454897b01fa142c02390e3129625143fa87f7013a42b412a89308013044400180010166002420d8021004a008c0088033008e00d44684033801600cc3f6403584ba098c44388ab006706c427790fc804b02cc0128033045a3cea019c947044224a2016c3cb01750096492850b194e01fc012800d004e025402382dd005a246449e8cdb229a08ec39c879115da0432016cca7001a011c49288bf0d86028c27c835b12a5009613380d3036241bc5e0845100a20222010c153058500260598111048200240118013002a21f44a3897d130201fc00fc50b01721ada00ac04711b2175c45b40138002004401182410222000c131825d00261fb40f489430fd21fac049801f10f9004e13180471161004601e8022801302cc0888003001200440098015128e08840b68928802b011c11688b68027004412080b30222000c000801310fa0054131825d0fda07a44a187e90fd6024c00fd2b10116027200ac011002621f40208045022201fc00080030012051c12080b3004e025400a81e912861fac40b89c3122a142c43384d100aa2c5c3ac8d1f0cb2427c3718127025a071c0e7401582da2aca009c011000604440048047013100460018111001202cc0068011002621f43f6894712fa479c25483c1217d004e1168b43116e0f4403b4011800600340fd811100120904059800104c609740088817002621f43f68943012601fc958808b019d004e60b83d101ba0a3402e40118bfe2b8c2c0814d043e3b4c0f081e3208617546088038801302cc0048013001a025400881788027221c4cf800b03f6205c0ab4009816600240098887008e002a009c0b30012090404a80110026250447084390d42024a009c87d048218fc8568ab317ee1e944bc814d078e01bc2e3830712b900460238105194e264c3044009801a098c443899f0016099c1e88080800b0b7c4bd88a9124e01fc07e894b019d000600480050166000400390bf0b6602c400882ef24b60ad429a8569013e0c4c76a87c5253e03aa008c001000a000c00385b3217e02cc0048c1102963b4c0b18a2103be02aa000c00501660004008819723ce15a44ea4011800a00240018011000200541f483c102d6109c2ea80b30b1a0b44088828d0026026402e89250bfe01fc2858b391aa221cc23a8759095a007484f8531005a13040c684d704464302009c1e71442004a00ac5d5016642fc2d991e725c6325c0b182d100c21fb4056400180060014059800900010046001800500120af4059800180220f041f48015049e4ac422d8035003e008485b80008043012c01240158f92062430190ad0285004605982d10b6641a42b480cd02a642dc32887c90312042405a860304420052005cce504c609844794009800a0fbc07f858d05a242fc076800903221b2c129810f015a003401380bd001613040088ee1209a0d0a008cfd701923aca005cf451e72002c74540099816001600280090222013402980110782000c49388a905be001c03f850b02d60f1c036803f084e0cd4025824112f621bc88889370c12436c0334011800a0024088804d00a60b4447f82df0006081c28588a9078e01b407e807f05e20084120801112f600cc067847d162e07dc6a88759095a01d484f834b039e06343328599205100ce00882411b3e0bec0b9402183620d741af808f01050026001804d000a014c0a382d100120f041768007009215ac00982011eba3ac47e480331f49004e6a280568013000c026800500a6051c16880090042018c18e801300ca01a40e48b030fda0f4c0434069804e3d3c7508f951f0e12b492e406583be02ac0e48a208027013400280530ca6000c16880610baa004c05a87ed02fe05dc12785d91e2d018e0108009000a0d94031907b05de24b44ba82bb056e01944254063809a000c010800500a60b44030816b016a03bc3f640218006013400281b106ba)) (q (ReplayFast.packedGroup 3 0x26bc17a80af162220f441d80591379002600280f10222000c0008009002200dc050800b0166069c145803b06ce109c042808d028226dc2f4850b21c612ec73089c8801700040048011000a03c43e492b10222000c443807f0142267c005801f1415002600280f10222000c004805f016602840d3800f0026005434b8c9b0a16438c5984015a2760f1c09585a8802702cc02f800501e20444001822f04c226e4502902514ca010a007c05f0bbe000400680270d3635246f2884905c60d9c05284ad18360cf48358fcc8013001407881110006000400487c92562003c01b800b8142002c4cf400f845e088450689af0ab5) (ReplayFast.packedGroup 2 0x8003000a03fc0788009001602d44ed89b1204a1b2c00390d680170014078800d001602cc00a8ad2801b00345698ad9000e2c1a006c1b307da084408e400b800a03c400080030012276c0068b690222006c28580a1001621d45698867078e162458483090bce458c690400b8142000400d80ff0b1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26362 : (runProg 6 (evenMask 217) (s26362,get4 s26362 0) p26362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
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
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [27, 34] [30] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h82 h84 h86 h88 h104 h106
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4147 u96 96),Z7736,(R u1 Z3 1)⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨Z2303,(R (R Z5955 u68 68) u70 70),Z2303,Z2303⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6712 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4747 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1659,(R (R Z5548 u90 90) u120 120),Z1659,Z1659⟩,⟨(R u104 Z2494 104),(R (R Z6094 u70 70) u118 118),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3378,(R Z6891 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z567,(R Z4967 u90 90),Z567,Z567⟩,⟨Z1897,Z5698,Z1897,Z1897⟩,⟨(R Z2779 u22 22),(R Z6330 u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3635,(R Z7118 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z743 79),(R Z5055 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2122,Z5791,Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z6560 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3813,(R Z7602 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4381 u90 90),(R Z7768 u118 118),(R u1 Z39 1)⟩,⟨Z1395,(R (R Z5456 u87 87) u96 96),Z1395,Z1395⟩,⟨Z2344,(R Z5994 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z6747 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4825 u72 72) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z5570 u42 42) u90 90) u106 106),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R u49 Z2524 49),Z6139,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R (R Z6971 u70 70) u92 92) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z4984 u42 42) u106 106),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1930,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1930,Z1930⟩,⟨(R (R Z2883 u24 24) u40 40),Z6436,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3680,(R Z7171 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5112 u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2212,(R (R Z5817 u42 42) u106 106),Z2212,Z2212⟩,⟨Z3092,(R Z6595 u118 118),Z3092,Z3092⟩,⟨Z3849,(R (R Z7649 u92 92) u116 116),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z148,(R (R (R Z4527 u42 42) u96 96) u106 106),Z148,Z148⟩,⟨Z1464,(R Z5511 u90 90),Z1464,Z1464⟩,⟨Z2372,(R (R Z6023 u68 68) u118 118),Z2372,Z2372⟩,⟨(R u63 Z3269 63),(R (R Z6824 u68 68) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z465,(R (R (R Z4869 u42 42) u72 72) u106 106),Z465,Z465⟩,⟨Z1808,(R Z5607 u96 96),Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R (R Z6236 u83 83) u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z658 79),(R Z5008 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1990,(R Z5748 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2947 113),(R Z6474 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3727,(R (R Z7349 u83 83) u94 94),Z3727,Z3727⟩⟩,⟨⟨Z936,(R (R (R Z5141 u42 42) u96 96) u106 106),Z936,Z936⟩,⟨Z2242,(R (R Z5842 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u63 Z3128 63),Z6655,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3883,(R (R Z7683 u92 92) u118 118),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4660 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1512,(R Z5531 u90 90),Z1512,Z1512⟩,⟨Z2401,(R (R Z6056 u70 70) u92 92),Z2401,Z2401⟩,⟨Z3324,(R Z6843 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z517 15),(R Z4910 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1833,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1833,Z1833⟩,⟨(R u49 Z2706 49),(R (R Z6282 u83 83) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R (R Z7032 u70 70) u118 118),Z3585,Z3585⟩⟩,⟨⟨Z710,(R (R Z5036 u42 42) u106 106),Z710,Z710⟩,⟨(R u104 (R Z2078 u72 72) 104),(R (R Z5769 u42 42) u106 106),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z2992,(R (R Z6526 u94 94) u118 118),Z2992,Z2992⟩,⟨Z3762,(R (R Z7567 u92 92) u94 94),Z3762,Z3762⟩⟩,⟨⟨Z1273,Z5161,Z1273,Z1273⟩,⟨Z2275,(R Z5860 u120 120),Z2275,Z2275⟩,⟨Z3182,(R Z6684 u118 118),Z3182,Z3182⟩,⟨Z4052,(R Z7701 u94 94),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4163 u42 42) u106 106),Z7743,(R u1 Z7 1)⟩,⟨Z1343,(R Z5190 u120 120),Z1343,Z1343⟩,⟨Z2318,(R Z5960 u68 68),Z2318,Z2318⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z6721 u68 68) u70 70),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4757 u72 72) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5555 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2503,(R Z6100 u70 70),Z2503,Z2503⟩,⟨Z3395,(R (R (R Z6917 u70 70) u83 83) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z581,(R Z4971 u90 90),Z581,Z581⟩,⟨Z1905,(R Z5708 u96 96),Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R (R Z6340 u85 85) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,(R (R Z7126 u94 94) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z747 79),(R Z5093 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2131 u106 106),(R (R Z5798 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6567,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3823,(R (R Z7634 u92 92) u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4393 u42 42) u90 90) u106 106),Z7790,(R u1 Z89 1)⟩,⟨Z1401,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1401,Z1401⟩,⟨Z2350,(R Z6006 u68 68),Z2350,Z2350⟩,⟨(R u127 Z3253 127),(R (R (R Z6782 u68 68) u85 85) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4836 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1782,(R (R Z5581 u90 90) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2537 113),Z6150,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R (R Z6977 u70 70) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z621 15),Z4990,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1934,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1934,Z1934⟩,⟨(R u49 Z2917 49),(R Z6443 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3688,(R (R Z7321 u83 83) u94 94),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z766 15),Z5118,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2218,(R (R Z5821 u42 42) u106 106),Z2218,Z2218⟩,⟨Z3100,Z6608,Z3100,Z3100⟩,⟨Z3861,(R (R Z7657 u92 92) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4564 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1470,(R Z5517 u90 90),Z1470,Z1470⟩,⟨Z2382,(R Z6030 u70 70),Z2382,Z2382⟩,⟨(R u63 Z3273 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4884 u42 42) u72 72) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1813,Z5621,Z1813,Z1813⟩,⟨(R u113 Z2634 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,(R Z6997 u70 70),Z3525,Z3525⟩⟩,⟨⟨Z677,(R (R Z5014 u42 42) u106 106),Z677,Z677⟩,⟨(R Z2002 u40 40),(R Z5752 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6484 u92 92) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3737,(R (R Z7360 u83 83) u118 118),Z3737,Z3737⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5146 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2250,(R (R Z5846 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u63 Z3139 63),(R Z6663 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z3898,(R (R Z7687 u92 92) u118 118),Z3898,Z3898⟩⟩⟩,⟨⟨⟨Z251,(R (R Z4672 u42 42) u106 106),Z251,Z251⟩,⟨(R Z1525 u22 22),(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z6847 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4914 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1846,(R Z5662 u96 96),Z1846,Z1846⟩,⟨(R u49 Z2719 49),(R Z6292 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R Z7067 u83 83),Z3596,Z3596⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5040 u42 42) u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R Z5773 u42 42) u106 106),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z6535,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,⟨Z3767,(R (R Z7576 u92 92) u118 118),Z3767,Z3767⟩⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z5166,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2285,(R Z5870 u120 120),Z2285,Z2285⟩,⟨Z3191,(R Z6692 u116 116),Z3191,Z3191⟩,⟨(R Z4077 u96 96),(R (R Z7710 u94 94) u118 118),(R Z4077 u96 96),(R Z4077 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4181,Z7747,(R u1 Z15 1)⟩,⟨Z1355,(R (R Z5421 u87 87) u90 90),Z1355,Z1355⟩,⟨Z2328,(R (R Z5972 u68 68) u85 85),Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z354,(R (R Z4765 u72 72) u120 120),Z354,Z354⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5560 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6112 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R (R (R Z6930 u70 70) u83 83) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z590,(R Z4975 u90 90),Z590,Z590⟩,⟨Z1913,(R Z5713 u96 96),Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R Z6348 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,(R Z7134 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z751 79),(R Z5103 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨Z3079,Z6579,Z3079,Z3079⟩,⟨Z3829,(R (R Z7639 u92 92) u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4419 u90 90),(R Z7813 u118 118),(R u1 Z100 1)⟩,⟨Z1410,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1410,Z1410⟩,⟨Z2357,(R Z6011 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3257 127),(R Z6809 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1788,Z5593,Z1788,Z1788⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R (R Z6981 u70 70) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z633 15),Z5000,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1944,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1944,Z1944⟩,⟨(R u49 Z2927 49),(R (R Z6452 u92 92) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3703,(R (R Z7338 u83 83) u92 92),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z788 79),Z5128,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2230,Z5828,Z2230,Z2230⟩,⟨(R Z3120 u92 92),Z6616,(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨Z3868,(R (R Z7665 u92 92) u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4624 u42 42) u106 106),Z194,Z194⟩,⟨(R Z1496 u94 94),(R (R Z5521 u90 90) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2389,(R (R Z6039 u70 70) u83 83),Z2389,Z2389⟩,⟨(R u127 Z3296 127),(R (R Z6833 u68 68) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z4888 u42 42) u72 72) u106 106),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1818,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1818,Z1818⟩,⟨Z2659,(R Z6255 u83 83),Z2659,Z2659⟩,⟨Z3543,(R (R Z7006 u70 70) u116 116),Z3543,Z3543⟩⟩,⟨⟨Z689,Z5021,Z689,Z689⟩,⟨(R u104 Z2009 104),Z5756,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2966,(R Z6494 u94 94),Z2966,Z2966⟩,⟨Z3745,(R (R Z7424 u85 85) u92 92),Z3745,Z3745⟩⟩,⟨⟨Z1235,(R (R Z5150 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2260,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2260,Z2260⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z3954,(R Z7692 u94 94),Z3954,Z3954⟩⟩⟩,⟨⟨⟨Z269,Z4716,Z269,Z269⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5540 u90 90) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6082 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R (R Z6861 u68 68) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z544 79),Z4919,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨Z2755,(R (R Z6306 u85 85) u94 94),Z2755,Z2755⟩,⟨Z3615,Z7097,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z730 15),Z5045,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2099,Z5777,Z2099,Z2099⟩,⟨(R u63 Z3025 63),Z6547,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3774,(R (R Z7585 u94 94) u116 116),Z3774,Z3774⟩⟩,⟨⟨Z1291,Z5171,Z1291,Z1291⟩,⟨(R Z2289 u106 106),(R Z5890 u83 83),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3197,(R (R Z6702 u116 116) u118 118),Z3197,Z3197⟩,⟨Z4108,(R (R Z7724 u94 94) u116 116),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4344 u42 42) u87 87) u106 106),(R Z7763 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5427 u87 87) u90 90),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2339,(R (R Z5986 u68 68) u94 94),Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z6738 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4813 u72 72) u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1735,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R (R (R Z6943 u70 70) u85 85) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z613 u68 68),(R Z4980 u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1922,(R (R (R Z5718 u42 42) u96 96) u106 106),Z1922,Z1922⟩,⟨Z2870,Z6411,Z2870,Z2870⟩,⟨Z3665,Z7144,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z757 79),(R Z5107 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2198,Z5807,Z2198,Z2198⟩,⟨Z3086,Z6587,Z3086,Z3086⟩,⟨Z3841,(R Z7643 u92 92),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4488 u42 42) u106 106),Z7845,(R u65 Z127 65)⟩,⟨Z1447,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1447,Z1447⟩,⟨Z2364,(R (R Z6018 u68 68) u116 116),Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4860 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1797,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1797,Z1797⟩,⟨Z2594,(R Z6163 u118 118),Z2594,Z2594⟩,⟨Z3501,(R (R Z6986 u70 70) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z647 79),(R Z5004 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1961 104),(R Z5742 u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2935,(R Z6457 u92 92),Z2935,Z2935⟩,⟨Z3721,(R (R Z7343 u83 83) u94 94),Z3721,Z3721⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5136,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2237,(R (R Z5838 u42 42) u106 106),Z2237,Z2237⟩,⟨Z3124,(R Z6624 u118 118),Z3124,Z3124⟩,⟨Z3878,(R (R Z7679 u92 92) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4653 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1504,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1504,Z1504⟩,⟨(R Z2396 u106 106),(R Z6050 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3319,(R (R (R Z6837 u68 68) u94 94) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R Z4900 u72 72),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z1826,Z5648,Z1826,Z1826⟩,⟨(R Z2673 u20 20),(R Z6272 u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3566,(R (R Z7014 u70 70) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z693,Z5028,Z693,Z693⟩,⟨(R u104 Z2057 104),Z5762,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2986 u42 42),(R Z6514 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3758,(R (R (R Z7431 u85 85) u92 92) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z1251,Z5155,Z1251,Z1251⟩,⟨(R Z2264 u42 42),Z5855,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3165 127),(R Z6679 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4000 u72 72),(R Z7696 u94 94),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R Z273 u22 22),(R (R Z4740 u72 72) u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1628 u24 24),(R (R (R Z5544 u42 42) u90 90) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2477,(R Z6088 u70 70),Z2477,Z2477⟩,⟨Z3359,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1892,(R (R Z5689 u42 42) u106 106),Z1892,Z1892⟩,⟨Z2767,(R Z6316 u85 85),Z2767,Z2767⟩,⟨Z3619,(R Z7114 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z735 15),(R Z5051 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2107 u42 42),(R Z5787 u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z6555,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3799,Z7593,Z3799,Z3799⟩⟩,⟨⟨Z1298,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1298,Z1298⟩,⟨(R Z2294 u106 106),Z5930,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3201,(R Z6707 u116 116),Z3201,Z3201⟩,⟨(R Z4132 u87 87),(R (R Z7728 u94 94) u118 118),(R Z4132 u87 87),(R Z4132 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4152,Z7737,(R u1 Z4 1)⟩,⟨(R Z1310 u18 18),(R Z5187 u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2304,(R (R Z5956 u68 68) u70 70),Z2304,Z2304⟩,⟨(R Z3226 u94 94),(R (R Z6713 u68 68) u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4749 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5550 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2495 104),(R (R Z6095 u70 70) u118 118),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3380,(R Z6893 u70 70),Z3380,Z3380⟩⟩,⟨⟨Z573,(R (R Z4968 u90 90) u96 96),Z573,Z573⟩,⟨Z1899,Z5704,Z1899,Z1899⟩,⟨Z2806,(R Z6335 u85 85),Z2806,Z2806⟩,⟨Z3637,(R Z7119 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z744 79),Z5056,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2125,Z5792,Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R Z6563 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3814,(R Z7631 u116 116),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4383 u90 90),(R Z7774 u118 118),(R u1 Z40 1)⟩,⟨Z1397,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1397,Z1397⟩,⟨Z2345,(R Z5996 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4827 u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z5571 u42 42) u90 90) u106 106),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R (R Z6972 u70 70) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z618,Z4987,Z618,Z618⟩,⟨Z1931,(R Z5727 u96 96),Z1931,Z1931⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6438 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3683,(R Z7172 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z763 15),(R Z5114 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2214,(R (R Z5818 u42 42) u106 106),Z2214,Z2214⟩,⟨Z3093,(R Z6596 u118 118),Z3093,Z3093⟩,⟨Z3854,(R (R Z7650 u92 92) u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4528 u42 42) u96 96) u106 106),Z152,Z152⟩,⟨Z1465,(R Z5512 u90 90),Z1465,Z1465⟩,⟨Z2376,(R (R Z6024 u68 68) u118 118),Z2376,Z2376⟩,⟨(R u63 Z3270 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z471,(R Z4877 u72 72),Z471,Z471⟩,⟨Z1809,(R (R Z5610 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R Z6242 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R Z6992 u70 70),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5009 u96 96) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1998 u40 40),(R Z5749 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6475 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3729,(R (R (R Z7350 u83 83) u94 94) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R Z940 u20 20),(R Z5143 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2247,(R (R Z5843 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u63 Z3136 63),Z6656,(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z3884,(R Z7684 u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1513,(R (R Z5532 u90 90) u96 96),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6058 u70 70) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z6844 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z518 15),Z4911,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1834,(R Z5659 u96 96),Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R (R Z6286 u83 83) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5037 u42 42) u106 106),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R Z5770 u42 42) u106 106),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6531 u94 94),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3763,(R Z7568 u92 92),Z3763,Z3763⟩⟩,⟨⟨Z1274,(R Z5162 u120 120),Z1274,Z1274⟩,⟨Z2276,Z5862,Z2276,Z2276⟩,⟨Z3183,Z6686,Z3183,Z3183⟩,⟨(R Z4064 u87 87),(R (R Z7702 u94 94) u116 116),(R Z4064 u87 87),(R Z4064 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4164 u42 42) u106 106),Z7744,(R u1 Z8 1)⟩,⟨Z1349,(R Z5191 u120 120),Z1349,Z1349⟩,⟨Z2319,(R (R Z5966 u68 68) u83 83),Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R (R Z6722 u68 68) u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4759 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5556 u90 90) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6106 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R (R Z6921 u70 70) u83 83) u94 94),Z3397,Z3397⟩⟩,⟨⟨Z585,(R (R (R Z4972 u42 42) u90 90) u106 106),Z585,Z585⟩,⟨Z1906,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1906,Z1906⟩,⟨(R u63 Z2815 63),(R (R Z6342 u85 85) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,(R Z7127 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2133 u106 106),(R (R (R Z5799 u42 42) u106 106) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6568,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3826,(R (R Z7635 u92 92) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4395 u42 42) u90 90) u106 106),(R (R Z7794 u116 116) u118 118),(R u1 Z90 1)⟩,⟨Z1404,(R (R (R Z5474 u42 42) u87 87) u106 106),Z1404,Z1404⟩,⟨Z2351,(R Z6007 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4838 u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1783,(R Z5583 u90 90),Z1783,Z1783⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6151,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3462,(R (R Z6978 u70 70) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z622 15),(R Z4991 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1941,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R Z6444 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3697,(R Z7322 u83 83),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5120 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2223,(R (R Z5822 u42 42) u106 106),Z2223,Z2223⟩,⟨Z3109,Z6611,Z3109,Z3109⟩,⟨Z3863,(R (R Z7658 u92 92) u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4593 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1471,(R (R Z5518 u90 90) u120 120),Z1471,Z1471⟩,⟨Z2383,(R Z6031 u70 70),Z2383,Z2383⟩,⟨(R u63 Z3274 63),(R (R Z6829 u68 68) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4885 u42 42) u72 72) u106 106),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1814,Z5628,Z1814,Z1814⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6249 u83 83) u94 94),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3536,(R (R Z6998 u70 70) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z678,Z5015,Z678,Z678⟩,⟨(R u104 Z2004 104),Z5753,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R (R Z6486 u92 92) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3739,(R (R Z7411 u85 85) u92 92),Z3739,Z3739⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5147 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2251,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2251,Z2251⟩,⟨(R u63 Z3140 63),(R Z6664 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z3902,(R Z7688 u94 94),Z3902,Z3902⟩⟩⟩,⟨⟨⟨Z258,Z4676,Z258,Z258⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5537 u90 90) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6067 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3335,(R Z6851 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z531 15),Z4916,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z1849 104),(R (R Z5665 u42 42) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2738 113),(R (R Z6302 u85 85) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3602,(R (R Z7070 u85 85) u92 92),Z3602,Z3602⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5041 u42 42) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),Z6539,(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩,⟨Z3769,(R Z7577 u92 92),Z3769,Z3769⟩⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z5167,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2286,Z5871,Z2286,Z2286⟩,⟨Z3194,(R Z6695 u118 118),Z3194,Z3194⟩,⟨(R Z4079 u96 96),(R Z7719 u94 94),(R Z4079 u96 96),(R Z4079 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4183,(R Z7760 u116 116),(R u1 Z18 1)⟩,⟨Z1356,(R (R Z5422 u87 87) u90 90),Z1356,Z1356⟩,⟨Z2329,(R Z5978 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z364,(R Z4766 u72 72),Z364,Z364⟩,⟨Z1712,(R Z5562 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6120,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R (R (R Z6934 u70 70) u85 85) u92 92),Z3418,Z3418⟩⟩,⟨⟨Z595,(R (R Z4976 u90 90) u120 120),Z595,Z595⟩,⟨Z1918,(R (R Z5714 u96 96) u120 120),Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R Z6404 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3651,(R Z7135 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5104 u90 90) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2191,Z5803,Z2191,Z2191⟩,⟨Z3080,Z6580,Z3080,Z3080⟩,⟨Z3830,(R (R (R Z7640 u92 92) u94 94) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4424,(R (R Z7815 u116 116) u118 118),(R u1 Z101 1)⟩,⟨Z1413,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1413,Z1413⟩,⟨Z2358,(R Z6012 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3258 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4855 u72 72) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1789,(R Z5598 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2546 49),(R Z6158 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R (R Z6982 u70 70) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),Z5001,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1951 104),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2929 49),(R Z6454 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3716,(R (R Z7339 u83 83) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5131 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2231,(R Z5829 u120 120),Z2231,Z2231⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6619 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,⟨Z3874,(R Z7673 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4649 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5522 u90 90),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2390,(R (R Z6040 u70 70) u83 83),Z2390,Z2390⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6834 u68 68) u94 94),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z486,(R Z4890 u72 72),Z486,Z486⟩,⟨Z1820,(R (R Z5636 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2664,(R Z6256 u83 83),Z2664,Z2664⟩,⟨Z3553,(R Z7011 u70 70),Z3553,Z3553⟩⟩,⟨⟨Z690,(R (R Z5022 u42 42) u106 106),Z690,Z690⟩,⟨(R u104 Z2010 104),Z5757,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2972,(R Z6495 u94 94),Z2972,Z2972⟩,⟨Z3746,(R (R Z7425 u85 85) u92 92),Z3746,Z3746⟩⟩,⟨⟨Z1236,Z5151,Z1236,Z1236⟩,⟨Z2261,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2261,Z2261⟩,⟨(R u127 Z3154 127),Z6675,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z3976 u72 72),(R Z7693 u94 94),(R Z3976 u72 72),(R Z3976 u72 72)⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4724 u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5541 u90 90) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R Z6083 u70 70),Z2454,Z2454⟩,⟨Z3353,(R (R Z6875 u68 68) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z545 79),Z4920,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1873,(R (R Z5680 u42 42) u106 106),Z1873,Z1873⟩,⟨Z2756,(R Z6310 u85 85),Z2756,Z2756⟩,⟨Z3616,(R (R Z7107 u92 92) u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z731 15),Z5046,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2102,Z5779,Z2102,Z2102⟩,⟨(R u63 Z3030 63),Z6548,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3793,(R Z7587 u94 94),Z3793,Z3793⟩⟩,⟨⟨Z1292,(R (R Z5172 u42 42) u106 106),Z1292,Z1292⟩,⟨(R Z2290 u106 106),Z5914,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3198,(R (R Z6703 u116 116) u118 118),Z3198,Z3198⟩,⟨(R Z4112 u120 120),(R (R Z7725 u94 94) u118 118),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4348 u87 87),(R Z7764 u118 118),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5430 u87 87) u90 90),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2341,(R Z5990 u68 68),Z2341,Z2341⟩,⟨(R u63 Z3244 63),(R Z6739 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1736 u42 42),(R (R (R Z5567 u42 42) u90 90) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2519 49),Z6132,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3437,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z614 u92 92),Z4981,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1923,(R Z5721 u96 96),Z1923,Z1923⟩,⟨(R Z2880 u40 40),Z6412,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3666,(R Z7150 u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2203,(R Z5811 u120 120),Z2203,Z2203⟩,⟨Z3087,Z6588,Z3087,Z3087⟩,⟨Z3842,(R Z7644 u92 92),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4513 u96 96),(R Z7847 u116 116),(R u65 Z129 65)⟩,⟨Z1452,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1452,Z1452⟩,⟨Z2368,(R (R Z6019 u68 68) u116 116),Z2368,Z2368⟩,⟨(R u63 Z3266 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1798,(R Z5604 u96 96),Z1798,Z1798⟩,⟨(R u49 Z2595 49),(R Z6164 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,(R (R Z6987 u70 70) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5745 u96 96),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6463 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3722,(R (R Z7344 u83 83) u94 94),Z3722,Z3722⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2238,(R (R Z5839 u42 42) u106 106),Z2238,Z2238⟩,⟨(R u63 Z3125 63),Z6627,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3879,(R (R Z7680 u92 92) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4656 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1506,(R Z5526 u90 90),Z1506,Z1506⟩,⟨(R Z2397 u106 106),(R Z6051 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3320,(R (R Z6838 u68 68) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R Z4903 u72 72),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨Z1827,(R Z5653 u96 96),Z1827,Z1827⟩,⟨Z2700,(R Z6276 u83 83),Z2700,Z2700⟩,⟨Z3572,(R Z7015 u70 70),Z3572,Z3572⟩⟩,⟨⟨Z694,(R (R Z5029 u42 42) u106 106),Z694,Z694⟩,⟨(R u104 Z2058 104),Z5763,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2987,(R (R Z6521 u94 94) u116 116),Z2987,Z2987⟩,⟨Z3759,(R (R (R Z7432 u85 85) u92 92) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z1254,Z5156,Z1254,Z1254⟩,⟨(R Z2268 u42 42),(R Z5857 u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3166 127),(R Z6680 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z7697 u94 94),(R (R (R Z4024 u42 42) u72 72) u106 106),(R (R (R Z4024 u42 42) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4741 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1629,(R Z5545 u90 90),Z1629,Z1629⟩,⟨(R Z2478 u40 40),(R (R Z6090 u70 70) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3372,(R (R Z6882 u68 68) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R Z4964 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1893,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1893,Z1893⟩,⟨(R Z2776 u22 22),(R Z6320 u85 85),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3620,(R (R Z7115 u92 92) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z739 15),Z5052,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2108 u42 42),Z5788,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z6556,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3800,(R Z7594 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z1300,(R (R Z5176 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2295,Z5934,Z2295,Z2295⟩,⟨Z3209,(R Z6708 u116 116),Z3209,Z3209⟩,⟨Z4140,(R Z7729 u94 94),Z4140,Z4140⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4156,(R Z7738 u116 116),(R u1 Z5 1)⟩,⟨Z1311,Z5188,Z1311,Z1311⟩,⟨Z2312,(R Z5958 u68 68),Z2312,Z2312⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R Z6719 u68 68) u70 70) u92 92),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4750 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5551 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2497 104),(R Z6098 u70 70),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3392,(R (R Z6899 u70 70) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z579,(R Z4969 u90 90),Z579,Z579⟩,⟨Z1900,(R Z5706 u120 120),Z1900,Z1900⟩,⟨(R u63 Z2808 63),(R Z6336 u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,(R Z7123 u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5088 u87 87) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2128,(R (R Z5796 u42 42) u106 106),Z2128,Z2128⟩,⟨(R u127 Z3057 127),(R Z6564 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3816,(R Z7632 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4385 u90 90),(R Z7788 u116 116),(R u1 Z42 1)⟩,⟨Z1398,(R (R Z5462 u87 87) u96 96),Z1398,Z1398⟩,⟨Z2347,(R Z5999 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R (R (R Z6768 u68 68) u83 83) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4828 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1765,(R Z5576 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R (R Z6973 u70 70) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z619 15),(R Z4988 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1932,(R Z5730 u96 96),Z1932,Z1932⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6440 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3684,(R (R (R Z7295 u83 83) u85 85) u92 92),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z764 15),Z5115,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2215,(R (R Z5819 u42 42) u106 106),Z2215,Z2215⟩,⟨Z3094,Z6599,Z3094,Z3094⟩,⟨Z3858,(R Z7651 u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z154,(R Z4549 u96 96),Z154,Z154⟩,⟨Z1468,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1468,Z1468⟩,⟨Z2377,(R Z6026 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3271 63),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z473,(R Z4878 u72 72),Z473,Z473⟩,⟨Z1810,Z5615,Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R Z6244 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,(R Z6993 u70 70),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z660 79),(R Z5010 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1999 u40 40),(R (R Z5750 u96 96) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6476 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,(R (R (R Z7351 u83 83) u94 94) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R Z941 u20 20),(R Z5144 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2248,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2248,Z2248⟩,⟨(R u63 Z3137 63),Z6659,(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z3885,(R (R (R Z7685 u92 92) u116 116) u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4665 u42 42) u106 106),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1516,(R (R Z5533 u90 90) u96 96),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6059 u70 70) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R (R Z6845 u68 68) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z519 15),Z4912,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1838,(R (R Z5660 u96 96) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2712 49),(R (R Z6288 u83 83) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3593,(R (R Z7036 u70 70) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5038 u42 42) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R (R Z5771 u42 42) u106 106) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6532 u94 94),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,⟨Z3764,(R Z7573 u92 92),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z5164,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2277,Z5864,Z2277,Z2277⟩,⟨Z3185,Z6688,Z3185,Z3185⟩,⟨(R Z4068 u90 90),(R Z7706 u94 94),(R Z4068 u90 90),(R Z4068 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4168,(R Z7745 u116 116),(R u1 Z9 1)⟩,⟨Z1350,Z5192,Z1350,Z1350⟩,⟨Z2326,(R (R Z5968 u68 68) u83 83),Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R (R Z6723 u68 68) u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5558 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6107 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R (R Z6922 u70 70) u83 83),Z3399,Z3399⟩⟩,⟨⟨Z587,(R Z4973 u90 90),Z587,Z587⟩,⟨Z1911,(R Z5711 u96 96),Z1911,Z1911⟩,⟨(R u63 Z2820 63),(R (R Z6344 u85 85) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3645,Z7128,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z749 79),(R Z5101 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2134 u106 106),(R (R Z5800 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,Z6571,Z3071,Z3071⟩,⟨Z3827,(R (R Z7637 u92 92) u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4396 u42 42) u90 90) u106 106),(R Z7806 u118 118),(R u1 Z91 1)⟩,⟨Z1406,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1406,Z1406⟩,⟨Z2352,(R Z6008 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R (R Z6807 u68 68) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4848 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1786,(R (R Z5585 u90 90) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2542 49),Z6152,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R (R (R Z6979 u70 70) u92 92) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z630 15),Z4993,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1942,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z6448,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3699,(R Z7331 u83 83),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z768 15),Z5126,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2224,Z5823,Z2224,Z2224⟩,⟨(R Z3118 u116 116),Z6612,(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨Z3864,(R Z7659 u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4596 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5519 u90 90),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2384,(R Z6032 u70 70),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R (R Z6830 u68 68) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1815,(R (R Z5633 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2652,(R (R Z6250 u83 83) u94 94),Z2652,Z2652⟩,⟨Z3540,(R (R Z6999 u70 70) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z686,Z5017,Z686,Z686⟩,⟨(R u104 Z2006 104),(R (R Z5754 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,(R (R Z6488 u92 92) u118 118),Z2961,Z2961⟩,⟨Z3741,(R Z7422 u85 85),Z3741,Z3741⟩⟩,⟨⟨(R Z1153 u24 24),Z5148,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,(R (R Z5848 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u127 Z3151 127),(R Z6667 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z3922,(R Z7689 u94 94),Z3922,Z3922⟩⟩⟩,⟨⟨⟨Z260,Z4696,Z260,Z260⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5538 u90 90) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6071 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3341,(R (R Z6853 u68 68) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z539 79),Z4917,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u104 Z1855 104),Z5671,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2743 113),(R (R Z6303 u85 85) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7095 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5043,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2095,Z5775,Z2095,Z2095⟩,⟨(R u63 Z3019 63),Z6540,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3771,(R Z7578 u94 94),Z3771,Z3771⟩⟩,⟨⟨(R Z1287 u81 81),Z5168,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2287,(R Z5872 u120 120),Z2287,Z2287⟩,⟨Z3195,(R Z6696 u118 118),Z3195,Z3195⟩,⟨(R (R Z4093 u42 42) u106 106),(R (R Z7720 u94 94) u116 116),(R (R Z4093 u42 42) u106 106),(R (R Z4093 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4316 u87 87) u90 90),(R Z7761 u118 118),(R u65 Z24 65)⟩,⟨Z1364,(R (R Z5423 u87 87) u90 90),Z1364,Z1364⟩,⟨Z2330,(R (R Z5982 u68 68) u92 92),Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4767 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1733 u42 42),(R (R Z5563 u90 90) u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2516 49),(R Z6124 u92 92),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,(R (R Z6936 u70 70) u85 85),Z3420,Z3420⟩⟩,⟨⟨Z604,(R Z4977 u90 90),Z604,Z604⟩,⟨Z1919,(R Z5715 u96 96),Z1919,Z1919⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6408 u94 94),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3661,Z7136,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z753 79),(R Z5105 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2192,(R Z5804 u120 120),Z2192,Z2192⟩,⟨Z3082,Z6583,Z3082,Z3082⟩,⟨Z3831,(R (R (R Z7641 u92 92) u94 94) u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4444 u42 42) u106 106),(R Z7817 u118 118),(R u1 Z103 1)⟩,⟨(R Z1415 u20 20),(R (R (R Z5490 u42 42) u87 87) u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2362,(R Z6015 u68 68),Z2362,Z2362⟩,⟨(R u127 Z3259 127),(R Z6817 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4857 u72 72) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1791,(R Z5599 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2547 49),(R Z6159 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R (R Z6983 u70 70) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),(R Z5002 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z1952 104),(R Z5739 u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u49 Z2930 49),(R Z6455 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3718,(R (R (R Z7341 u83 83) u92 92) u118 118),Z3718,Z3718⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5134,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2235,Z5831,Z2235,Z2235⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6620 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,⟨Z3875,(R Z7677 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4651 u42 42) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1501,(R Z5523 u90 90),Z1501,Z1501⟩,⟨Z2394,(R (R Z6042 u70 70) u85 85),Z2394,Z2394⟩,⟨Z3317,(R (R Z6835 u68 68) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),(R Z4892 u72 72),(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨Z1821,(R (R Z5637 u42 42) u106 106),Z1821,Z1821⟩,⟨(R Z2670 u20 20),(R Z6260 u83 83),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3557,(R Z7012 u70 70),Z3557,Z3557⟩⟩,⟨⟨Z691,Z5025,Z691,Z691⟩,⟨(R u104 Z2013 104),Z5760,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2978,(R Z6496 u94 94),Z2978,Z2978⟩,⟨Z3749,(R (R Z7429 u85 85) u92 92),Z3749,Z3749⟩⟩,⟨⟨Z1241,Z5152,Z1241,Z1241⟩,⟨Z2262,(R (R Z5852 u42 42) u106 106),Z2262,Z2262⟩,⟨(R u127 Z3162 127),Z6676,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z3980 u72 72),(R (R Z7694 u94 94) u116 116),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R Z271 u22 22),(R Z4733 u72 72),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5542 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2475 u40 40),(R Z6084 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3355,(R (R Z6876 u68 68) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4952 u87 87) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1885,Z5683,Z1885,Z1885⟩,⟨Z2764,(R Z6311 u85 85),Z2764,Z2764⟩,⟨Z3617,(R Z7108 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z732 15),Z5047,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2104 u42 42),Z5784,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3031 63),Z6551,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3794,Z7588,Z3794,Z3794⟩⟩,⟨⟨Z1294,(R (R Z5173 u42 42) u106 106),Z1294,Z1294⟩,⟨(R Z2291 u106 106),Z5918,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3199,(R (R Z6704 u116 116) u118 118),Z3199,Z3199⟩,⟨Z4113,(R Z7726 u94 94),Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4352 u87 87),(R (R Z7766 u116 116) u118 118),(R u1 Z36 1)⟩,⟨(R Z1390 u92 92),(R (R (R Z5436 u42 42) u87 87) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2342,(R Z5991 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z6744 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,(R (R Z4816 u72 72) u90 90),Z406,Z406⟩,⟨(R Z1737 u42 42),(R (R (R Z5568 u42 42) u90 90) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2520 49),Z6135,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3439,(R (R Z6959 u70 70) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4982,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1924,(R Z5723 u96 96),Z1924,Z1924⟩,⟨(R Z2881 u24 24),Z6415,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3668,Z7166,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z760 15),(R Z5109 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨Z3089,(R Z6591 u116 116),Z3089,Z3089⟩,⟨Z3847,(R Z7647 u92 92),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4515 u96 96),(R Z7850 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1455,(R Z5509 u90 90),Z1455,Z1455⟩,⟨(R Z2369 u42 42),(R (R Z6020 u68 68) u116 116),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3267 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z459,(R Z4862 u72 72),Z459,Z459⟩,⟨Z1799,(R (R Z5605 u96 96) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2596 49),Z6168,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,(R (R Z6988 u70 70) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z656 79),(R Z5006 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1977,(R Z5746 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6464 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3725,(R (R Z7347 u83 83) u94 94),Z3725,Z3725⟩⟩,⟨⟨Z934,(R Z5138 u96 96),Z934,Z934⟩,⟨Z2240,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2240,Z2240⟩,⟨(R u63 Z3126 63),Z6628,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3880,(R Z7681 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4657 u42 42) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1507,(R Z5528 u90 90),Z1507,Z1507⟩,⟨(R Z2399 u106 106),(R Z6052 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3321,(R Z6839 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z512,(R Z4907 u90 90),Z512,Z512⟩,⟨Z1828,(R Z5654 u96 96),Z1828,Z1828⟩,⟨(R u49 Z2701 49),(R Z6279 u83 83),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,(R (R Z7029 u70 70) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z695,Z5032,Z695,Z695⟩,⟨(R u104 Z2061 104),Z5764,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2989 u42 42),(R (R Z6522 u94 94) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3760,(R (R Z7433 u85 85) u92 92),Z3760,Z3760⟩⟩,⟨⟨Z1259,(R (R Z5158 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2273,Z5858,Z2273,Z2273⟩,⟨Z3175,(R Z6682 u118 118),Z3175,Z3175⟩,⟨(R Z4028 u72 72),(R Z7699 u94 94),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1630 u24 24),(R Z5546 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2479 u40 40),(R (R Z6091 u70 70) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3373,(R (R Z6889 u70 70) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z557 79),(R Z4965 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1894,(R (R Z5692 u42 42) u106 106),Z1894,Z1894⟩,⟨(R Z2777 u22 22),(R Z6326 u85 85),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3632,(R (R Z7116 u92 92) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z741 15),Z5053,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2109,(R (R Z5789 u42 42) u106 106),Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R Z6558 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3810,(R Z7595 u118 118),Z3810,Z3810⟩⟩,⟨⟨Z1301,(R (R Z5177 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2300,(R Z5942 u116 116),Z2300,Z2300⟩,⟨Z3215,(R Z6710 u118 118),Z3215,Z3215⟩,⟨Z4144,(R (R (R Z7730 u94 94) u116 116) u118 118),Z4144,Z4144⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4161 u42 42) u106 106),(R Z7739 u118 118),(R u1 Z6 1)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨Z2313,(R Z5959 u68 68),Z2313,Z2313⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z6720 u68 68) u70 70) u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4754 u72 72) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5552 u42 42) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2498 104),(R Z6099 u70 70),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3394,(R Z6900 u70 70),Z3394,Z3394⟩⟩,⟨⟨Z580,(R Z4970 u90 90),Z580,Z580⟩,⟨Z1901,Z5707,Z1901,Z1901⟩,⟨(R u63 Z2811 63),(R (R Z6338 u85 85) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,(R (R Z7125 u94 94) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5091 u87 87) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2130 u106 106),(R (R Z5797 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6566,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3817,(R (R Z7633 u92 92) u94 94),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4387 u90 90),(R Z7789 u118 118),(R u1 Z44 1)⟩,⟨Z1400,(R (R Z5463 u87 87) u96 96),Z1400,Z1400⟩,⟨Z2348,(R Z6000 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R (R (R Z6781 u68 68) u85 85) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1770,(R (R Z5578 u90 90) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2534 113),Z6148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R (R Z6974 u70 70) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z620 15),Z4989,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1933,(R Z5731 u96 96),Z1933,Z1933⟩,⟨Z2912,(R Z6442 u118 118),Z2912,Z2912⟩,⟨Z3686,(R (R Z7320 u83 83) u92 92),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z765 15),(R Z5116 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2217,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2217,Z2217⟩,⟨Z3096,Z6607,Z3096,Z3096⟩,⟨Z3860,(R Z7655 u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z159,(R Z4551 u96 96),Z159,Z159⟩,⟨Z1469,(R Z5516 u90 90),Z1469,Z1469⟩,⟨Z2378,(R Z6027 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z480,(R (R (R Z4883 u42 42) u72 72) u106 106),Z480,Z480⟩,⟨Z1812,(R (R Z5618 u42 42) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2632 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z6996 u70 70),Z3524,Z3524⟩⟩,⟨⟨Z671,(R Z5011 u96 96),Z671,Z671⟩,⟨(R Z2001 u40 40),(R (R Z5751 u96 96) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6479 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,(R (R Z7352 u83 83) u94 94),Z3735,Z3735⟩⟩,⟨⟨Z1038,(R (R Z5145 u96 96) u120 120),Z1038,Z1038⟩,⟨Z2249,(R (R Z5845 u42 42) u106 106),Z2249,Z2249⟩,⟨(R u63 Z3138 63),Z6660,(R u63 Z3138 63),(R u63 Z3138 63)⟩,⟨Z3886,(R (R Z7686 u92 92) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z249,(R (R Z4668 u42 42) u106 106),Z249,Z249⟩,⟨Z1519,(R (R Z5534 u90 90) u96 96),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6060 u70 70) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,(R (R Z6846 u68 68) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z524 15),Z4913,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 Z1845 104),(R Z5661 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2717 49),(R Z6290 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3595,(R (R Z7057 u83 83) u94 94),Z3595,Z3595⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5039 u42 42) u106 106) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5772 u42 42) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z6534,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,⟨Z3765,(R (R Z7575 u92 92) u116 116),Z3765,Z3765⟩⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z5165 u42 42) u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2278,(R Z5869 u120 120),Z2278,Z2278⟩,⟨Z3189,(R Z6691 u116 116),Z3189,Z3189⟩,⟨Z4076,(R (R Z7709 u94 94) u116 116),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4176,(R Z7746 u118 118),(R u1 Z12 1)⟩,⟨Z1351,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1351,Z1351⟩,⟨Z2327,(R (R Z5970 u68 68) u85 85),Z2327,Z2327⟩,⟨(R u63 Z3234 63),(R (R Z6727 u68 68) u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4764 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6108 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R (R Z6924 u70 70) u83 83),Z3412,Z3412⟩⟩,⟨⟨Z588,(R Z4974 u90 90),Z588,Z588⟩,⟨Z1912,(R Z5712 u96 96),Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z6347 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,Z7129,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z750 79),(R Z5102 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2135,(R (R Z5801 u42 42) u106 106),Z2135,Z2135⟩,⟨Z3073,Z6572,Z3073,Z3073⟩,⟨Z3828,(R (R Z7638 u92 92) u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4400 u90 90),(R Z7810 u118 118),(R u1 Z92 1)⟩,⟨Z1407,(R Z5484 u87 87),Z1407,Z1407⟩,⟨Z2356,(R Z6010 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3256 127),(R Z6808 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4849 u72 72) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1787,(R (R Z5591 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R (R (R Z6980 u70 70) u92 92) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4995 u42 42) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1943,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2926 49),(R (R Z6450 u92 92) u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3701,(R (R (R Z7332 u83 83) u92 92) u94 94),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z785 79),(R Z5127 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2229,Z5824,Z2229,Z2229⟩,⟨(R (R Z3119 u92 92) u116 116),Z6615,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨Z3866,(R Z7662 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4621 u42 42) u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5520 u90 90),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2388,(R (R Z6038 u70 70) u83 83),Z2388,Z2388⟩,⟨(R u127 Z3293 127),(R (R Z6831 u68 68) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4887 u42 42) u72 72) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1817,(R (R Z5634 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2658,(R Z6254 u83 83),Z2658,Z2658⟩,⟨Z3542,(R Z7000 u70 70),Z3542,Z3542⟩⟩,⟨⟨Z688,Z5019,Z688,Z688⟩,⟨(R u104 Z2007 104),Z5755,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,(R Z6492 u92 92),Z2965,Z2965⟩,⟨Z3742,(R (R (R Z7423 u85 85) u92 92) u94 94),Z3742,Z3742⟩⟩,⟨⟨(R Z1154 u24 24),Z5149,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2259,(R (R Z5849 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u127 Z3152 127),(R Z6668 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R (R Z3946 u42 42) u106 106),(R Z7691 u94 94),(R (R Z3946 u42 42) u106 106),(R (R Z3946 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨Z262,(R Z4712 u120 120),Z262,Z262⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R (R Z6854 u68 68) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z543 79),(R Z4918 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5673 u42 42) u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6304 u85 85) u92 92),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3614,(R Z7096 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R Z5044 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2096,(R Z5776 u120 120),Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z6546,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3773,(R Z7584 u94 94),Z3773,Z3773⟩⟩,⟨⟨Z1289,(R Z5169 u120 120),Z1289,Z1289⟩,⟨Z2288,Z5882,Z2288,Z2288⟩,⟨Z3196,Z6700,Z3196,Z3196⟩,⟨(R (R Z4096 u42 42) u106 106),(R Z7723 u94 94),(R (R Z4096 u42 42) u106 106),(R (R Z4096 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4320 u87 87),Z7762,(R u65 Z25 65)⟩,⟨Z1366,(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),Z1366,Z1366⟩,⟨Z2338,(R (R Z5984 u68 68) u92 92),Z2338,Z2338⟩,⟨(R u63 Z3239 63),(R (R Z6737 u68 68) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1734 u42 42),(R Z5565 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2517 49),Z6130,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3432,(R (R Z6937 u70 70) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4978 u90 90),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1920,(R Z5716 u96 96),Z1920,Z1920⟩,⟨Z2860,Z6410,Z2860,Z2860⟩,⟨Z3663,(R Z7142 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z755 79),(R Z5106 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2193,Z5805,Z2193,Z2193⟩,⟨Z3085,Z6584,Z3085,Z3085⟩,⟨Z3832,(R (R Z7642 u92 92) u94 94),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R Z7843 u116 116),(R u1 Z104 1)⟩,⟨(R Z1418 u20 20),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2363,(R Z6016 u68 68),Z2363,Z2363⟩,⟨(R u127 Z3263 127),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4858 u72 72) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1796,(R Z5600 u96 96),Z1796,Z1796⟩,⟨(R u49 Z2549 49),(R Z6160 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R (R Z6984 u70 70) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),(R Z5003 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1955,(R Z5741 u96 96),Z1955,Z1955⟩,⟨(R u49 Z2932 49),(R Z6456 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3719,(R (R Z7342 u83 83) u92 92),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5135 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6623 u118 118),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,⟨Z3876,(R Z7678 u92 92),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4652 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1503,(R Z5524 u90 90),Z1503,Z1503⟩,⟨(R Z2395 u106 106),(R (R Z6043 u70 70) u85 85),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3318,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R Z4899 u72 72),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1822,Z5643,Z1822,Z1822⟩,⟨(R Z2671 u20 20),(R Z6264 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3561,(R (R Z7013 u70 70) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z692,Z5027,Z692,Z692⟩,⟨Z2029,(R (R Z5761 u42 42) u106 106),Z2029,Z2029⟩,⟨Z2983,(R Z6503 u94 94),Z2983,Z2983⟩,⟨Z3756,(R (R Z7430 u85 85) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z1242,Z5153,Z1242,Z1242⟩,⟨(R Z2263 u42 42),Z5853,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6678 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R (R Z3996 u72 72) u90 90),(R (R Z7695 u94 94) u118 118),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z4737 u72 72) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1627 u24 24),(R Z5543 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2476 u40 40),(R Z6087 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3357,(R Z6877 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4955 u87 87) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1886,Z5686,Z1886,Z1886⟩,⟨Z2765,(R Z6312 u85 85),Z2765,Z2765⟩,⟨Z3618,(R Z7113 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z734 15),Z5050,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2105 u42 42),Z5785,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3035 63),Z6552,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3795,Z7592,Z3795,Z3795⟩⟩,⟨⟨Z1295,(R (R Z5174 u42 42) u106 106),Z1295,Z1295⟩,⟨(R Z2292 u106 106),Z5922,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3200,(R Z6706 u116 116),Z3200,Z3200⟩,⟨Z4115,(R (R Z7727 u94 94) u116 116),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4372 u90 90),(R Z7767 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5447 u42 42) u87 87) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2343,(R Z5992 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u49 Z2522 49),Z6136,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,(R Z6970 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4983,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1929,(R Z5724 u96 96),Z1929,Z1929⟩,⟨(R (R Z2882 u24 24) u40 40),Z6430,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3670,Z7169,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z761 15),(R Z5111 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2211,Z5813,Z2211,Z2211⟩,⟨Z3091,(R Z6592 u116 116),Z3091,Z3091⟩,⟨Z3848,(R Z7648 u92 92),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4525 u42 42) u96 96) u106 106),(R (R Z7852 u116 116) u118 118),Z146⟩,⟨Z1456,(R (R Z5510 u90 90) u96 96),Z1456,Z1456⟩,⟨(R Z2370 u42 42),(R (R Z6022 u68 68) u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3268 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z462,(R (R Z4865 u72 72) u120 120),Z462,Z462⟩,⟨Z1800,(R Z5606 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R (R Z6234 u83 83) u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z657 79),(R Z5007 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1989,(R (R Z5747 u96 96) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R Z6473 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3726,(R (R Z7348 u83 83) u94 94),Z3726,Z3726⟩⟩,⟨⟨Z935,(R Z5139 u96 96),Z935,Z935⟩,⟨Z2241,(R (R Z5841 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z6654,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3881,(R (R Z7682 u92 92) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4659 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1510,(R (R Z5529 u90 90) u120 120),Z1510,Z1510⟩,⟨(R Z2400 u106 106),(R (R Z6054 u70 70) u92 92),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3323,(R Z6840 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z513 15),Z4908,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1832,(R Z5655 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2705 49),(R Z6280 u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3581,(R (R Z7031 u70 70) u116 116),Z3581,Z3581⟩⟩,⟨⟨Z704,Z5034,Z704,Z704⟩,⟨(R u104 Z2067 104),(R (R Z5768 u42 42) u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2990 u42 42),(R (R Z6524 u94 94) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3761,(R (R (R Z7441 u85 85) u94 94) u116 116),Z3761,Z3761⟩⟩,⟨⟨Z1260,Z5159,Z1260,Z1260⟩,⟨Z2274,Z5859,Z2274,Z2274⟩,⟨Z3177,(R Z6683 u118 118),Z3177,Z3177⟩,⟨(R Z4032 u72 72),(R Z7700 u94 94),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4745 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1631 u24 24),(R Z5547 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u104 Z2491 104),(R (R Z6092 u70 70) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3375,(R (R Z6890 u70 70) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z565,(R Z4966 u90 90),Z565,Z565⟩,⟨Z1896,Z5697,Z1896,Z1896⟩,⟨(R Z2778 u22 22),(R Z6328 u85 85),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3633,(R Z7117 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z742 79),(R Z5054 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2121,Z5790,Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z6559 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3811,Z7596,Z3811,Z3811⟩⟩,⟨⟨Z1304,Z5179,Z1304,Z1304⟩,⟨Z2302,(R (R Z5954 u68 68) u70 70),Z2302,Z2302⟩,⟨(R Z3224 u118 118),(R Z6711 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,⟨(R Z4145 u96 96),(R (R Z7731 u94 94) u116 116),(R Z4145 u96 96),(R Z4145 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26362 ok26362)
