import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s39374 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 8781560013969997512772) (lf 1106053)) (node (lf 95119098552453) (lf 9371873840927309676616) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1062924286098063368) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 111060607123476) (lf 778321) (lf 778321))) (node (node (lf 42334217805837) (lf 9150404794865009737744) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 141296371941384) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486246157188956235) (lf 7305550241306580729868) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129856700463) (lf 7919255574) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059469) (lf 9371729708147047514152) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583703081) (lf 1157532866709061658) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 909804098462236684) (lf 131406606491851) (lf 131406606491851)) (node (lf 140754468700348) (lf 1062934182240288794) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 6107160603) (lf 9150485876150976970798) (lf 6107160603) (lf 6107160603)) (node (lf 32439015923739) (lf 17248583748) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 130851414065166) (lf 8120901717) (lf 8120901717)) (node (lf 3326245) (lf 93466273398826) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 13288505414) (lf 11208302727)) (node (lf 819750800968704134) (lf 9298276018015710412876) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468220762757857351) (lf 7231862342004387381256) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2900074) (lf 891797393312530454) (lf 2900074) (lf 2900074))) (node (node (lf 95118293049477) (lf 7527091320773662916632) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 1157555955514064908) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 738667307118805004) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991999184976) (lf 13288128534) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3557007381) (lf 9150512894450206359592) (lf 3557007381) (lf 3557007381)) (node (lf 1378133375436881971) (lf 141298250973220) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448785) (lf 693632409685639182) (lf 5436448785) (lf 5436448785)) (node (lf 2105585) (lf 909817289648783396) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 9372080992216517935150) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 141302814376040) (lf 8389107757) (lf 8389107757)) (node (lf 12765570287955624935450) (lf 6125012668180596998164) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3391789) (lf 111062083518506) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 3277173) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 9372026971011221946454) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 891787497708077064) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621220008) (lf 1071946878649925654) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1216014783430656015) (lf 9371864809538799108124) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 61026049810447) (lf 1157554856136638478) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 8707556834106585333772) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867093) (lf 15972810774) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283269) (lf 9150422824656682041388) (lf 117110136283269) (lf 117110136283269)) (node (lf 103366241058964) (lf 93461844148257) (lf 103366241058964) (lf 103366241058964)) (node (lf 1794263) (lf 7305604285601620901902) (lf 1794263) (lf 1794263)) (node (lf 3244301) (lf 7453250308979743342630) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 7896134305132256542774) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 630578717978099720) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 765693303869227028) (lf 8389369933) (lf 8389369933)) (node (lf 3178821) (lf 13153894450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454317793767399556) (lf 3441021) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 1157502079175065608) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 108860778528776) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314407980) (lf 882798990016725014) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113811198828687) (lf 9371846796239801221150) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 141298250317846) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 93467883945996) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440393833) (lf 909811792090644506) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 48929945329673) (lf 9372062976718496792620) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639465) (lf 141302814277682) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 1071934784022134798) (lf 121510330671253) (lf 121510330671253)) (node (lf 3424537) (lf 7305793449980110340134) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 9298059835337991585850) (lf 270367) (lf 270367)) (node (lf 9371806279240076607646) (lf 666607514997129224) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054863) (lf 7453367392674450538516) (lf 6376054863) (lf 6376054863)) (node (lf 3162443) (lf 127551134302258) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9463472261) (lf 3473761) (lf 1062957272118689860) (lf 9463472261)) (node (lf 94569275629700) (lf 9150666034429723279432) (lf 94569275629700) (lf 94569275629700)) (node (lf 178126521466949) (lf 9126985736) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 8781713109969049321492) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 86321394720907) (lf 9150503874056812068880) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964941) (lf 141296639590412) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410282221707) (lf 666609712141336588) (lf 120410282221707) (lf 120410282221707)) (node (lf 13503584177088541573198) (lf 1044942872669356054) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7674638256168252850316) (lf 8855256902879259574312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 1157554856941944858) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 9396191244) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773386943) (lf 84670315135002) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008792731) (lf 9371864819434403758126) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 1157555959406379078) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103972048106303450790821912) (lf 747678904554274836) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260711) (lf 8560172049193664806954) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 8781713139655863271498) (lf 13356032135)) (node (lf 100067236438150) (lf 9371909873022863589454) (lf 100067236438150) (lf 100067236438150)) (node (lf 118211393167559) (lf 6272640657369000624136) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 1071941381091704854) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6346382602072256233604) (lf 9150503878454858579992) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 17248124940) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 882782497342144524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279994892218925104) (lf 111058459639830) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46731190542357) (lf 9372062974519473537064) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 765703206922960934) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 78068681195534) (lf 14027448525) (lf 14027448525)) (node (lf 3350935) (lf 11006263332) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 9371864822732938641460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 141303082811500) (lf 12685107357) (lf 12685107357)) (node (lf 14967070923) (lf 7305604288900155785236) (lf 14967070923) (lf 14967070923)) (node (lf 3326259) (lf 129753781469226) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261111943) (lf 3277175) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335497) (lf 9372063002007264231514) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 1071931485487251464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960523) (lf 765703198936973334) (lf 7449960523) (lf 7449960523))) (node (node (lf 113809185431691) (lf 6346436652957855711262) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403519221931) (lf 17248141326) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 738667308058443788) (lf 130305886822541) (lf 130305886822541)) (node (lf 1675407239156768852) (lf 747682203894595610) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 954862087519248516) (lf 8043699245025388494892) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65424633258023) (lf 1157536166317735978) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 91268994875406) (lf 64327672045637) (lf 64327672045637)) (node (lf 3211535) (lf 765703203903062054) (lf 3211535) (lf 3211535))) (node (node (lf 34636696838159) (lf 8855392018564662329398) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 639585915353808904) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 765693308298412052) (lf 14832853197) (lf 14832853197)) (node (lf 3293509) (lf 1071965570347876402) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 58827026571307) (lf 1157509775756574728) (lf 58827026571307) (lf 58827026571307)) (node (lf 128107668906121) (lf 909801899304763400) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 1062942977795899414) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7600842271574581174410) (lf 9372026940224896368670) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781442908838841073806) (lf 141298653020182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61029271330887) (lf 1044912086343630860) (lf 61029271330887) (lf 61029271330887)) (node (lf 113643749955257345633878072) (lf 84670180376602) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101715094446217) (lf 7600878309163263246382) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639513) (lf 17247928370) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907527) (lf 7305793436785970806798) (lf 65427317907527) (lf 65427317907527)) (node (lf 3375389) (lf 108862791794726) (lf 3375389) (lf 3375389))) (node (node (lf 1319071) (lf 9150666026733141884986) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 8781316786604770230280) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 882786898610257940) (lf 6375989279) (lf 6375989279)) (node (lf 3342667) (lf 129750157590578) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 10000375941) (lf 3162467) (lf 13154304068) (lf 10000375941)) (node (lf 30239724216359) (lf 9372062992111659581512) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 7305604282303086018568) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105567) (lf 130851816718356) (lf 2105567) (lf 2105567))) (node (node (lf 112710479093899) (lf 9372062961325334003728) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 1157518572118163468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119860459298954) (lf 7231790286609372577804) (lf 119860459298954) (lf 119860459298954)) (node (lf 139654084813006) (lf 107760058925078) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 221205) (lf 7600959370658021179432) (lf 221205) (lf 221205)) (node (lf 16174686381) (lf 1157516374705487908) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 666610813532012558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2105473) (lf 7231871364596804927524) (lf 2105473) (lf 2105473))) (node (node (lf 120409073885339) (lf 9371873826633658515502) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366643761306) (lf 1157552661139882058) (lf 103366643761306) (lf 103366643761306)) (node (lf 14564384921) (lf 891794094777614356) (lf 14564384921) (lf 14564384921)) (node (lf 3457321) (lf 107763548586026) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 130855440597066) (lf 40133852274697)) (node (lf 22542605918217) (lf 9372062995410194464846) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661570236615) (lf 91268592222216) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621357445551554600) (lf 747687700647411734) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7527046286980775231620) (lf 9298275989428408090648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 1157515273717448718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 1071933684510277644) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 1071984262045827094) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339658901) (lf 8855220876281263800364) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 1157533967026012198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 1062927584632946702) (lf 14027432137) (lf 14027432137)) (node (lf 3514795) (lf 8560199067492894195748) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230805) (lf 9150666023434607001652) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091061) (lf 141303217045614) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253801626) (lf 6125057704176870785044) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359035) (lf 11409473578) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 9372081032898448162936) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 7453367386077380771848) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930667) (lf 909818389160312854) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96217938927759) (lf 7379481342685233922078) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904807) (lf 1157532866306408468) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707800064226900869260) (lf 747674507313201164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69827109511223) (lf 7305676349792728727578) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836387863) (lf 9371864818334892130348) (lf 47830836387863) (lf 47830836387863)) (node (lf 104465954168998) (lf 141298653626410) (lf 104465954168998) (lf 104465954168998)) (node (lf 12544308438262711230484) (lf 8707628892800135020558) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3375377) (lf 891803990382493734) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550765582) (lf 9298122883533751631926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 7231763262812585050120) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 909808493555761172) (lf 16980353237) (lf 16980353237)) (node (lf 3227975) (lf 1044946171204288562) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11476885643) (lf 6346436645261274316816) (lf 11476885643) (lf 11476885643)) (node (lf 102816082665643) (lf 141296371384328) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262138234951729288) (lf 127552476479496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 138554371571884) (lf 11408850966) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 9346855575561) (lf 9150359772062875484200) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719405) (lf 127554154201110) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 76973733199884) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329366109) (lf 8560172040397571784730) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972878685320454292) (lf 9297978763947629002798) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622839) (lf 2105394) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 108861181181966) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490077) (lf 1071947978564812838) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 9372080998813587701818) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 738665108095549448) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 8781541973183208931348) (lf 17114587355) (lf 17114587355)) (node (lf 3391829) (lf 130849803452466) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13221666949) (lf 3309923) (lf 8781695123058330501190) (lf 13221666949)) (node (lf 100617059377319) (lf 9371900864724097204300) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561655931012) (lf 693629117324804104) (lf 116561655931012) (lf 116561655931012)) (node (lf 1777873) (lf 747682203089190934) (lf 1777873) (lf 1777873))) (node (node (lf 112709673787525) (lf 6715371531134182948888) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460059301) (lf 1157532865769537548) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458688581) (lf 8707529812508821061644) (lf 51132458688581) (lf 51132458688581)) (node (lf 139654017433774) (lf 1062958370958917654) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 417819) (lf 9150503887250951602216) (lf 417819) (lf 417819)) (node (lf 32439284441139) (lf 1157536165915082788) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 8559955861018387841038) (lf 5436465229) (lf 5436465229)) (node (lf 1056881) (lf 7453250307880231714852) (lf 1056881) (lf 1056881))) (node (node (lf 981871590655615114) (lf 9150666020136072118318) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094074925) (lf 141300801126474) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 1071938082556788756) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 8707773023381373927466) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188989885655154697) (lf 3482023) (lf 15570223208) (lf 1188989885655154697)) (node (lf 57727112224777) (lf 9372026969911710318676) (lf 57727112224777) (lf 57727112224777)) (node (lf 117661570228358) (lf 765686711228645384) (lf 117661570228358) (lf 117661570228358)) (node (lf 136355549880488) (lf 891802890870751254) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 43432789811215) (lf 7600842270470639566876) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433647) (lf 1157532865903755278) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 6272586616372495335436) (lf 130306960629963) (lf 130306960629963)) (node (lf 9445818464107210014896) (lf 129750291808278) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117110136316053) (lf 9150395803058917769260) (lf 117110136316053) (lf 117110136316053)) (node (lf 846777897163456660) (lf 1157555957258895398) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027399313) (lf 9529638926) (lf 14027399313) (lf 14027399313)) (node (lf 3211529) (lf 130852890460196) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 8855337975369133785142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 5239505895649074839560) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 8560027921910960783380) (lf 6241869853) (lf 6241869853)) (node (lf 3473729) (lf 1062957271447273522) (lf 3473729) (lf 3473729)))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 141302814277665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906183) (lf 882780301540491272) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930637) (lf 91267250044950) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697611) (lf 8855256897381701435422) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458746027) (lf 1157555956050935828) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 7305676342096147333132) (lf 1695823) (lf 1695823)) (node (lf 1684415537923153974) (lf 765696606967513114) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 5838921751) (lf 9150539918246993887276) (lf 5838921751) (lf 5838921751)) (node (lf 12752183462) (lf 141300532297778) (lf 12752183462) (lf 12752183462)) (node (lf 14832804037) (lf 891790796242960398) (lf 14832804037) (lf 14832804037)) (node (lf 3490065) (lf 1071947978161668134) (lf 3490065) (lf 3490065))) (node (node (lf 122608365592719) (lf 9372062982216054931510) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325175) (lf 78074452492296) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 81371645493268) (lf 16980353181) (lf 16980353181)) (node (lf 3424585) (lf 111058593857586) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155085) (lf 7600842263873569800208) (lf 1155085) (lf 1155085)) (node (lf 95669055742090) (lf 1157552656710696968) (lf 95669055742090) (lf 95669055742090)) (node (lf 58829174317131) (lf 639588114377064460) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929871) (lf 127550328553494) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 82209907429036952849072140) (lf 7600842277067709333544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288703017) (lf 17247928342) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 8560199054298754662412) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020102025498824769596) (lf 107762474844186) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 32437673631771) (lf 9150422825756193669166) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 1157554859760517188) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 8781695092272004923406) (lf 5973401685) (lf 5973401685)) (node (lf 3195173) (lf 909820588183666730) (lf 3195173) (lf 3195173))) (node (node (lf 160532187643941) (lf 9298077857433082495048) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105529) (lf 882780298318888968) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 8707773011286746021908) (lf 14967038111) (lf 14967038111)) (node (lf 3359063) (lf 966706) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1138821) (lf 3375457) (lf 111063828348996) (lf 1138821)) (node (lf 99517145063557) (lf 9371900862525073948744) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 1071931485487022088) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 8781695095570539806740) (lf 761937) (lf 761937))) (node (node (lf 1207006483456327693) (lf 9371765723749927010320) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 33538124898341) (lf 17248092168) (lf 33538124898341) (lf 33538124898341)) (node (lf 1486246157188972619) (lf 8559928838321111941132) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69826438324303) (lf 409622) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697059465) (lf 7379517376979811090472) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703057) (lf 1157533966220705818) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 111060070252556) (lf 122609439694991) (lf 122609439694991)) (node (lf 2089087) (lf 1062934182374506522) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 9371846805035894243374) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 1157536168196784198) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 9530408974) (lf 5973385241) (lf 5973385241)) (node (lf 3162407) (lf 93466407616554) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13288521798) (lf 13355786375)) (node (lf 100067236446375) (lf 9372062994310682837068) (lf 100067236446375) (lf 100067236446375)) (node (lf 179225630408775) (lf 7453223270889304653832) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908841) (lf 909811792090447894) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 8855256894083166552088) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 141296640360460) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 747674506507763724) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991999184944) (lf 1044946171204288534) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5704491029) (lf 8855401018067335692328) (lf 5704491029) (lf 5704491029)) (node (lf 1482805) (lf 141298250989604) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 738668406630432782) (lf 7583965257) (lf 7583965257)) (node (lf 3187075) (lf 1044925280483164196) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 9371765743541136310324) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107741) (lf 141302814392424) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 6272586620770541846548) (lf 14832853195) (lf 14832853195)) (node (lf 3506477) (lf 127554758180906) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110510650499207) (lf 3342709) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 9372062999808240975958) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 909801896485994504) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 90167738400790) (lf 7449976939) (lf 7449976939))) (node (node (lf 1216014783430770703) (lf 9372026939125384740892) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 61026049777679) (lf 1157555955648282638) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 8781343810401557757964) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727597867061) (lf 7919796246) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810733705035423876) (lf 7527172396562072010796) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 846777897163456660) (lf 1157532867782803498) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14631485652) (lf 84671925010446) (lf 14631485652) (lf 14631485652)) (node (lf 3293453) (lf 8560054953404329705510) (lf 3293453) (lf 3293453))) (node (node (lf 17044242358287) (lf 8855364996966898057270) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 7231754255613330292744) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 7231889370199221420052) (lf 6241755165) (lf 6241755165)) (node (lf 3195205) (lf 909835981346619442) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034107016) (lf 1157503178686709768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 8560199052099731406856) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749316948012) (lf 891806189405683734) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 6420178585566483398790) (lf 9371864810638310735902) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 141298384551958) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 882782497342373900) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077785) (lf 1044919782925025306) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 9372080991117006307372) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 141303082745906) (lf 3825639449) (lf 3825639449)) (node (lf 990910679573102740) (lf 78073110609934) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3473689) (lf 8560172046994641551398) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 9371864826031473524794) (lf 270365) (lf 270365)) (node (lf 516145) (lf 7231790284410349322248) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 8560172037099036901396) (lf 8523604055) (lf 8523604055)) (node (lf 3195211) (lf 127551268519986) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 10000343173) (lf 3490145) (lf 129755526299716) (lf 10000343173)) (node (lf 98967322140804) (lf 9298239987019668127816) (lf 98967322140804) (lf 98967322140804)) (node (lf 117111747322053) (lf 6272586614173472079880) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 1062930883705405460) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743115) (lf 9371864802941729341456) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124849165) (lf 738678858970333196) (lf 33538124849165) (lf 33538124849165)) (node (lf 119860593524939) (lf 6051198665889813790732) (lf 119860593524939) (lf 119860593524939)) (node (lf 13503521126143666798638) (lf 1062957271447273494) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7674638256168252850312) (lf 9150404808059149271080) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686383) (lf 1157555956453589018) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 9396207628) (lf 131405532684431) (lf 131405532684431)) (node (lf 140754603065566) (lf 10335715354) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 120407194837147) (lf 8855364992568851546158) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222637226) (lf 141300532674630) (lf 104466222637226) (lf 104466222637226)) (node (lf 14564384981) (lf 765693303332192276) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 8707746001783609655338) (lf 3309863) (lf 3309863)))) (node (node (node (lf 891803995215036551) (lf 3342701) (lf 129755928952906) (lf 891803995215036551)) (node (lf 1384489) (lf 9150666037728258162766) (lf 1384489) (lf 1384489)) (node (lf 113812943986823) (lf 747672308289945608) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 84670180179990) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7526974222789667537028) (lf 9371864807339775852568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1157506477624295438) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 891789696731103244) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192107241) (lf 111058593857558) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801155093) (lf 9372080988917983051816) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 1157518573862993958) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 882783596853772302) (lf 14027448521) (lf 14027448521)) (node (lf 3416479) (lf 8560172045895129923620) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280076) (lf 8855364995867386429492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 141303082827884) (lf 16980091067) (lf 16980091067)) (node (lf 14967070875) (lf 8559982885914686996500) (lf 14967070875) (lf 14967070875)) (node (lf 3391797) (lf 1071950177722286122) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160359) (lf 9372081016405773746266) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 74774575726600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 91262820859926) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365063) (lf 6715371534432717832222) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524477583) (lf 141297176461332) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 7453223273088327909388) (lf 130306960629901) (lf 130306960629901)) (node (lf 1675405039931916340) (lf 747682208457998362) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7822230220957885309060) (lf 8855355984270085161004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633258007) (lf 1157552658992398378) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 765690005334343694) (lf 51132995510293) (lf 51132995510293)) (node (lf 3244303) (lf 765703204037279782) (lf 3244303) (lf 3244303))) (node (node (lf 52228882882575) (lf 9371900852629469298742) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 5682236760618164142088) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 93468420816916) (lf 16980353243) (lf 16980353243)) (node (lf 3342661) (lf 108859436351538) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 1342130966160048171) (lf 1157515273314795528) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8560262142083443769540) (lf 909801899438981128) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 138554573168844) (lf 1071950177184858134) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 7600842271574581174406) (lf 9372062969021915398174) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 17247387670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104501263) (lf 1062926485121548300) (lf 52232104501263) (lf 52232104501263)) (node (lf 140754200363224) (lf 84670314594330) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 119307280490633) (lf 7822239238048180518958) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639157) (lf 17247944754) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 8560172033800502018062) (lf 65427317907479) (lf 65427317907479)) (node (lf 3391773) (lf 111061815083046) (lf 3391773) (lf 3391773))) (node (node (lf 1319069) (lf 9372026955618059157562) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 666607519426314248) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 107762072190996) (lf 8523603999) (lf 8523603999)) (node (lf 3391821) (lf 129750291808306) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11074117765) (lf 3195235) (lf 8560199086184591867974) (lf 11074117765)) (node (lf 161631296618535) (lf 9372081006510169096264) (lf 161631296618535) (lf 161631296618535)) (node (lf 116561924391109) (lf 8559982879317617229832) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810649) (lf 9933062164) (lf 1810649) (lf 1810649))) (node (node (lf 112711552835723) (lf 9372080975723843518480) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 76969169657868) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860593516682) (lf 7305577262904345001996) (lf 119860593516682) (lf 119860593516682)) (node (lf 139654084812974) (lf 13153894422) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 417813) (lf 7896107275837910876200) (lf 417813) (lf 417813)) (node (lf 11879653521) (lf 1157518573728776228) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 7231790287708884205582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1056895) (lf 765702099962249252) (lf 1056895) (lf 1056895))) (node (node (lf 120407194820747) (lf 8855401021365870575662) (lf 120407194820747) (lf 120407194820747)) (node (lf 104466155389082) (lf 1157554860163170378) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564368585) (lf 909808493555531796) (lf 14564368585) (lf 14564368585)) (node (lf 3506473) (lf 7453376411968333201450) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 13556940874) (lf 40134926016521)) (node (lf 57727112241189) (lf 9372081009808703979598) (lf 57727112241189) (lf 57727112241189)) (node (lf 963883583378350214) (lf 765686706799460360) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1621361843598065704) (lf 765702099425329174) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7527046286980976582788) (lf 9372062965723380514840) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488486540) (lf 1157516373229092878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 76973598752780) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074417) (lf 127551268519958) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525703317) (lf 9297942734051098345516) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 1157536166049300518) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948557) (lf 1071934784021905422) (lf 16174948557) (lf 16174948557)) (node (lf 3547567) (lf 909817292601770020) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 9372026952319524274228) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 17248927854) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 6272631656766815633428) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 891820483057057842) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160357) (lf 141296371245064) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 8560172030501967134728) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 1044926379994693654) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113810124972175) (lf 7600842271570151194654) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218744414351) (lf 1157533965818052628) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 91268860657676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528440148023) (lf 8560054946807259938842) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447000599) (lf 8855364991469339918380) (lf 47832447000599) (lf 47832447000599)) (node (lf 12752191671) (lf 141298653642794) (lf 12752191671) (lf 12752191671)) (node (lf 102762974726248130400518164) (lf 765690009897746446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3408145) (lf 909818389160411174) (lf 3408145) (lf 3408145))) (node (node (lf 105014032031887) (lf 9371909859828724056118) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 7305550239107557474312) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 1044916484390141972) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 1062960569982206002) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624369291) (lf 7895963147455695224848) (lf 13624369291) (lf 13624369291)) (node (lf 96218878664843) (lf 1157532865501102088) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769480) (lf 129751499767816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135039063399170220) (lf 107756703334422) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 44531361882121) (lf 9297933724652820332584) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719401) (lf 141302814277654) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 9395650572) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329366077) (lf 8707745992987516633114) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972878685320454280) (lf 9371765740242601426990) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416622761) (lf 1157533969039278148) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 8560199055398266290190) (lf 14564384967) (lf 14564384967)) (node (lf 3522845) (lf 130853024677926) (lf 3522845) (lf 3522845))) (node (node (lf 29140078370853) (lf 7600977402648716738632) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 747672307484508168) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 891794097865015316) (lf 14967070879) (lf 14967070879)) (node (lf 3424597) (lf 15972810802) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 13221798021) (lf 3342691) (lf 127556637229126) (lf 13221798021)) (node (lf 96218610196615) (lf 9371927886321861476428) (lf 96218610196615) (lf 96218610196615)) (node (lf 116561924366468) (lf 84671522357256) (lf 116561924366468) (lf 116561924366468)) (node (lf 2105561) (lf 765696601867108374) (lf 2105561) (lf 2105561))) (node (node (lf 95118293082253) (lf 9150359763266782461976) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1157533965281181708) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 666609718449569804) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 1071965570347876374) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 9371864816135868874792) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1157552658589745188) (lf 3691421747) (lf 3691421747)) (node (lf 7583965263) (lf 8781316789903305113614) (lf 7583965263) (lf 7583965263)) (node (lf 2105599) (lf 93469494558756) (lf 2105599) (lf 2105599))) (node (node (lf 981886983952629915) (lf 9298239972726016966702) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074909) (lf 17248632906) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 81371645263892) (lf 14564270233) (lf 14564270233)) (node (lf 3244331) (lf 8781559999676346351658) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188989886728896521) (lf 3506545) (lf 130857722298476) (lf 1188989886728896521)) (node (lf 89464347826477860678582280) (lf 9372062998708729348180) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 765686711362863112) (lf 1646665) (lf 1646665)) (node (lf 131957033337000) (lf 909817289648668694) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 43433863553039) (lf 9371765730346996776988) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 1157533965415399438) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 693631311784656908) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445818464107209818288) (lf 15838576662) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339626117) (lf 9297969755648862617644) (lf 99516339626117) (lf 99516339626117)) (node (lf 103366442524836) (lf 141298385190950) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948497) (lf 6272586617472006963214) (lf 16174948497) (lf 16174948497)) (node (lf 3293449) (lf 765703199473877030) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 9150485880549023481910) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 5460866824533992112136) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 747678905359712276) (lf 6241820749) (lf 6241820749)) (node (lf 3506497) (lf 1071964470836232242) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 141303082745889) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125705) (lf 107761266884616) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 91267384262678) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 9150404802561591132190) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 141297177231380) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 7453250294686092181516) (lf 44535523139655) (lf 44535523139655)) (node (lf 1684412239320891446) (lf 93468823470106) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47832447049751) (lf 9298113870836938735660) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 111055640870945) (lf 3825655861) (lf 3825655861)) (node (lf 14832803989) (lf 909805195020877838) (lf 14832803989) (lf 14832803989)) (node (lf 3522833) (lf 91267250143270) (lf 3522833) (lf 3522833))) (node (node (lf 999903581619609754) (lf 9372080996614564446262) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819226783) (lf 666607513118081032) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 81371779710996) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 13556596786) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740957921293) (lf 8855220860888101011472) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266125508746) (lf 1157554855733985288) (lf 102266125508746) (lf 102266125508746)) (node (lf 12175328519692063703115) (lf 5682236762817187397644) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856929839) (lf 129749620244502) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 82209907429036952849072136) (lf 7895990182247599030312) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288702993) (lf 17247944726) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 8707773006888699510796) (lf 122609439695047) (lf 122609439695047)) (node (lf 14020102025498287898684) (lf 8560181047596826542106) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 50029859676187) (lf 9371783754641110941742) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 1157555959272161348) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 1044913186795225102) (lf 5973401673) (lf 5973401673)) (node (lf 3227941) (lf 1044928579018047530) (lf 3227941) (lf 3227941))) (node (node (lf 160532187676709) (lf 9371864833728054919240) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105521) (lf 891787497707847688) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 8781559987581718446100) (lf 17114587343) (lf 17114587343)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1138823) (lf 3408225) (lf 127556503011396) (lf 1138823)) (node (lf 810742502202318980) (lf 8855401035659521736776) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 178125984563269) (lf 74774575497224) (lf 178125984563269) (lf 178125984563269)) (node (lf 729169) (lf 1044916485195890708) (lf 729169) (lf 729169))) (node (node (lf 1207006484530069517) (lf 9150485859658302554128) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 24741897609229) (lf 1157503178955145228) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 8707502790911056789516) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324271) (lf 891820483057057814) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114908697043081) (lf 7600878305864728363048) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702701) (lf 1157536165243994138) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 8707908114877520871436) (lf 131405532717199) (lf 131405532717199)) (node (lf 14093889002893308969054) (lf 129752707727386) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 6107389979) (lf 7600977388355065577518) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 1157552660871446598) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 9530425358) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 11408916522) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 8781695125257353756746) (lf 11208351879)) (node (lf 95668787273862) (lf 9372081008709192351820) (lf 95668787273862) (lf 95668787273862)) (node (lf 179226167279687) (lf 8781388844198808289288) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642313) (lf 1044919782924828694) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835717) (lf 9371765728147973521432) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 76974471954444) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468997) (lf 765688905285681164) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991998988336) (lf 1062960569982205974) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5704687637) (lf 9150548923247225389096) (lf 5704687637) (lf 5704687637)) (node (lf 33538661834789) (lf 11007172644) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 747675606019391502) (lf 5436416017) (lf 5436416017)) (node (lf 3219847) (lf 1071946878650040356) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069837) (lf 7527172400960118521908) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 17248878696) (lf 12685107381) (lf 12685107381)) (node (lf 14832853147) (lf 693635709831168020) (lf 14832853147) (lf 14832853147)) (node (lf 3195187) (lf 8781713122063677227050) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92919001325703) (lf 3211639) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 9372081014206750490710) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 1044909887320375304) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 90167872618518) (lf 7315742795) (lf 7315742795))) (node (node (lf 87420906365067) (lf 9372062967922403770396) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510375) (lf 141296774578190) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 84671790792716) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528305913909) (lf 950294) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954848893111279748) (lf 9150485875051465343020) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1499191) (lf 1157533967294447658) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 738668407570071566) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 8707628905994274553894) (lf 3326221) (lf 3326221))) (node (node (lf 34636696870927) (lf 9150512902146787754038) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 8707493781512778776584) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 8707628896098669903892) (lf 8389369885) (lf 8389369885)) (node (lf 3227973) (lf 1044943972181000242) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 1157506477221642248) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 8707773004689676255240) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944845393964) (lf 909820588183601174) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7600770206283894702214) (lf 8855364983772758523934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 93461307203606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61029271330891) (lf 891789696731332620) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528306077753) (lf 1062934181702942746) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107210760) (lf 7600869301964008489006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 141303216980018) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 78073244827662) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 107763280150566) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 8855364999165921312826) (lf 270361) (lf 270361)) (node (lf 499761) (lf 8559955857719852957704) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 8707745989688981749780) (lf 6376054815) (lf 6376054815)) (node (lf 3244363) (lf 15570108466) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 11074084997) (lf 3514795) (lf 130855037943876) (lf 11074084997)) (node (lf 98967590576260) (lf 9372026963314640552008) (lf 98967590576260) (lf 98967590576260)) (node (lf 112713432342661) (lf 693629112761401352) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827033) (lf 129752305074196) (lf 1827033) (lf 1827033))) (node (node (lf 112709673787531) (lf 9371900831738748370960) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 1157515273583230988) (lf 59926403915789) (lf 59926403915789)) (node (lf 981897982156300426) (lf 6272559594774731063308) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538449985582) (lf 1071964470836232214) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7674638256168252833928) (lf 9371765736944066543656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686313) (lf 141297579884570) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 666610811652964366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140754602934462) (lf 10335731738) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 102814874558603) (lf 9150512897748741242926) (lf 102814874558603) (lf 102814874558603)) (node (lf 104466222637210) (lf 141300532691014) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 81367216078868) (lf 14564384969) (lf 14564384969)) (node (lf 3326247) (lf 8781532978078582079530) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3211631) (lf 1071967769774112842) (lf 1122313)) (node (lf 26940786663461) (lf 9298239990318203011150) (lf 26940786663461) (lf 26940786663461)) (node (lf 118210990497927) (lf 7231871349203642138632) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361844068098120) (lf 84670314397718) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7527046280383705464964) (lf 9150666008041444212760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 141296773808142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 1044912086343401484) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107217) (lf 13556596758) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801187861) (lf 7527055302971760164908) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299813) (lf 141298384650278) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948559) (lf 891790796242731022) (lf 16174948559) (lf 16174948559)) (node (lf 3449251) (lf 891802893958037540) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 9150512901047276126260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 17248911468) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 693635714260353044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 130853293113386) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402121) (lf 9372063014101892137072) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 74774709944328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7181262891) (lf 882796790993436694) (lf 7181262891) (lf 7181262891))) (node (node (lf 96216999387271) (lf 7895963155152276619294) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221927) (lf 747686058761961492) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 738667312487628812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1675407238955171892) (lf 91269800181786) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 2080579607) (lf 9150503889449974857772) (lf 2080579607) (lf 2080579607)) (node (lf 65424633159703) (lf 1157554858015686698) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 7305676343195658960910) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293455) (lf 93469628776486) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431767) (lf 8855401025763917086774) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325111) (lf 6272532570977943535624) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 882786895388885012) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 108859570569266) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476787339) (lf 9371648630159615164432) (lf 11476787339) (lf 11476787339)) (node (lf 1342130966965354539) (lf 1157516372826439688) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7969930299079227113608) (lf 111059801817096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554573168812) (lf 93466273333270) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7600842271574514024582) (lf 9372080983420424912926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 141300532297750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 1071933684510507020) (lf 61028197523471) (lf 61028197523471)) (node (lf 140754200232120) (lf 10335174682) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 828750302635262088) (lf 7896026214343152943150) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639145) (lf 409633) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 107761669537806) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925))) (node (node (lf 1319065) (lf 9298276008120105762874) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 81372987424776) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 7453376399873705295892) (lf 14967070935) (lf 14967070935)) (node (lf 3490125) (lf 15838576690) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221601413) (lf 3228003) (lf 909835984165224518) (lf 13221601413)) (node (lf 161631833489447) (lf 8855365009061525962828) (lf 161631833489447) (lf 161631833489447)) (node (lf 954875284611965060) (lf 8707556831907562078216) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810641) (lf 9933078548) (lf 1810641) (lf 1810641))) (node (node (lf 86321394720901) (lf 6198817661073102192664) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 76974471397388) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (node (lf 131957436039342) (lf 909835981346619414) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 221207) (lf 8855337967672552390696) (lf 221207) (lf 221207)) (node (lf 16174686377) (lf 1157532867380150308) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 7305577264003856629774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1056893) (lf 7231889378995314442276) (lf 1056893) (lf 1056893))) (node (node (lf 120409073901723) (lf 9150548926545760272430) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 1157555959674814538) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 1044916484389912596) (lf 16711885013) (lf 16711885013)) (node (lf 3522857) (lf 108863060230186) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 13556957258) (lf 40134926082057)) (node (lf 31338833174537) (lf 9371909876321398472788) (lf 31338833174537) (lf 31338833174537)) (node (lf 113263121064070) (lf 7231889363602151653384) (lf 113263121064070) (lf 113263121064070)) (node (lf 132506789159081) (lf 90163309215766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 9372080980121890029592) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1157518572252381198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 76973732970508) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057856721) (lf 15570108438) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516071190661) (lf 9371729710346070769708) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1157552658723962918) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 78073110380558) (lf 14027432081) (lf 14027432081)) (node (lf 3383707) (lf 111061680865316) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 9372062981116543303732) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 2105460) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 738671706104954900) (lf 6241869901) (lf 6241869901)) (node (lf 3408193) (lf 909834881834975282) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 141296773898254) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 8707745983091911983112) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 1062940778772611094) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 113811198713999) (lf 8855220868584682405918) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971431) (lf 1157552657516003348) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 765688905822715916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 8707628899397204787226) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691241495) (lf 9298086849239174463532) (lf 3691241495) (lf 3691241495)) (node (lf 12349530278) (lf 17248370730) (lf 12349530278) (lf 12349530278)) (node (lf 14564368581) (lf 93468018163726) (lf 14564368581) (lf 14564368581)) (node (lf 3440913) (lf 1044926379994791974) (lf 3440913) (lf 3440913))) (node (node (lf 122606218076303) (lf 9150666024534118629430) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 7453124191697502322696) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1062930883168059412) (lf 16980353229) (lf 16980353229)) (node (lf 3293511) (lf 1071967769371164722) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624500363) (lf 7527046280379342618640) (lf 13624500363) (lf 13624500363)) (node (lf 837765199746654346) (lf 1157533965012746248) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8560262142083443753096) (lf 1071931485890396168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 108856349179926) (lf 1957999) (lf 1957999))) (node (node (lf 82208726765350394861289480) (lf 7379481348182792060968) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288719377) (lf 141303082745878) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 107761535320076) (lf 114912858300559) (lf 114912858300559)) (node (lf 14020102025498824900700) (lf 8781532969282489057306) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7969822190145161560200) (lf 7600896323561772761134) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 1157536168062566468) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 8781559984283183562766) (lf 14967038151) (lf 14967038151)) (node (lf 3359007) (lf 882798990016790570) (lf 3359007) (lf 3359007))) (node (node (lf 1315079681447624741) (lf 8855355999663247949896) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 765686706262425608) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 108861583835156) (lf 14967038159) (lf 14967038159)) (node (lf 3473749) (lf 7919796274) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 129755660517446) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 9150666036628746534988) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 6125057697579801018376) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 84665750994966) (lf 2105553) (lf 2105553))) (node (node (lf 112710479126669) (lf 7379481339386699038744) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 1157552656979132428) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 81373255860236) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 108859436351510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946361877) (lf 7896134297435675148328) (lf 1946361877) (lf 1946361877)) (node (lf 3959857203) (lf 1157554857613033508) (lf 3959857203) (lf 3959857203)) (node (lf 5436465169) (lf 666610817961197582) (lf 5436465169) (lf 5436465169)) (node (lf 2105597) (lf 882795691481907236) (lf 2105597) (lf 2105597))) (node (node (lf 981886983818403978) (lf 9372026949020989390894) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107765) (lf 1157554862176436328) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 81371779481620) (lf 16711884953) (lf 16711884953)) (node (lf 3309867) (lf 909820591002435626) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188989886728962057) (lf 3539313) (lf 15972860014) (lf 1188989886728962057)) (node (lf 89464347826477860678565896) (lf 9372081013107238862932) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535120453701) (lf 93467615510536) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355079848104) (lf 1044925280483049494) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 43433863667727) (lf 9150485866255372320796) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841409253391) (lf 1157536164438687758) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 7231817308207136849932) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445818464106941382832) (lf 130849669234710) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117108525670533) (lf 9371765739143089799212) (lf 117108525670533) (lf 117108525670533)) (node (lf 103366442524820) (lf 141298385207334) (lf 103366442524820) (lf 103366442524820)) (node (lf 1761493) (lf 693632411296284686) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 7231889380094826070054) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 9371846809433940754486) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 630578716099051528) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 8560036929110215540756) (lf 8389369941) (lf 8389369941)) (node (lf 3522881) (lf 107759924707378) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7379454317793297612932) (lf 3391869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 141303216980001) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 7453376393276635529224) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 11140382742) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 9371765731446508404766) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015105872015) (lf 141297177247764) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 8781415867995595816972) (lf 44535523106831) (lf 44535523106831)) (node (lf 1684415537855774774) (lf 882790193923768346) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1253401) (lf 9372026947921477763116) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 111059332055090) (lf 3825655849) (lf 3825655849)) (node (lf 14295802005) (lf 1044913185855258638) (lf 14295802005) (lf 14295802005)) (node (lf 3375385) (lf 91267384360998) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627843104910) (lf 7527172404258653405242) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 6051198663690790535176) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 9932521492) (lf 6376087631) (lf 6376087631)) (node (lf 3490121) (lf 1062977062656868402) (lf 3490121) (lf 3490121)))) (node (node (node (lf 42333143965709) (lf 7600878292670588829712) (lf 42333143965709) (lf 42333143965709)) (node (lf 102266259726474) (lf 1157555955245629448) (lf 102266259726474) (lf 102266259726474)) (node (lf 1486237360290627659) (lf 6272532573176966791180) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574799) (lf 130849266090006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849055752) (lf 8855220874082240544808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703085) (lf 1318934) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 8781559983183671934988) (lf 131405532717255) (lf 131405532717255)) (node (lf 114852675792886373586534460) (lf 8707908122574102265882) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 7600959373956556062766) (lf 3959660571) (lf 3959660571)) (node (lf 16711622809) (lf 141300398456900) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 127552879132686) (lf 8120901719) (lf 8120901719)) (node (lf 3260709) (lf 1062942977795964970) (lf 3260709) (lf 3260709))) (node (node (lf 1315079681447624741) (lf 8855365006862502707272) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 909801896485765128) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 909808496374530068) (lf 14966972575) (lf 14966972575)) (node (lf 3211609) (lf 108864805060676) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 9262121092) (lf 3440993) (lf 1062957271984472132) (lf 9262121092)) (node (lf 98967590600869) (lf 9150548940839411433544) (lf 98967590600869) (lf 98967590600869)) (node (lf 178126521434181) (lf 74774709714952) (lf 178126521434181) (lf 178126521434181)) (node (lf 663585) (lf 127553281785876) (lf 663585) (lf 663585))) (node (node (lf 1207006484530167821) (lf 9371846788543219826704) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 59926403964965) (lf 1157506477490077708) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813212455051) (lf 8781289767206029213708) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826438094895) (lf 909834881834975254) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6493974569610265067656) (lf 7896026211044618059816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879702697) (lf 1157552657918656538) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 127552744914956) (lf 131406606491847) (lf 131406606491847)) (node (lf 14093889002892771967038) (lf 130852219371546) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 87421711769739) (lf 7896125293534955274286) (lf 87421711769739) (lf 87421711769739)) (node (lf 105015911211163) (lf 1157554859894734918) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 738671705165316116) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 7453367404769078444074) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 127556905664586) (lf 13355835527)) (node (lf 100066833784966) (lf 9150548944137946316878) (lf 100066833784966) (lf 100066833784966)) (node (lf 179226167328839) (lf 738665113464373256) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 1062934181702746134) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552966797) (lf 9371846792941266337816) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 141296640376844) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 76969169567756) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991730552880) (lf 1071967769371164694) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 29139004497941) (lf 9372026945722454507560) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 17248321572) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965201) (lf 765690004797308942) (lf 7583965201) (lf 7583965201)) (node (lf 3318163) (lf 90167872733220) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 9371846808334429126708) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107373) (lf 1157555961956515948) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 7231817312605183361044) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277107) (lf 1062942978467528746) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289447) (lf 9372026973210245202010) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 1062924286098292744) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 11006148630) (lf 7315742763) (lf 7315742763))) (node (node (lf 96216999387275) (lf 9372080982320913285148) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 141296774594574) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 6272631652368769122316) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 966678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813060) (lf 7600977387255553949740) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 30239992635415) (lf 909820591874850858) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 747675606824828942) (lf 64327403610181) (lf 64327403610181)) (node (lf 3162383) (lf 8781415882289246978086) (lf 3162383) (lf 3162383))) (node (node (lf 52228882915343) (lf 9371873831031705026614) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 5460875831733246869512) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 8781415872393642328084) (lf 14832853205) (lf 14832853205)) (node (lf 3260741) (lf 1062958370958917682) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 32438747504683) (lf 141296371154952) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 8781559980984648679432) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091597) (lf 1044928579017981974) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600842263877932630150) (lf 9371873817837565493278) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 93467145748502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556239) (lf 909804095509250060) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955258445145505848) (lf 1071941381091901466) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 6863008546213539004462) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 7785037857) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254343) (lf 9529868302) (lf 65426915254343) (lf 65426915254343)) (node (lf 3522841) (lf 8781541983078813581350) (lf 3522841) (lf 3522841))) (node (node (lf 270353) (lf 9371873833230728282170) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 8707529810309797806088) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 8781532965983954173972) (lf 8523604047) (lf 8523604047)) (node (lf 3293515) (lf 1071986461069115442) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13221568645) (lf 3539297) (lf 13154287684) (lf 13221568645)) (node (lf 1368103) (lf 9298276015816687157320) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 7231817306008113594376) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 1071938083094380564) (lf 1827025) (lf 1827025))) (node (node (lf 95118293049483) (lf 9372026932528314974224) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 1157516373094875148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 113263389532298) (lf 666609714020384780) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507191861423) (lf 107759924707350) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 188437) (lf 7527172394363048755240) (lf 188437) (lf 188437)) (node (lf 11879686289) (lf 17248239642) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 5682263785514463297550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153061708313116862) (lf 747687701452734500) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120407060603019) (lf 9298086850338686091310) (lf 120407060603019) (lf 120407060603019)) (node (lf 855787295844155546) (lf 17248600134) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885015) (lf 882786895388655636) (lf 16711885015) (lf 16711885015)) (node (lf 3424553) (lf 882798993372381226) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 1071967769908330570) (lf 22541666230281)) (node (lf 31338833174565) (lf 9372026966613175435342) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393151111) (lf 747672312719130632) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098088) (lf 10334978070) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7527046286980976582794) (lf 9372026936926361485336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 1157509776159227918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 1062926485121318924) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192107185) (lf 1062977062656868374) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321931657349) (lf 7600842279266732589100) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 1157532867514368038) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 1044913185855029262) (lf 14027448465) (lf 14027448465)) (node (lf 3482023) (lf 108862657576996) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 9371900851529957670964) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 141303217029230) (lf 12685058205) (lf 12685058205)) (node (lf 14698504347) (lf 84672327663636) (lf 14698504347) (lf 14698504347)) (node (lf 3473717) (lf 11409457194) (lf 3473717) (lf 3473717)))) (node (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289445) (lf 9372081028500401651824) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 9127215112) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 891803990382395414) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 7527046288075924013086) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221903) (lf 1157516373631746068) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 6272640659568023879692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69827109511255) (lf 765696602404110362) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650343447) (lf 9298077842039919706156) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465954168998) (lf 1157555957527330858) (lf 104465954168998) (lf 104465954168998)) (node (lf 12544200349672429617172) (lf 7453250295785603809294) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3326223) (lf 882796790993535014) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572614550798350) (lf 9150548930943806783542) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 639585917232857096) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 891794094777843732) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 13288128562) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624270987) (lf 6715326490739862650896) (lf 13624270987) (lf 13624270987)) (node (lf 1342130966965370923) (lf 1157518571849728008) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8560226109437932765320) (lf 8781695088973470040072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957301805228) (lf 93466407550998) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1187857) (lf 6420241649148895789096) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 141300800765974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 76973598982156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072701) (lf 7305793443383040573466) (lf 2072701) (lf 2072701))) (node (node (lf 972865490711117960) (lf 9150404811357684154414) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12416639129) (lf 1318962) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822102) (lf 8560181040999756775438) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3473693) (lf 129753513033766) (lf 3473693) (lf 3473693))) (node (node (lf 1319057) (lf 9372062984415078187066) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 693629111150755848) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 8560181044298291658772) (lf 14967070927) (lf 14967070927)) (node (lf 3457359) (lf 130849669234738) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 11074183301) (lf 3260771) (lf 111063962566726) (lf 11074183301)) (node (lf 161631833538599) (lf 9298086866831360507980) (lf 161631833538599) (lf 161631833538599)) (node (lf 112163609419908) (lf 8781343808202534502408) (lf 112163609419908) (lf 112163609419908)) (node (lf 2105565) (lf 738675003700232214) (lf 2105565) (lf 2105565))) (node (node (lf 95117487743109) (lf 6346436649659320827928) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577771) (lf 882794047046451212) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162635) (lf 8559955859918876213260) (lf 59928820162635) (lf 59928820162635)) (node (lf 1144046262788145326) (lf 1044943972181000214) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 417815) (lf 9371846801737359360040) (lf 417815) (lf 417815)) (node (lf 16174686353) (lf 1157533966891794468) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 7453151216593801478158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1056889) (lf 7305676355290286866468) (lf 1056889) (lf 1056889))) (node (node (lf 837756402579759242) (lf 9371909855430677545006) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107771) (lf 141300801110090) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 1062930883167830036) (lf 14564368537) (lf 14564368537)) (node (lf 3162411) (lf 8560199070791429079082) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972293469110281) (lf 3457393) (lf 130857453863016) (lf 1188972293469110281)) (node (lf 57727112241161) (lf 9371927890719907987540) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661167575174) (lf 7453250292487068925960) (lf 117661167575174) (lf 117661167575174)) (node (lf 136355549880520) (lf 882795691481792534) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 25840603766799) (lf 9371720694350722990108) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 882794047180668942) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 9395421196) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107210014928) (lf 1071986461069115414) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117108257235077) (lf 7822230229749414133804) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 1157554857747251238) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 78073244598286) (lf 16174948553) (lf 16174948553)) (node (lf 3178761) (lf 129753378816036) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 9372080995515052818484) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 2105462) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 7305649324896429572116) (lf 8389369947) (lf 8389369947)) (node (lf 3440961) (lf 1044942872669356082) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 141298653020193) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035271) (lf 8781532959386884407304) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930564993069) (lf 1071947978161569814) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113810124955787) (lf 7896026205547059920926) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 1157554856539291668) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 7231889365801174908940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1684415537923154006) (lf 8781415875692177211418) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 5838725143) (lf 9371873825534146887724) (lf 5838725143) (lf 5838725143)) (node (lf 104465954168998) (lf 141300398063666) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368533) (lf 882783596854001678) (lf 14564368533) (lf 14564368533)) (node (lf 3457297) (lf 1062940778772709414) (lf 3457297) (lf 3457297))) (node (node (lf 122608365592731) (lf 9372026953419035902006) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819292319) (lf 8559928836122088685576) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 1071938082557018132) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 111058459639858) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7453250302387237781643) (lf 9371720687753653223440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102266259734699) (lf 1157536164036034568) (lf 102266259734699) (lf 102266259734699)) (node (lf 1663051) (lf 130851011411976) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 111055640870934) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 82209907356971112272592904) (lf 7527055300772736909352) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583703087) (lf 141303216979990) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 108861046964236) (lf 131405666967751) (lf 131405666967751)) (node (lf 14020102025498824900668) (lf 882790197279359002) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1269787) (lf 8855274920576303972398) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1157552660737228868) (lf 16711622837) (lf 16711622837)) (node (lf 122060287959238) (lf 111060204470286) (lf 122060287959238) (lf 122060287959238)) (node (lf 3178789) (lf 891806189405749290) (lf 3178789) (lf 3178789))) (node (node (lf 160531650773029) (lf 9150503904843137646664) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 74770146312200) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 8560199058696801173524) (lf 17114587351) (lf 17114587351)) (node (lf 3539285) (lf 950322) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 9597689991) (lf 3211625) (lf 130855172161606) (lf 9597689991)) (node (lf 100617059360903) (lf 9372026965513663807564) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 738665109035188232) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 882790193923571734) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552868493) (lf 7600842268271616311320) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884139) (lf 1157554856002420748) (lf 130304812884139) (lf 130304812884139)) (node (lf 59929625469003) (lf 693631310174011404) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856913457) (lf 108859570569238) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704458261) (lf 8855364989270316662824) (lf 5704458261) (lf 5704458261)) (node (lf 3959873587) (lf 1157555957124677668) (lf 3959873587) (lf 3959873587)) (node (lf 7583965261) (lf 81373390077966) (lf 7583965261) (lf 7583965261)) (node (lf 2105593) (lf 891802890870865956) (lf 2105593) (lf 2105593))) (node (node (lf 981886983952621706) (lf 9372062977818008420398) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094009373) (lf 1157555961688080488) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 9932292116) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 909820591136653354) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432583) (lf 3178869) (lf 15972876398) (lf 84122371432583)) (node (lf 97318121824421) (lf 9150666042126304673878) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 882780298319118344) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621220008) (lf 1062939679260966934) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1215997190170869775) (lf 9371846795140289593372) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 61026049810471) (lf 1157552657113350158) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 7305604284502109274124) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818463007429755056) (lf 130849803452438) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117110136348821) (lf 7527109346167288709164) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217803412) (lf 17248337958) (lf 101167217803412) (lf 101167217803412)) (node (lf 1794261) (lf 7231817309306648477710) (lf 1794261) (lf 1794261)) (node (lf 3178765) (lf 7305676356389798494246) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615890572) (lf 9371864823832450269238) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341791) (lf 6272523563778688778248) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 91269397528596) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 107760058925106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767399558) (lf 3416479) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 17247928353) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 8560181037701221892104) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 93461844148246) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198697607) (lf 9150485867354883948574) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458746023) (lf 17248190484) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534087) (lf 765688910386118668) (lf 52232104534087) (lf 52232104534087)) (node (lf 2039929) (lf 891797393312727066) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 9298276000423524368428) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639543) (lf 141300800766002) (lf 8120639543) (lf 8120639543)) (node (lf 119311307415701) (lf 1062927584633176078) (lf 119311307415701) (lf 119311307415701)) (node (lf 3408153) (lf 11140481062) (lf 3408153) (lf 3408153))) (node (node (lf 999903581619609742) (lf 8855337977568157040698) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325151) (lf 6124985639985762959368) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 7305793440084505690132) (lf 6376087583) (lf 6376087583)) (node (lf 3539273) (lf 1071984262045827122) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42334217707533) (lf 7896026197850478526480) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 141296371925000) (lf 1417261) (lf 1417261)) (node (lf 1486246156383649867) (lf 639588116256112652) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 69826572574767) (lf 7785037846) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724190736521) (lf 9150368779262130241576) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 2105366) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 909804098328018956) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754468831452) (lf 127553684439066) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 3959676955) (lf 8855337970971087274030) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 141300398473284) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 129751902421006) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 1071950177184923690) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 9150512912042392404040) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 1044909887320145928) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 909808496508747796) (lf 17114587295) (lf 17114587295)) (node (lf 3539291) (lf 8560199085085080240196) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p39374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468c374884d109e1cac396885d106a1aa430185270dfa220c1d1809f22fd468e303811b0e361c7c4ec861b07fa0fe42c3817111494686303811b0e3a1c6c38f89d913b60fe41fa86c3067a268a8cdd05504d9181e38d871f13b2461c48683670e421c74335866d2312276c388861b07fa0fe48ce89cb233646848d186e90d86268c30391a5233e220c01788a5027205d28cfc61d07fa0fec8cf51a58e421c7c31c8a788c0f1c6c39089d706021c7c4ec83672312193c388802d047a1e3c3c8872d0e5e20d43b186a90c0e148c2938167137a220c02988a4a3471c4438e871b13b61c7c4ec9189230e24341b3919d139615f429e89d2a3431c6c39089d706021c7c4ec83670e3a19ac33691890c9e1c4430e83fd07f6213c429872d0e5e20d43c886a9047a149c0168883233f027c086519d8d8216042de86e90aa2445c426519ba30e1c8438e866b092a19b413f91890e361c7c4ec89db1396465c56a855d17422ddc3619199a32610228cbc71f232b1c8431c51938f96464685c81faa31f437410a518d8efe436640087c88f031e0486c8408a3171b0c31b8ba0a30f1c8438e9186a3131c6c38f89d90e3a1c844eb8627121a461e1fc866d22161c6c38f89d90e3a276c4d186c31769461635280b50cea0baa8c1c71d0e36276c38f89d9139646063608bb48ecf1ccc3b3517f837e22ea8bec04922f7013c0034add95ba1b8456a5179938e17a446e51778b8a06b28bac40522e718843e0917190b220428b7cb4d153e0a1458e516d8e421c74336516b8c360ff41fc8170a2d3005c8b3c071000d45961fa83ef0719458e32d8ba8a2c32d345d382bf166d457e5c784e117654576035819ea2b71c8438d8690a2b3019400351578c3a186c00a800908e9455624e828501e221d28a9c03b21971e0c39bc8590e6d1e363c690cb084945461fd83ef0052009c172514f80d6001a8a6c32f03f5452e390871d0cd545262e6818f0379451e18681ff04b1447e2be871706be0f0c36983e70dce447c3db51378a6244da88ed11d0359449e308871b224d45161f7861103b906360c68006a287019405651418f560cca89fc1eb07520f341ff512187aa448289ec305056544de205846ca25714ac2f791372256187c2428a998b26106a35fc7210a6e1afa54bca9715320ffa89dc40b0b9e133a89cc7210d7d44de2e385c9083544d6242850ea0a71884829826aa2671a74345512b8a5644ac30f51318b62150a897c22904b144b60ff8262a257114428751298856001a893c6930a29449603280a8a2471ccc407512184320d3a88fc72d109d4476304876b10be201288dc1eb0bae029c0de51198a9e201488bc85f0fe1202e398880b0c111fb6215802a8f47170432f829109561e8c40687ec90cb219c432511590be1eaa889c261005211ca545c30d075a07fc5468a8b07fd444618683ad03fe0ab2592cb25164e0ffa887c1ed21f6186c1ff510d835a0ccc3b688510f59442e0ff9109875a0cea0b6c1ed02d9441e2058474959b2b3456783fe96532ca459583fea20b0f341c451038052001a880c3350482082a87fc59721f541f683e826ca1fb07b42cd8172a1f707b40b950a58c42429410950f98e961f4287bd04d0fc51c561d18714a1eb1e1c3a5c8470e951ec643387b08e2b1c542e283e7035a1ed4879c85f0ed543c61f3883710721ee2877c7150e321982876c85f106543ae2298430a1d31e5c412c8591049439e15f82c31569439630e83fd07f6027c08450c7a18e108a871c8010fa9438615e826ea1bf084c0fc90dda1221e0a85ec06321311e7e390871f21791ca6394879ea1b71e7c20290d98e521f2a86bc007001a0ab286ac64d090641f413750d3a0e6108a868c217219f1ca43c650cd8f1a109c865c7290fad1d2642d8748a1931c8438f86370c7210ec11584230426431e3ea88010f1543160078416a187003c00350c1802e001a85fc7210e3e18a431589d4a17b18a43158a3ea0d741ac31047e5908e1f9285dc6430c4142e63948780a16f1c8438e90a2a16b005425b841aa1671c8438e83fb07ea01a400a84b70cd60abc05850b183f642be8488796a1571c8438e90aaa15b1a1c33f89c2a1570a7433650a988a618da853c621214b1e1442d8812a14712d433550a1846607e284fc2c3042d42765d884e11719426e2208422a1330054003509782562b6a84ac61b0c2e005c00d85628f4b41343d25093868e2bea582c1191609424642c877696172c2c08c8b648e7f216439f508f803215740a4508da0f61202845d0510fc91e9e41887a6a113010c085508781fe007c842c06301cd420e324864b1691420636a899ea0ff1b4c518506b90321f9c24149338e421c748358932a0e341c4202507d8f3a1f9e40087e6a0f71f9c3108727103141e60319077804e001a83ac42720e7416c3f150718fc241be42c87c0a0db08ac109506b8e421c7432e865f133524ce4998659126141a61a68214a0cf068c043506580c6418e00f8006a0c3018c003505f850e07ea82ec81320b7216c3e750598c42414c137479b908e1e6a40ac8150c41415e3928785042d252614484a11291415631090538f3641464238814a09f1e64826c85b0f09412e57b82bf15d14126390871b05aa1a4a823cb4b057e2e7a822c523060218a4353504387f60fe410c825aa083187430d842908d5) (ReplayFast.packedGroup 6 0x26f431285850a461c441b486e9109e1cb40d581e50eaa22ec04d8883060603f20d5c0790e361c844eb871f13b203444de86250b0a1c744ed871122fe06ac32c8883013e26fa254c7210e3e18da068c6070e361c7c4ec872113ae1c744ed84e5137e196406889cb0d822ea2068c71b0e42275c27289bf0a3e1c744ed86590b8212a401686070e3e2764388861d0c36185c1fe83f513a6100406884730c4615ac46e888306061aa4419872b0fd612ac03c807d117606fc09f89a3138f1b0c5d448dd8e361c844eb871d13b613944df8659095200b4303861d07fa0fec08580cd019e25cc4e386970d022e9a2b5c61d095200b430d80d108e6188c4e9840f08021c6c39089d709ca26fc28f871d13b619642e0871107fa0fec881807909561fac39588330d520c0c44190bd0215071e0ff834281a3274c20784010c0e1c6c39089d70e3a276c27289bf0cb2296c28f85c1095200b438f89d90e220fec1fc83ef08a615ac5ce8627121a098c1308229220601e446e84ab038e1fac3958753100a20cc30480d1110602b418180f905364612068c71b0c3a0ff41fd810b01aa03448bc51038e3613944df84a9005a18741fe83fb021a46fc44149d38e361c844eb871d13b613944df8659095200b4303861d0c360ff41fd846d0ad6440c4e9810d153e220c03e91bf027a22ea4e9d10311ba274a881c4a9005a186c38d872113ae1c744ed84e5137e196430383fd07f2440a46ec71b0e42275c38e89db09ca26fc32c860707fa0194031914516122b0446e81c315e9274e00884a9005a186c30e846d000e15ae38d872113ae1c744ed84e5137e1964254802d0c0e18441fe83fb07f20fd41f78027085a077c8878af513a623740a888a489cb12a401687210e3e187430d84e50ad6102c31c84748ad71c6c39089d709ca2434254802d0e3a276c30d83f90ad6196c49e919f110600bc8dc456b8e3a1c6c4ed871f13b2272c36086071751139627286070ad62ea2881cad702ea2294820c15f15e91a8e00880068ad712a401686070e361c7c4ec871d13b6187430d861707fa0fec1fc86c10d86272c4d1840b226e158c09f84cd09ae00440348007004e00a4085914701511396254802d0c0e1c6c38f89d90e42275c38e89db0c3a186c30b83f90cb646ec49e919f1106139426684d708ea11b40348079014a029c31188bb038e06ac36189a32206451a0e3c71b0e3e27642be89d3085a001a0d5c71d0e36276c1d185c50e42275c293830303ce1c7c4ec871107fa1ba4426884f0e561cb43b58755100e06ac07c860902ee071c05a914511b9139638d872113ae1c744ed865b127a46ec254802d0e3e2764388861b0c2e0ff41fc83f50802102c4e586c10b0216f427286230dd2213439587f10aa6046c0ba88a50252461a272c71d0e36276c20589cb0e3e2764360840d0e42275c254802d0cb624f4303861d0c360fec1fc83f508e60984014822917421a745d782d5236e0aca254c6070e361c7c4ec872113ae1c744ed83fb07f21a8c3118627121a12a453d82630cb624f40ff89a30d8629fa254c71b0e42275c38f89d90d46189c48686230c0e1c744ed8711235a46bc02b804900aa013c452888303ca161c29391a9137e170432c91bf00f203f43a987550eae1d64395872d0e5e1cc43f58761101220ec25584a902ca1824352840109ca271c82089d30ad62eaa8dfc71b0e42275c38e89db0cb2181c30b83fd07f60fd454f807d00fe22ec49e81bd22ce0aca8d4c71b0e42275c38f89d90d46189c48680551106015c452804f009246bc8d686070c3a185c8d484d70816460a8dec1bd235701cc00351a98e361c844eb85270e3e27642c381e500f203f43a987550eae1cac396872f0ed61d843dc880902ca073445d91a78122001a0e6c71d0e36276c388861107fa0fbc2e283a30c1206ac1f381cd02ee076c46e46a38c0e1c6c39089d70e3a276c30e86170d46196c32c893d137e46ec8d591a909ae01e404f80a7110622ec0f383030b8a0e8c8d187530e561dac8d381aca3771c6c38f89d90c360fe41b491af237343ec45251b78126001a8d5c71b0e3e27644e5871d13b61b048d58a7ea36b07fc31c51ab8e361c7c4ec89cb0b021c744ed86c10e221ba4427872d0eaa1c844eb86a30cb226fc32d893d0c0e187430b91ad2346135c2338ba0a34701e404f888303ce468a351c6070e361c7c4ec872113ae1c744ed871114f62e7422e8467235a1a8c41a872d109e46bc8d589cb0d82160437451ab8e361c7c4ec860714f646bc5ce845d08ce2de45c3843b0a8a46ac2be84252367101c8d8d06f0f9946be1b38369121a015c45251ab8c0e29ec5ce845d08ce1c6c39089d7235a1a8c41a872d109e1d8452d871f13b21c744ed87110c36185c37486e70d8646ac2b189a302ca04e445246a38c0e1c6c39089d70e22187430b86110d521a8c28f851b0a4e19d44df89c71106135c07f8514a35b0c04181890d00aa220a8d5c6070e36186c3088b9d08ba2e1c2bb856d13a546a6303871b0e42275c38e89db081626fc32c8a7b08ce2e728d3c61b0c2e469608d8562a347149c07e51a18606149c3545189873a1bf28c3c8bb014e06fa8bfc3a30b8a1ba437e884d10be2172303c7210e3a19ac33691890c9e1c6c38f89d913ae276c388861707fa0fd48c3890d06ce0c04303811b2342)) (q (ReplayFast.packedGroup 6 0x222c0f383030a4e03f43a9872b0f421be44d481ff12a2196c1d082908df31c6c0e2805711560154445871f14461c7451286c30df10716328801322961c6c38f8a230e3a28943908a1f0c360ff41fc81c50d861b044d48a1903fe254432d8a7b131204fc47149898c3a0ff41fd80b30162018c08541c58ca2004c03c81f10e3e1c6c511871d144a187430d83fd07f60fe40e2888b0216018c4c488c1016217141d181ff13520d944f1811b024e422a4f1c1e322192626328914b0e361c745128721143e026c8a048e382ea2b5c82088aa838b452c38d871d144a1c8450f81c503fe45020e2c7210e36287c293830303ce194403c81f10e3e288c38e8a250e22186c1fe83f913520e741b286f9115605d408d83330f561eb4395872d0ea61ed43b680f907ce07148bb88c0838b02d438d83fd035e451447181c516191be638f871b14460d9438e8a25073a1c8450f830303ce194400987110c2e0ff41fa85872206046c09388c1037601948b1872b10ba1be41f387b70e5a213c88a46f98e361c7451287111312238c0c58a1b0b6e1be24c4c71b07f20fbc1df83c7078a278c4c480d1031a086c1a751638e3e1c6c51183650e22213488ac6e90c46444c00351038e3e1c6c511858706ca1c74512839d0e42287c293830303ce194403c81f10e2218441fe83ef06661eac39587530ebe1ed407c816307ce02d40e481df11c519460f8914b0e3e1c6c511871d144a1c8450f861b0c2e0ff41fd83f907ea194431186250c4e27ec48d89d91116440c0f39163056607fc4d4839d230606fc460911504c205d44559049024e2b6434e8ad6a22b0d9401680571156161c0938167066644543af51838e3e1c6c51183650e3a28941ce8721143e189c48d862513f6452c08d83330f561cac3af9183005a015c45591858b0e059a8c1c62307f60fe41308ba90d3a41245d751138c3a186c1fd83f90092444a8bcc02904c1458e881871b0e42287c8a5871d144a45068b18950a2071c6c38f8a230e42287c328862513f6189c48d89d91116452c38e8a250c2e0ff41fa86c30d8226a450c81ff0406254444188c1027e06fa4ecc61d07fa0fec02a810c8ca3452c38f871b14461c745128721143e185c1fe83f50ca226a488181ff13b22544460865b037e2ea409f86c11431440e8cb8ba4a11705d445549d98e3619444d48ba522961c745128721143e18741fe83fb03fe080c12a8951021a220c44547258e421c7c12286388ca3452c38f871b14461c7451286c317521c6c38e8a250e42287c32887250c411f3e1a480d08e4b204c39287cf0f0a204439187c10e3e1c6c511871d144a1b0c52f839d174a1c8450f861d07fa0fec31c863704560954122843b021a2cec4458213042a0c0c202911f16fa10942298b8a93af2d8408c8b0693971884845847e937f009400349bd880a268e8c681f6927b1c7c38d8a230e3a28941fc83f50d861b044d48a190686046c09f8139118222ac0f185c5074606b42c3836902ce24363b5885f0ebd22ee3978836914b0fec1fa82b700ce0aba441c1a104fe196c03d80b3153d1a86390871f17422c8412a86408c0f0d3453344e594ea29cc2208a78839b010400341ab87f60fe412d8261001a418a068c7210e3e1c7438d87110c36185c4ed89d713b203444de85230b0a18948c181ab114a07941b484e5127a0bf432d86a9106a1cb43b087d9039a059c881844c839b073403c871b0356229406889bd0c3a0ff41fd802d0062043444141cd8e361c844eb80d1137a148c38f89d90c4a1c744ed84e5127a196c38882fd0d5220dc39788090f7220d4396876110661cac3d0876b0c0e2ea436189a3074206ac452836903ca460c2c283f907ea0a440f88343023604fc0b181cd1175139638d81ab114a460c39089d70e3e276406889bd0c4a181c38e89db0c3a0ff41fd83f907ea139436189a3139626fc32c8b9d12e60d0c15782b7028204fc03386a1000e02ac016803502162434012914692e71c8438f81ff0c811a86303871b0e42275c38e89db0cb229ec38f89d901a226f43128b9d0b8206ac452836923061614291871107f60fbc03c91410d521a8417b8301060619d44b9890d1106093407f82eca283079430d8617106620d4395872d0fd61d842558167220710048d249cb8e361c7c4ec81ab114a0da40f280d1137a161439089d70a46272c8818079014e027c45d88830606468c3a987550eae1cac396872f0ed61d843dc8809039a0592881c9cb0e361c7c4ec871d13b6139436189a3035622941b4872113ae03444de86250b0a148c303861d0c2e0fec1fa84d7056e10040f881ff089a24343ef8301047a274e399879489cb1c6c38f89d9035622941b4872113ae03444de86250b0a148c303871d13b61c4430e861717521ba432c8853137e1cbc3ed89cb089a139420084d693971c6c0d588a501a226f40168031233e220a0d5d1830e361c844eb871f13b203444de86250b0a181c38e89db0e220fec1fa89cb13a645ac08d81390266268c45d839d06ca1ba40d5884d056e1cac0f8914093a7460c38d871f13b21c744ed86c30ad6268a4e5d1830e361c844eb871f13b203444de86250c0e1c744ed861b0c2e0ff41fc83f5127a196c5ce8ba90d86268c09c8563068605d400788dd84aa08222b5c13922d5139603c871b0e42275c38f89d901a2) (q (ReplayFast.packedGroup 6 0x24a432080b90c522afa8d6c61107fa0fbc0ed51a98e3e1c6c8a58193025e23141d186f50b7a151408d87110c3a185c37e88630e621dc40d681a900f2133c8d68135235e46a400351af82ee1c7c38d83fd091201bc524914502f623aa8d6c71f0e36187430d8b7d17160524005846d14fe110c508412f8e3e1c6c30e861707fa0fd40978131136a1b1c8d480070122133c03981bca3532e2c5be861d0c3646a4023846ca3531c8438f871b1422110c2208a7f1742011432046f58e3e1c6c0f181e5118a22cc0988a5f0d8e26d20c9d14b0a8a1c7c38d861d07fa0fec00c84c908321bd40c981e503ce22cc44880530219290e3ba81ce83271c6c37a871f032615e4521861b0c2215da88cc8670ee9064e38f871b0dea1c84526914b096a006420085bd0e2218743089119032646a43044193a296006425a86f50a8a10648d6871f0e361c8430e8611235e29240c988eb0bd228c4286850f00d6001c06f86928327186c1fc81930316001c0a2804721f546be38f871b0c3a18442ee85df146223ac28780dd01ae001a8d6c71f0e36185c30891ad0b6229228d6c71f0e3618441fe83ef0bbe076c47551a98a36149c4308a311122143c0648006a23316f408d911890c31c6c38f8721149a1874308851b0a4e28c444880cf0a1d1bd620085bd02361c4436085810aa61fcc39688610de9469603a8006a3471c7438d8a3d0c3a186c5bc8403142611ac236871d0e362ea438f8a51147a1b144db83f907ea0cec005825504121c8438f91b4a33b006420d519587421bf4430872d0fe615428c5c167121a06b2422c85b1089461e032914494a7022c00349a989ca111c4d448c18e421c7438d88c114a6293a50fc3fb07ea0adc4608a1ea307004c8b151778022458e0348006a28346342035115821a223a452c8a5000d44363158926a2072dfc24d8b98a1db189c48b48a78c3a186c23a87210e3e1c6c45788b3138e229a84bc03314f1422e38e871b0c3a186c30883fd07f60fe41f7908b004e00a408581df21f6224c47688b5212612a43f6842d1466291405c81511559424e38e871b0e3e29443908a4f0c3a186c23a8a130c4a00c453c508b8e3a1c6c38f8a510e42293c30e861b08da12a44e38a12a08315dc58ec71f0e3a1c6c52886d31489294e32e89629447096c0248636943f1c7438d8721149e18741fe83fb07ea043415b889312c601fc32e8a9e91831c8438d88c094330fec1fc83f507de008488749c78c4a13945bb89a988862e124a8c7210e3e186c30e846d0c821c6c50888b3125200d4272493d8e421c7c320871b149a22bc4938a0d0c5600d453c491b96d6424c59e48c18cb2197c4ae48ab8e421c7c30e861b08da18da445c38d04f9213636190968def1ba43d5885f10990716390871b143e1c74512888b0cb61bdc31181c50e3e288c38883f907ea0cec4d486c306ca2c845b4832715b622ac115919d143215745be89a3081122ae8cb86f69117452c0e2871f0e36288c38e8a251116271c4d4488b87f20fd419d488388ce105a37cc7210e3e093431c4095812a07148a5871b0e3a28943908a1f0c2e0ff41fd83f5056e254432d916f0df2222c44188c1037a01c400388ab012a07148a587210e36287c38e8a2507ea0fec15b89510cb645bc30b83fd0df2222c44188c1037a01c40038a9f163a0fe453d80f11582009412c8b370462246a455cb6307f20fbc0108b37069e2bd442bc34701a11be60e2914b0e421c6c50f871d144a0fd41fd82b712a2196c8b780950c3a0ff40868109067301b483140958dee07148a5871b0e3a28943908a1f0e3e185c1fe83fb07ea025419c82b712a2196c54f8a7b001606fc460807b1116012c02686408673025437b8623038a452c38f871b14461c745128721143e1c4430d83fd07f201e40048011127a29ec52981750cb622ac4a8858706d2025c374888b10ae0c0c29380fd0e661d6a04ac1c522961c6c38e8a250e42287c30d83fd07f20fd4016908b002205d445583391116025c04a89511182196c56b8127068626a219cc71f0e36288c1fe83f9005a186c845801102ea22ac1b48587002a01e437b90410c46452c38e8a250e42287c181852700621be44a880a111820ce44d486c3024e2b6a19cc3f5038a0fe419c46f98e22196c37c86a916f220d4202872d0f92213c39386e90efe1b0c0fc508b805a0fe41fd81c50e36410448d8259000600048a5871d144a1c8450f861d0c2e0ff41fa82b7021a2544445865b22de2a7c03d80f111822b040de82d304ea062407150418e3e08ac8ca86f694b70d3c06846f78e3e1c6c5118721143e1bdc48d86271749286e0178a788def07148a586f7114a0fd41fd82b707f2098c12d89fb8042278e004800691c7070c55f46f7838a452c38d871f14461c745128721143e185c1fe83fb07f20fd44a8865b173a189431389fb1236444c131802d00aa013c445888311821bdc8b7916703791bde390871b143e222c293914b0e3a28944a8865b14b60e8417e81c50e2201e449e80fd0ea61cac42e86f68ca3417431041c58e3e1c6c5118721143e071448d8627174a1c7c3908639038b194403c81f10e361c7c511871d144a1c8450f8711038a27ec29186250df225440ff918b13511be617e865b07420a4435490ed0f410716328807903e21c6c38e8a250e42287c0e2802d00aa) (ReplayFast.packedGroup 6 0x19042d088e9111e0d9c52c8af3157e0bfc0e481c30e2a2c1c0d788c282670ff41fc861b02e2046c38e871b0e42293c38f8a4d0c220fbc03181df11d20be446181330122023c51c81c50ce6257436083bf8cbe2ea217cc1e100ca019c03c871d0e361c84527871f149a1c441fa85c5074616dc3b5872b0f6a23ac4ae8951124e0d9c17c83e7078a0efc068910513d5254638d872100ae0144506888f05f62382475c71d0e361c8452785c503c201e42db876b0e561d4c0318067005a0fec1fa83ef0116024c44781c50a4203f417a82ff133a249c172824322960aba470c7210e3614940f187530c360fe407e802d006243ec45748bf8e3a1c8430e8617117e024c034866d099922fe390871b0c3a185c1fe83fb07ea133c244806f00e6121c5238109037a4514517888f118623a405c817b155d22ce4068764914f221c0c98441208e2cd20c9cb31168a0afc5c440f78e421c7c30e861b032611b431b80f6911b0afc537488796862dec15f8b2e828329fc2218b7c81ef186c30e819308da03dc08d87210e3e1c6c1fe83fb025e28345088a03111a29645d086c3134e04fc09c8141117e229c1b488b3122e0c0409a8887021a042c03c80630e2a001c06580cd11c20f1c4c148b3832604bc30d861d08da1c6c38f8a11111a2e8436189a70e421c740c5866c911b185c0c9861b0e361874236812f0e3e2844390871d07f60fe42d0826304c2005c446866b0cda467c0c582ab110e269c26786c3154603c4562889180de26fa446c71f0e36284453f86e11501064e30e861b0032064c23988618aba1062419c629212d200e390871b05c21a4a3e0c0d901be001a393cb85172213845cf41938e421c7c31b80f70e421c7c38e871b0c36064c51d91370cd51c8e390871d0deb125433545b7874606b20c9c0f70c461c8438f871d0e361c4430d86390cd619b489b919f1472223429383030d5220cc41a872b0e5a217442785b7032628d22dbc71b0e220fe42a08a37221616dc4d784e58d8646220c9c71b0e220fe42be910b135e1b0c1b286e8825f26a42728b73088a2dda07bc5452296064c09786c101ee1bd430d861d08da1c8438d83fb07f229fc5be8b8b088628343918727122e22ac13147278e421c7c11586270c822e82391c7210e3a005c00387270cda07fc4b988028deb03dc09785810d82064c8a584950a8a1c8438e861d0c36002c37a846b17422df45c585a10882001c3918b210e4e07fc33647278c3a185c1fa8149041a029c88e911a8e4708ac2de811b0e2210143e487270efe46540fb46f5892a2df45c586f91676297c31187210e3e18dc31c843b0456095459084050f821f2439187270f061f343bf8215042610940fc81f705e20e7488f40f7825e1b0437a80f690af18dc0248638900716845d046f58042073e1fc83ef15f22cec5b4834f10ad03de8b6861d07f60ff407b810b0326186c097854507f243ec0e745a18e421c6c2d0862522191686390871b21da28320e7c001028e22ac30d861d08da1c6c453818b127a271c4438135122d062e1fd83f9225904d63138a1a81ef000409781932296151408d87210e3e1c6c30e861b07fa0fec1fc83f507de02d400f802508da443c0a2814701ee04348b69147127a19044e38887122e189c53c802f114d03de1fd83ef07ea0fe4887861b0c3a11b438d8079013a12a44538261127a271c443852703ce160436087210e3604d407b80f900620c0c50641358b7a1d4c39587f10aa104be0c9914b0b7a1514390871f0e36293437a812f1166160c09a8001028a051c430818b00f212f4053809d035e258444882fd12a21c7c38d87110c3a18441fe91450a1e23ac51885e90172182407c8b011011062e43080050e3e1c6c388861d0c2e0ff41fd83f5099e06f40bb89510b4204242498a311122062c0c888eb13de17a405c83bf0c12073c88c88028b431c6c38f8721149a1c4430e861107fa0fbc2428a490b42224418185150cea1a9441b872f101218242ef81df11d52546390871d07f2007c0128951228e19b22d0c61d07fa0fec2d048618e361c7c3908a4d0c3a0ff41fd851b0a4e21845188891097a16860678108826b452c2d0800b026a151430e8617099e231630b83fd07ea46f40a247ff8ec2214440345a18e361c7c459861d0c360ff41fd846d142204d40868891006222ac2724135a29600448d38545028904be37a871f0e36064c8a585bd0236187430b83fd025e23141d191a90d8e26d409a85a1000e29a44758b030ffe133c049808d224a018c8a24b038236187430b861107fa0fbc0168b0303b6447603984ce94d31c7c38d861d0c2e0ff41fd8a69005a2c0c2678073235e121c0378aaf1462042405c889096071c6c38f8721149a01e4049808d035a2584448876f05fa149c07e8b018e5e1d5a534c71b0e3e1c8452687110c3a186c30b861108da28442bf85230ffe133c03c8063223a143c2f48a308fff1c7c38d861b0c3a11b45088073235e2c04581844314d116861fd83f907ea0fbc887871b0e3e1ccc4758005118a1874308801f236a28c42878485097a06642d047338c3618441fe83f907de43ec00f81de8b43187430b84cf08ee1c7c38d91ad11d646e45188485149205ec2ef81a90ee6168439987fea3730fec1fc83f507de443c8dac71b0e3e1c84526803f003e011c02288911422)))) (q (q (ReplayFast.packedGroup 6 0x35408542ff8e361c8409988af0026004400a871d0e361c8417f4525819a0f8c003801107c6033438d8721000e00540098133115e1c7417fca4f0e3e293430d861707f20fd417f414182822e2a274c8c30b8a049c2db890d02c50f8e1fe8063230d0bd606683e3000e1c8438e871b07fa0fec1f7806700c6019417a82e5228a267447480b7111e023404581c50ce623045a680f5166d0f960a780d087c71c84099871f07f60fe4009800904b224f431c915685ff158c1a18a39109a26ca17ac06315910746390871b0d2503d6390871b07f60fbc05a82bd05ca2672066c71b0e4204cc457800501ea07440138025019a033c4ce8a2f0d2e0bd45768ae315ee412c2708aef04f2027c24742f58e361c8407a8133115e07440138025134d074638d871f0e42293430e83fd07f6042c0118021008601042d08641134e2bca07ac7210e3e0bfc07a80490c6e1c8438d80f500420fec1f7801f111e00b417f8049141a14941fc825b03a20b944ce80230c3a449c0c484e9114d07460f8871b0e4204cc45781e500f21c745278265053625741d082fb051e03f43d0885f0ea50626390871b0c3a449c34b40f585fe1c6c390888f026622bc30e83fb07f21bdc07a8a0d0a4a06242548261025e086c89384e883130014390871f004a18dc0d540f585fe062438d8721111e0f9438f8a4d026622bc1b4858703ca1c7452787110c2e0ff41fc83f52226188c39980b5004a03d4517851d03a2267406d88e90bd20bd41f182fb12ba451c4d986c3024e1ba4461884b03761cd40bb8a4285eb1c6c3908133115e079403c83f907de03e439783c514b5074638d8721026622bc0f2807907f20fbc17a80f90e5e0f0c52d40f58e66009405a82ff2226188c38d8721026622bc44786f703121c7c52683690b0e079403c871d149e1c4430d80dd01be23a44ce83c705ea1cbc07c80f50c0214840af81c503a244dc3ba8a390e6a1b0442586e88e5f1c6c38f8721149a0da42c381e50e3a293c38883f90eaa1d5c396872f109e1ee437483e70d860e844d9914712b91cce38d8721026622bc44782ff0dee186c30e846d000a000430883fb07f20fbc39984e90a1e449c25b821b05ca02b414d825889d30bfc38d8721111e1c7c5268133115e161c0f280790e3a293c3888a2f0f1e267434b80bb05ea2b0c55d80f909d213843ab8abd0e5e12dc40481c50b8218223c7c7210e360fec1f7821b0d220bb237bc00500021c8438d871f0c220ff41fd83f907de009c01481df04c223a44a88637148244a40a88a2f01722ab217fc71b0e42223c0028001026622bc0f28079124e00bc17f86f7127a1e3c396875501fa03d428e80b5145e44a4399478f85fe00bc38d871f0e4229341b4858703ca187430d87610f1e05944b084730c4608ec10789a692c3001400087210e3618441fe83ef2252009c5178a6303be02e447446f78e361c84447892705fe04cc457802f00021c7c52683690b0e079403c801f0046008403086f701fa1d543968761134e059237bc71b0e421c7c30e861b0c22148428e81c5145e143c25b863908d5062638d8721111e0f940028001026622bc0c486f70a42147429281c5145e283489489a9124e00bc532802112c126a600087210e360014894861d0c361844024873308da037c25b86930a1906261f2871b0e4204cc45782f505fe0bec4ce892712ba086c0c48a65004625864d38aca8def1c6c390888f07ca0014000871f149a04cc45783690b0e01e438e8a4f0c36185c4e38031141a06240568adb0d8228e42058562831300b41fc83fb0e361c84017892712c209640f88031141a444c311871f149a0da42c3871d149e1c440c4914713661b0c37b833292c31c8438d861107fa0fbc012821b1556077c4ce80b711d1062638e871b0e42293c30b83fd07f20fd41d1839d072e230c4d989eb0376451c0c48025043623a455580b713390f9638d871f0e42293409988af06d2161c03c871d149e0fe41fa811b12c20f941d1839d0742230c4d9895d035e04fc88d809b038a223c29089c7005a00c40178a0d124e444c8a3919d005222aa4b0c11b0e361c7c3908a4d026622bc1b4858700f21c74527871107fa258430185c50b7a17044618a39038a06bc09f80a7013a26cc4ae888f0d860bec4d4914511d226fc3748623138e00c40178a0d2226249a4e3c1e502ce03f43b088510ea926fe0f2884f10aa1cb439887550f6e1d9407c83e70392058a4d4c61b004e007c0129137095226a24b0c71b0e4204cc4578961004e00944d388ea935f28e409f89b29353187430d83fb07f20984239893c934f1c8438d861b0c220fe41f7857706ae29040a980d092c31c6c390861107de0ff40ef88e9026622bc4b08a4102a223aa4b0c6110c361c6c3908133115e0fbc1fe81df11d215dc4a8c7210e3618741fe83fb085e008c2168a2f0216283444780310172298a475c11b0e361c7c3908a4d026622bc1b4858703ca01e438e8a4f15f2058c36086c30ebe28e44d9872b027e1dac2db88c28e671c6c390861d07f60ff4085888f0c36184428e85250a4228bc50681c50a1e12dc23647158e3a1c6c3908a4f0e3e293436086c3147204e44d942f985822ce2099c3fb07f20fd41f7910f001201e4390871b0e3a293c38f8a4d0c360ff41fc8171023604cc0038045008e1ccc01f801f124e) (q (ReplayFast.packedGroup 6 0x19b2079c2fb00e605dc0d080cd0e421c6c38e8a4f0c220ff41fd83f507de0e2c24982ff01e606640ef80e101ba13fc13c8007002e002c15b864f01ed03ce06687210e36186c1fe83f902e22a1c07988ae85ff1c8438d861b07fa0fe41fa811b02e222bc093833d136503ce38d871f0e4229341b485870e3a293c1d185c503c60334388861d07fa0fec0d4876b0e561d7c40281670c1200b4079911485f71c6c390861b07fa0fe406282fb115e05c438a8b0c85f7025438d872107de18441fe81db029a23a2147c7210e360064007840d0822283451c82ff07c904ce1fa83fb055a1c8438e81c50ce623048b740c5822a025638e871b0e42293c1d185c50e2204cc395885d018a03345448af50e361c8406683f507f6025415b895d051a2b8204ac7210e361c7452783a302661cac42e85c50e220254062c64f0df5025606281330e561fc438e871b0e42293c2e280cd0e3e293430e861b0c2e0ff41fc809509ae10042058a390d8216042a9811b025205c44574095812a03140e2800d019a2a2406687210e3618741fe83fb07ea01f4040888f12ba042402182b3035b01b400340c5812a0034099872b10ba1c7438d8721149e0e8c2e280cd0e3e2934388861d0c2e28340628a390d821bf4327841909ae07142018b7c82f3193c30e861707f60fd40388073056603d626988c10389031638d8721018a046c0bc80f51366049c8b588ae82f31c8438d871f149a16843208af281eb031408d8095001a07c4099872b0f421c6c39081ff048609544ae80f50c36185c2b1841702f206aa07ac71d0e361c8452783a3019a18741fe83fb0212223c03d82fb151e0a3c542826501e905e638e8721019a187430b806f0cda134a062c095001a07c4099872b0f561dac38e871b0e42293c1d185c503c6033438f8a4d0c3a0ff41fd83f507de16dc0d4817704ce26cc0d6888f0212007c1df824304aa06ac03680c5071205e447443bf8e421c7c02e85a10c8204e456a433380de001a0d6c7210e3603bc03d81ad12b9099e3618365066506b600681ff0ad6018204ac1330e561dac38e871b0e42293c2e281e3019a1c7c526861d07fa0fec086888f077e28e427286c3136606b42db807b12ba07fc04a8a0d127a04e41f24095819a1c6c390861d07f60ff4086888f0e3a293c2e281e302661cac3b584e50e3e293436189b3035a16dc03e8095077e28e430d8267220d06b6390871b077e28e430e83fb07fa0334086888f0fd61dac38e8a4f0b8a186c30b83f9023606b40ba8563115e100420581c500fa148427484aa89cb1c8438d81330e560efc51c861d07f60ff4066810d111e21743b5871d149e0e8c2e287110c360fe437e864f09ca046c0ba88af024e26cc0d6826708ea102c0e2807d09d3230453081ff005e249a0d6c71b0e420ff41fc861b023605d44578127136618741fd80cd021a223c506893d035a07fc03d895c89cb1c6c390861d07f60ff4066810d111e1c7452785c503c6185c2db807d012a135c2058a0d0aba0f9638d87210c3a0fec1fe80cd021a223c30d83f902ea299401888ae877f1c6c390861d07f60ff4066810d111e21743f8876b0e3a293c1d185c503c61c7c52687110c2e1b042c086fd0c9e0bfc2db855300fa100426b809485ff1c8438d861b07fa0fe408d812905fd06b638d87210c3a0fec1fe80cd021a223c38e8a4f074617140f1861b07f206b4530811b00620bfe0ba88ae84cf1c6c390861d07f60ff4066810d111e099c20581c500fa2aa2133c71b0e4218741fd83fd019a043444781330e56217438e8a4f0b8a1c7c52687110c2e18e4544807b00fa257404a81ff09ae26cc32784e482671c7438d8721149e0e8c0f180cd0e3e293430e861b0c2e0ff41fd875f026626cc13388af0b0e0da40b28163005a046c094810d1472223c0178031124e283417f81f103fe257403d856305f6100420581c50a421e8a17fc3f907ea0d0a133c61b07fa0fe40b8871515f104ce38e871b0e42293c38f8a4d0d862be2066c71d0e361c84527871f149a01e409988af03ca161c1b4826713660f9427482ff019a0efa1f2c71b0e4214944748133115e0fe41f7814f06a603421dfc0070e3a1c6c3908a4f0e3e293413389b30d86023c048895d0ce60efc0e2417982f227aa1d0cadd15b5099e390871f04ce18e438d87210a4a23a409988af0e3e17a452642f58ec620e43c8429183ca462a133c71b0e420fe4885895d05ea0fd419d82430e4a07c41e3852511d204cc457871d149e0a441d08a390b7a23ac13383e487431c7438d8721149e25741d0811b05fe033409988af03ca01e409f80071186262404685c5035a102c447876b141a0bec42f88e08bd30fe41f7835301a2053c57c8af30dc22bea1e3c3f907ea0cf2133c71d0e361c8452783a105fe149447482f5019a1c7c5268133115e0da40f280790e220fd41f78219133a0f1c17883e70f6a1cac3d0828f04ca099c4f583c5a2b20e22148c71d0e361c84527895d07420bfc29288e905ea033438f8a4d026622bc1b481e500f21c4430e861b08ea28340978435078a08644ce83c705e20f9c3da872b0f420a4446081c5117e001a1e2c71d0e361c8452783a10a4a23a417a80cd0e3e293409988af06d2161c0f2871101a208a40a783c50bd2223c17d803107ce05943db88510ec117a630e83fd07f6) (ReplayFast.packedGroup 6 0x934495836704750226028876b08ce00b438a871d0e361c7c52883fd0c3a0fec026810900aa014c49588b506ce1bf4044808b14a6258a045c71b0e3a289404a872104fe19743398ba916f2468c3d08ad681131c6c38e86fd144a1c7c528858700f2186c30b85630236001c044808b118e258c2e1839f0521180e016871d0e361c7c528809507fa187430d861707f6181430185270a3e224c512810900aa014c04f809d00f224ac45a8963118e0d9c1cf829102521eb23b5c61d0c360144235800f0ed51ed656a8343065e26da3d5c0950e3a1c6c18083031256015444947a38e3a1c6c30e86110cea13b428a8a328f431c7438d861b0c2e10042a687aa8ee3187430883fb07de1e8a396c71d0e361c7c528861b0c2e0fe41fa83430ac607864db86c51479014638e871b07fa18441f781df11da014445a84a90e5a2bca028c71d0e3618441f783fd03be23b40f080951426148c01687150e421c7c388861b07f205c4005876b0c82093412a805111260c0c003877101f61d64406883b0f22193c8d0479195621c5438e871b000e22944b18ac1051a0a1c542806715691dc638e871b0c3a18441fd83ef017202dc51989a10a1e01d4172476b8e3a1c6c30883ef07fa077c47687150c3a2afc5c28af303862c1c00380730ee11c5638e871b0e3e294404a871107fa187430d861107de1c5450985230c4a16143c8802303be23b43b58abf170a2bcc39688b5007e0114449892b060602e41b38a330a2a19d435388371072214c3d086e68e5b1c7438d861b0c221cb23d6c11b0f57158c51e47a38a2a0bb439a47a18ada1caa3c8c0950e3a1c6c38f8a510e2a284c31283fd0c3a186c1fd83f90216224c0b988b5006212a453c477585da26823b8cb910a1e138c519476b8e2a12a239ac71d0e3628cc04a89a10d021dc238ac7210e3a1c6c30e86110ed6224c38a84d90856143c39a8775224d1cd638a87350cea10ac04a871b0e3a1dac44985270606079c38f8a510e220ff430d861107de00b4024804703be24ac45a88ed0c4e0d9c2c386a7106e20e43b1872d02c91dd615c876b0e421c7c30e861b07f60fe41f7847308da18e410d825905ca1dd43c887a1219229b40788a8e8f4329d40788a9a8f230004002829b096e02b23bacabb21922aca3b8c71d0e3628cc39089a10d2e02ec56147158e3a1c6c51987710e2a1dac449872107fa186c30883f907de05cc0ef88b511da02e45318ac3005e1a5c3c7892a8ee31c5404a851b0e361c743b588930606079c38f8a510e220ff430883ef005a01240ef892b11da189c05c86a701f61db641d880d0eb11dae1fe861d07f6422238ac71d0e36025430d861107f60fbc33a868113420bb450c821f005222d438a89da8e6b1874308842b0a291cce390871f07fa18741fd810b0086010432047318606149c07c472f83be072c476472d82a21cae2bb8a448e2b15dc13346fd811a001a37dc06513c51bde4498135826a24aa300c15f15e517a638e871b07fa187430d83fb08ea424c5098893025e009c08545dd8e3a1c6c1f1806500c623b44718b068b8b129c26b8a248b7b01ec4b1456b86ce0da449580571169154e8ac81ba8a4b099c4ed45218016001a274c7210e3e1874308850f085618da272c0b911d912ae04a871d0e36187430d83fb07f2098c239892b082320cc5094403850e2c6a1f2c0650d450f1e00c800681e71c8438e80f303890efe04a871d0e36196c03d88c685ff003c22a841684cf1c7438d8b1d04ce2912147c80d0ee1099e0a98afa838f2a7458381a315a9062e27f849282972c3c5aa838116e103d6390871d038a19cc460871b07f60fd454f82b301ea21b4040887681eb01f403f88b6819b2cd45d1834916c102565da83f5019a185c1fe871b0e42025446181bf0e3a293c38f8a4d0d821b0c4d740c580d641da04ac0cd0e3a1c6c3908a4f0e3e293430e83fd07f60fe41fa83ef01ea0434887888f115e02540e2807d14c200bc4938aa30d8626cc06280f38ce6230454f40c587f60fd40ff914b056d025638d871f0e4229341fd83ef07ea0fe407a910f115e0da42c3861d07fa0334086888f01e61c7452783a30b8a025436086c3147226cc062913b141a24f40188a6104ce01ec08d81c712b9025630e80cd01e6185c267828f09a6193c38d871f0e4229341fd83ef07ea0fe404a80f5221e22bc1b4858707fa043444781a10e3a293c3888a7f22fe2a8c0af8031005e188c03d8adb141a249c4ae913b0316052a07ac71b0e4200b41df8a3901ea22bc38e8a4f0b8a0e8c062871f149a161c1b48267024e26cc08d83c684cf078c17f40f5818a03cc38e871b0e42293c1d185c503c6033438f8a4d0e22187430d861707fa0fec1fc83f502e21c5409c811b136606a43b687710e5a1cc43d6886304ce1bf40f8864f056e03d21dfc0f30e361c8430b861107fa0fbc1df817703b623a40bd85b1148d0efe38d871f0e4229342c0871d149e1b0407983a30b8a078c06687110c3a186c30b83fd07f20efc4578171023606a43b687710e5a1cc43f988630aa61bf420084cf038a129c55143bf8b02078c1b4812905ff059c48681a885f702e456040f38e421c6c17d80f30b5e291a079c71b0e42186c30883fd07de03cc2ee85df0bb628bc4748a4103be13fc2bb40f38b3e0bec03981a1033a167c07940f7855a))) (q (ReplayFast.packedGroup 6 0x2944509862500a2005c38a80070bba2bca028c1f1009e1c5438e871b0e3e294404a83fd0c3a0fec02888930216042400680b314261894350808f0dfa105a059c71d0e361c7c528809508aa117402a808f1256189c5d04051809e1c7438d871f14a202541fe861b0c2e0fd402880b3037e231c07e845508ba158c0478a3d17422b6c551812d0c4e01ec4db892b03fe258a07ec71d0e360fd430b83fd00a2003405981bf118e00b404a852701de013c20e87150e3e29443888a1300b618942c28255038e112c3ee8007101a05e441d91a0816700b404a85270606079c027841d0e3a1c6c38f8a5100f203f43ad87570f7e20e440787df0ec602cc50986250b0a112a059c02d009e1c7438d871f14a2025438883fd0c36185c30883ef08aa11742b18a3d0b020e840478ac517422df4313854b1256182402b88b506d21cbc0b2408f8e3a1c6c38f8a510c36185c2b18a3d07f20fd40594051809e1c7438d871f14a2186c30b83f907ea023c03c80130142284c0288adb0522114c2b18a3d01671b1419e89b680a31c7438d80790142284c1fe83f90c3605d445a80ef009e1c5438f8a51012a185c02888c7025228f42b18453016604d2050c71b0e3a0ff41fc861b02ea22d438f8a51012a00c40d38a7f0f422992047c71b0e3a0ff41fc861b02ea22d40f880950c2e0fd40df80a1118e04a40938a3d136e158c047807b00fa258c51281ff081624ac8cb8410811f100438e871b0e3e294404a83f907de29840d3802f142624ac2058a8b01e5013e38d871d0c3a0fec1fe804f0216224c390871f07c612ac0a0808f0c6d05061f183fb07de1c6c38e861d07fa013c08588930c22145439a82eb1466050438a8721000e09cc03881dd0cda23b405c8790811f1c8438d871d0c3a0fec1fe804f0216224c1f184ab0e3e154c31c8623011e0254293830314a21c4430d861107ea19d40c490490d4e0864156883713b6258c41c835f0266214c89b8a3d0b02410437345538e361c7430e83fb07fa013c085889309561c8438f83f9089b096431c43e382821c6c38e861d07f60ff4027810b11261c54390861b0c220fbc1f184730e4a1dc40c482e50d22469428743e3811e1c6c38e861d07f60ff4027810b11261c7c5288095142618942548abf14f203c454e439f8e421c7c30d82fb88da284c31b812e82831c6c38e861d07f60ff4027810b1126050400c8017115612aa0a0c08f0e361c7430e83fb07fa013c08588930c36185c1fc83f502ea06fc45a88c70282006c04480a1950e29940788aaa811f013c38a871d0e360ff430883ef011e23b40ee83e322b21a8c050408f8e2a023c00891630e3a1c6c30e83fb07fa013c08588930e4218442878a3301722af455d84e10d222b0a047c71d0e36023c46380790c3a0fec1fe804f0216224c38f8a51012a186c30883f902ea22d405081410802069c509847305f600bc49580b315562b4c05b80b90f4628cc8648ad90a1e2b3c824872521650bee027871b0e3a18741fd83fd0216224c04788c70282186c04a871f14a201e41fc8175116a10040d38a1308e602843908a65016618e20d3c5870a4e0c0c0f38625006203f4226875b0f7e1f7a0a0c71b0e3a0ff41fc861b02ea22d430e861708da158c5098a3d006204a453240a18e3a1c6c30e861b002a004c236872d0282284a047c7150e3a1c6c30d8617034e23b40478007002a004405041a78e2a1c7438d83fd0c36185c30883ef03ba0f8c8ac86a3002a028605180a10ac6022c4b1408f8e361c7430e83fb07fa013c0858893012a1c843088069011e024428789630ce62894519865d05f501461fe861707ea046c2a9404f8e2a1c7438d871f14a202541fe861d0c36185c1fa802d00a2188c3128627142624ac3d5846b00ae015402788b5112607941b485870a4e0e7c07e89c70eb21d6c3ab811b101a1efc41c87bb101e1d8c0b281a70aa602ce08d871d0e360fe41fa88c70252049c51e89b708160d0c0ff80b2834f1c7438d861107de0ff40ef88ed02361c4430b83f5150a06fc0e481cb118e0f9c0d38608873f1c6c38e80950e3e294402886251426189c49580551126015c45a804f0c3a186c311846b0f5600b438a83fd0c2e0fd403c839f04861dc433a83bf023606fc463807b024e258c0ff89b6877f01e404a85270e3a1c6c38f8a51116a161c1b481e50e22059c3b2880d10761a9427288c7077e01f44b18a2503fe102c4db8147147a1b1456d44e587fa185c1fa81bd02f2001a1cfc079012a1c6c38e871f14a201443128a130c4e24ac02a88930a4e015c45a858706d20794027861d0c36188c23587ab005a1c541fe86170c220fd404481670ec221443aa80fb05220e7c0038145118a06f4287818709ca28ca1cfc0790e3a1c6c1fe861707f60fd42058a2500fa01fc4638963037a459c15642918e3a1c6c38f83a114a1022638e871b07fa185c1fc83f5023606fc1a188c7024e26da028c71d0e361c7c52880510ad601443d5876b08ce180c38d871d0112224c0f3802d052220343ac80fb01fa170c41b883910a61d9438f8a510e220e7c495805704aa22d42c381670dd2046c39645c380f2025438e871b0e22187430b86a70d521e8c32785c516e50e7e115919685231c6c38e8089112601443b584670c061eac016871f14a20254388879310761a9c33a8771041e) (q (ReplayFast.packedGroup 6 0x26dc20581ff01e90146200804f0e3a1c6c38f8a51012a0ff430b83f5083a009c0bd8a130a4618942c284490fb620e43fa8051217a001c54e806b160e06f446381c7034a068c2ae854f14790146007801b00a1061e169827c82f7013c013871d0e360fd41f7845500a2006c003806b00da0e240a589f0826f28f409488c6811f2d84027871d0e360fd41f7806b00da023a059c6011169023e1c48b0716960e044f84051809e1c7438d871f14a202541fd83f907ea098c4958627163604b400c8007217a01b454e82ad16960a144b1404f8e3a1c6c38f8a51012a0fec1fc804f00a202cc04780fd157e18943138a131256115413140fd8e421c7c854408f8166013c38e871b0e3e29441fe861d07f6023c07e88930216117425440fd8166014452a80950e22188c0bd813701fa1e4403c864f0e621db48d041378a8a01440598ab115722b14396871d0e36002c0088137027a298c54288b5118e00c4017807b1346101a0bdc0b3158a014438e871b0e3e29441fc83f5147a1b1419d89b681fb1c7438d80b301fa23b438a8a8502822b0400380b3150a014438e871b07fa187430b83f5030e06f455788c702f601f45258a250912133a0c3c7210e3a187430b83fb07ea01c40398135855a133c33940fd8166014438a871d0e360ff430883fb07ea0fbc0ee9159000e2a140c38071118e0ab42de40b3809e0ff430d83f901fa02cc22e81730269069e008817980ce001a09ac71d0e3622d438d871d0c3a0fec1fe804f01fa02cc22e810b112618441fc83ef03be23b405b80b9134228cc2148a4502a2099c53389db005e0d5c10c892a82631c7438d83fd0c36185c1fc83f5068605d43968563136e22d40988ada816703f4028804f0e3a1c6c38f8a51012a186c30b83fb07f20fd40598343025a26dc313892b04c6115402b82910ac622d4098c12b147902ce07e8051009e1c7438d871f14a202541fe861107f60fe41f780b30c4e24ac131805500ae224c45a81df11da02dc05c89a11466410c21485248167046c07e871d0e360ff430d83f9016622d4098817281671c7438d871f14a2161c059413181fa0144027871d0e361c841fe861d0c2e18441fd83f507de115400580531126077c57988ed038602e45838a3322521774038807302f20ab42678673173902ce0278131005a115430180b28263014438e871b0e3e294404a83fd0c3a0fec1fc810b04c61bda059c71d0e361c7c528836900a22c6c52c843b009e02543888a7902ce1eac22a876516ee20343c9883b0d521a9c33a80b32176083c40c88110476200442c87c90eee101432e81f681fb0144027841d0e3a1c6c38f8a51012a284c29186250b0a03f422587db10721d8c2548a59025a046c09888b506d2059a098c71b0e3a04d44db8051012a1c7c5288a130c4a03f4254812d14b2148c2c2804f083a112c3ec8851100e1c441fe861107de04e409881df15e628f446388ed039616fc304413581fa025438e871b0e3e29445098625095229e4028812d001629645d08b1b0a461614027841d08961f7440687bb0e2a1c441fe861d0c220fec1f78365065a001c0ef8af30bba23b40e4810907ce0c0c449412d97422c6c38e871b07f20fd43da40fd8e3a1c6c50983fd0c3a186c1fd83f9005a042c449803102e622d2047cac5157e1b84563405181fa1c6c38e861d07f60ff4047810b1126079c028811b009e107430d861107f20fbc0b981df116a23b4018802f142624ac096842914661cd405c8aad029e44844ed412d8e3a1c6c38f8a510b0e0da41fc83ef148a05442f28af902c61d7443387f90ae21b8458e8af313b61c941ab40fd811e1c7438d871f14a20ff430d83f902e622d42c38369012a1c6c38e861d07f60ff4047810b1126149c18181e700a2005c08d87150e3e29441f7815d02ce271c3b2880d107603f431186250c4e424c509892b077e19d434e8a7b025a42ac175412d8cea1c6c38e861d07f60ff408588930c221cd485b851281fb025438d871d0c3a0fec1fe808f0216224c293830300a2005c02787150e2229e435484a908a60502047c051023607c438e871b0e3e294404a802d011e1eac07e805500a624ac45a862706ce04d40f2858705ea059a07ec08f009e115430187ab005a014400b811b0e2a1c7438d871f14a2025438883fb07de224c0f3812d0c4e24ac02b8243116a069c59d83690b0e059c4e38ac50eca0504406883b01fa1a920d3c71b0e3a023c38f8a51012a04b4313892b00ae22d4121889303ce013c22a86030f5600b4028801702361c5438883fb07de1b943718167138e1d943b0880d10a220ec3aa80fb02821a9433a82ed13420b0c1608b3721562caa0a0c0790e3a1c6c30e86170c9e139426b88c700fa2892096c71b0e3a224c0f3808f009e115430187ab005a014408d81f10e3e294404a8711025a19d43538837107a20e43df87630f2a04d44958057116a0da48c2413586ce08f2096c04f011e117455f80510e2a1c7438d83fd0c220fec1f780b30486089417581df15e623b40e19169160d02ce5cf8abf0e3a1c6c1fd83ef01662cd2047c02d00a2005c027841d0e2a1c7438d871f14a2025438883fb07de284c29186250b0a112c3ee880d107612a455f808f1126016c18182430d4e2cd407ec67501670b0c3ba408f87fa18741fd81090952025438e871b0e3e) (ReplayFast.packedGroup 6 0x45c5ac444b923e2484312891088931c7c38d85a11251104657b811716c905ce38f871b02e5103e390871f131a262c312897c82e705cc20786d10d9e25b2207c71b0e3e05cc06886d3132d0f8e13f866c877f216c41640cd87f20fbc1a880cd01a10e868668216873f18944924389a14e085a1b3c81b0c410d96409862086872e9c2708b86865b19f443d80b911a90bee498867d125d0bd65478289166d0a4638d89570c3a11dc30b84d30e42251c4a9892f0cfe07820e7c3f507de0e3c0e581ce84cf1104202423d95420a245d341e1954212845d341cf88ee185c30885b10c3a134c5548b0f175a2524144893f0306233a0e5caa909422eb20e4c6870d0202520e3cb39048629f20e1c7210e36239c472867f11a506fe310905d084506960e287210e3a285433e89470cb6285a0d1c4c90cd501864be8a010cfe27f202fc0610002017a0bdc30f021105ce4b79081132905060b48146808b01140b941378a760c5c085413388de186423841318a5244d2096c5310b92187a094c7190d4d049e29c810881eb0bdc35240f38ba21c02059c1eb037d0286138913c81170c3c1594081801e220a03fc60b0c1e134a028c58d0bea14ac30f404f802e082a024c329065e373a01ac3690b0e18243ff816280631c6c38e8035116a45ac0278031003e01240368520806b013c018801f009201b40288521009e00c400f804900da00d456d8007001a1cb2028c0350e3a1c6c1fe861b0c2e0fd408d8563010206fc09b40318e361c7430e83fb07fa01fc086889303ce00d438f8a510e22186c1fc8173116a0da42c390930c460144428884f0ec21ba40458a13006229cc0b3811b0f41022e38d871d07fa0fe430d8173116a18741fd807f021a224c01a90930e3e1c8431c871b0e3a18741fd83fd00fe0434449803507f2186c0b988b5212611b402780270e3e2944388858706d2188c0288851109e1ba4024806d0142022c00340a1804e0fec1fc83ef04b20b4c1a9822881171c7438d871f14a2080c84a81e080a31c6c38e861d07f60ff403f810d112600d48498623012a149c18181e7009e02d4388861b0c2e1d5441a80fb0e624684018802f0c9e284c49584d708da28940288027143e08040a0407f809e0124036807f000e00d48454049806a013c390871f0e3a1c6c30e861b0092007c01382fa8093012403f9061009d020603f804f00c6418c38e871b0c3600d430b8563147a01fc027806307fa18741fc8175116a02044638129000e2b44532802708da2b4c2218a1281030fe438d871d0c3600d430b8563147a1c7c52880810d8a26dc1fe8175116a04c403f804f00c601e430e8007004e17a42368a1312e602844b18893013a022a040c71b0e3a0ff41fc861b02ea22d453f8adb02be2be203fc0350012004c0088130809300d438e871b07f60fd4024807f001a002c156872d12c62c84551828516a101fe30b861d006a01fc267804f00de418c024407f809e012400f871d0e360ff430b83fb07ea28948a582b312c603cc0998081001a231c8a781bc80f72e7c15f8b3480931c7438d872107fa18741fd83f5021a224c02480510cd60aca028c71b0e3a28944b1807f01e5012630e83fb07fa043401a804f0e3a1c8430d861707ea0fbc26784d700de012401384ff01ce456c173843508ea1c9407b40498e361c7430e839f006b013c05a871d0e360254390871f0e220ff430e861b0c2e0fec1fc83f5006a188c07e80510092018c035806d00de06f446381e3024e043444983030a4e03d432791a1107620343ac80fb0e6201f4512807b016605d445a80310252284c89b8a3c80f71c6c38e8617009e0144024806b07ea0ff403181bd118e18741fd871f0e4200d4036806f024e0434449809503c602d4388862301ea193c8d0883b101a1d64398807b12c601f451280fd0c3604b431c91372222052207ac61d0c2e0fec1fa82b309a603d2096c4a90069049e23386368167013c028804900c62a1c56d871d0e36185c03583f507fa06f4463806d006a03f438f8a510c3a186c1fd83f9021a05d45328893116a00bc018807d00f624ac5098a2512c644dc88881e080a31c7438d871f14a20ff430e861b0c2e0fec1fc83f5001e005400d8019037e04341a18175118e224c4db88b5024e2b6c53286c5006228f42078a128093013c38e871b07fa186c1fc83f5000e007c0128173116a014419e81cf009226dc1958aeb02be29c2044c78d0429014608d80498e361c741fe83f9009e186c00f8173116a009401a80fd0c461c7c528861107de0d3c4ed804902a61caa024c58706d20794388816315d62b8c3b28349101a215437340358e3a1c6c38f8a51012a187430d8051011200d43128627142624ac8be8472806b0224028804915aa0064003804f0e3a1c6c1fe861d0c360fec1fc801f004a29e4239826102e6284c495803511690126024808900a2013c30e861b023604b400d8419011f001c00f847280930224027871d0e3601242ae812d15aa006c003801f22d602cc53c40498112014438e871b0e3e294404a861d0c3618943138a13125611cc2078049000d0226028804f016a1c7438d871f14a202541fe861d0c36185c1fa806300d601b40de88c703c6023c3128627142624ac2398055005a1eac02b8893116a149c1b4858701f61d5c41c876302ce04a40938089147a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9638c86a48ee71efc3b947a98f661ea23a2c7b30e891cf63d9873c8e8720043a1473b90021cea3f7c8390fdd1fee42887fa903b20c44204819908e209a3a0c8470e81162642d8588901f216c40f473990b61ce2404c859107d201e42c881c8c4320643104609901e18223fec8090c111eee40386088b131ff42c443e78f760f9a07dc1e701f504c62f7813081e71c74079417b83de05ea093c1ef024d21de00d841881430e9c050473183ce1cc2436c7192341219e2c9913683d707ac8a448638a6244ea42fc3732215217600b9100821b07bc086410783de041a085c1ef021506ee0f581ba821307bc08441b983d606e20dec1eb0379077e0f481de83b707a40ed46bd8e421af235dc7210d751ae639086b88d6f1c8435b48558c9a1202429c719208905d60f6817482df07b40b7417183da05c2376c71f0dd91bae38f86ea83bb07a40ee470f8e361c3a386c71b0e191c2e38d870a8e031c7438046ff8e3a1bfa3ffc0670ffd04de0f78136909f0ecc88d484980ea124a417c41116891ef61f3860922461ef240bc50b004e10e23f8c06301fe02b23eac2330429145e32586431f5114463109051105d0bbe28b860f0a210ba617483ed05dd18fe24d84048c0719243218b9288232e3c1fc83ef06a6180c208884900ea184430e87d50fe2145424783fb0e4a205c1fa83ef0f420e3413d82b7096e029413e863f0f1e001a31fc6030e421c7c30e861b0c7e089c010846c909b1be4455484987f20fbc1a988489097192423f48498c2218743ea87f10a2a186c2bb88370ff217a45db48378c22187428a8bb11586170c2f447f18fe210465c787d50c3a18441fd83f507de104403a88370a2a0bb43d0888a906f104441b85af09c920de30d86110aee104403a84910c061c8438f861b0a8618dc31c9137003e45ea41ac601011120ce2f481c902e5104630e87d50c22143430d84110aee0fbc1fc83510c0a17a42708b9a905b108c82d8778902f1c8438f861d0c3612d431b86f908d9180e3018b8e90231cd40fb47f590221882341c6830cf202520c3c06d030d1dae249819501d9180e40b876b167e2dc43fa860290370fe41f78352902f1dac3ea861d0c22143459f84110fe21fe45db8ba51736192483d847f092a1c8438f914b176a2eb4370869d1455204e324906a901b11ac00784728f73167c83545e98f721c7c38d85e8900b1c7c38d80951462189450047ff854209ea3fcc5c309c22af23fac0750faa187430887a10fe214523f9c04b01c51fc61fc83ef06a61fae169802504511e7e8d984228f0b46c4202476b8f0a01c410787d50c3a18443cf87a10b5e145424881ab0ed61602208c7d508211e168b2820f0faa0fbc1fc83510e421c7c3cf807504fa0ae44eb8b0b0f0a2dc45db8bb506921b84068867713a91e1610786211026216c3c28523042d1e7e10787d5171e0fbc1fc83510c3a18442868b9b16e22edc5d28bb522be0d2437087b90f3d1f7e03680ec8ed7187430d84730ed6418a3eec06d04f51f568248b3f0e361c843488693057213643ea846fa19211ba3eacb8f0e361c84348869320920fbc1fc8351057213645b88bb7174a0d2437b90bf0fa91d3e3d9874e8e9b20043a647d584261e2c40087d515fe2e3c3edc56d084d1dde3bb84488fb3235c05c887e8f932d145a5844116851ee638f871b0f7241fc06847b98d9e1b544e247b797121a745c347b591b602e444047ad8dc21b6a3d5c8df01722212225c72108961eac315862713f91eae390871f145618a44ff47778eee0e7a3d1c23704291e862d784928f3f109c3cac6db0fa61e4e41888488eef1b5425547758e3e1c6c59a8b3d0f221ddc3ba47918e421c7c47c898d0c4e262a3bbc7210e3e1b3c33e89988eeb02544cf86271201153e0a5854e8ee3008400345e98bd228a23b5c61d0c36103423545858e3e1612225c7210e3e112a238c7210e3e11c23aec22b21491d6e1fa83ef071d170e3ae875b171116162c285c311fe189447a47578e421c744c5865b131d0be617c82bd05862d3a17cc2f916550e7e38f839f0ead1d9682d87988ec30a1c136475d89ce13b45c145258a4a2cc22d0c87f016e235a1cfc71f0b421e7c1cf475b89c62e523acc6110c3615dc38f8b89173e2dec22086010eaf1684503862712251d560fd87358c4245c43bb458187de0fe41a885808e5f0fbc1fc83510a460342396c00b0ac51cae24d8b768e2b1ba43e846fd8e421c6c03046f7a18e085a374c847105d1b9e42c877703ed1aa682687c28d4f45cc20445858e421c7c2c241fd846607f2350cb3916ca0d1c57b4581967e2e94255858116e118165b5811715f5180e08c8b0e8c032ec42b68af68bd327043688a268bcb1c8438f8a3f0da227322d0c7210b41177632590588a47148c571891b06962cb22e2d0e3084d1686491879f1409112638f871b012a16842248629142115ae390871f0ad5170e3138629130116f60878acc8b0b266447e862b12fd16061a38afe8ae3200422087c9080915ae4ca88fb0c4e264a2a9c1c90e421c6c4f2867f13cd153e390871f0e3625d44bd897912ee259c368867d1761152e40b86208a4b0d3457644ab8e421c7c25590bf1372189c4dd452392360d241a68aea89cb2c3c08c8b7089571c8438f8909121618944814489a14e0852238c9cd120e189c4e7446f95da) (ReplayFast.packedGroup 6 0x8411244ef8b0a072422541c78c3618742358b7b17122e7c5508441080a1614224844b0f8a179c1e48741010a147405d870709de1fbc434411d87ea10441fd82ad04fe186c30e846b07f208ac88882010b7a04bc130820f0d061bf45bd81c7080a1f0c3e287390e8200f4043815d023a06840a18ad88dfb1c8438d86fd039225fc33e89828d070fec1fc83f507de2a445508a970c9645d22dec02d045616f45bd8b89173e071c22084050f86416c826880f084a085431986d3176116f6121822b082216f45a58b350c9601ec39145bd848608ac2de81c90d0623d620888150c421e6c86c826b16861e8420248d1a16e1044390871f0e3a187430d83fb07ea18dc336866b0c7211b425e8255055922361428810829f42dc0a786110c3a074428a806f08221c8438e83fb07ea19b433584bd055a08040d580068b7b16f441781930c96414a2dec4110b7a1e843df84410c962cbc391c92b042516f621187cd0fae41bc86785bd080a221a2dec213080a2cba0d5c0250355053e39186110c3a074428a806f09b2104430d846b029e08942de88d1122a2d2c03d88f711ea223409749158c36187423587210b0a11243df867f122923465bd8b89173e1e162208784913b46c421145bd8822184430e81d10a2a053c8a585bd00de223625e87210e3a0fec1fa90d70cd91e163c284228eb311048ba45bd80de074420882250c3618742358a6d1572245c09783fb07f20fd41f790fb218216f44468b4b14f229a456a807b02be22722dec3fb07f20fd41f785bd15c5053e30d861d08d618440e8851509b210441fd83f907ea0fbc01280dd003e04bc3ac8917029e2ca4598864b037d053e48b861b07f243ec20883fb07ea0fbc4468b4b170a29a403d88d10dee053c44e488d8b0a08dc446491794fa2e7c11b8b388eb3186c30e846b0e421c6c47a8917122a19fc3ac4ab996222c6c58f8b13057e1612536cab914f208cc5364ab9846208e459a41b9837206f41d78146956f006c20b4aaf87660aca555c02904512a8e34e86631517206440a4a89956e2ae430f4a878dc218ba542c43b0c7529fe184810c94f71b7c36d4a7589c211fa539c3d506a529c6306847294d32bcc57883fe94cb1d143f44a618d3a18b4367868894bf182c2bb4a5b857a1d7252cc119182d295613f820d0646125432f841b0a8a1b32528c10b015923f613f88fc949f046469f4a4d83b603b2525c3ad060a0ffa524c2430411291e3708632948309ac13f906d04111d763ae8a40948b14cc89c4a4388aa0982520c209147f09fc8294a3d8942126c6714a3b86221aea51cc323041528de40a86210fca438c41c4a35845628ce36f863c94631e4c3c44a2f9a7e110c5e54a299aae110c5e74a2789c611fa512c4431825287e2968434943709141124a19888e18fa50bc01b0d7e0c541888208942714d40bd4a0780d64302502c01320c1280e14480849403095422e863a92f325e43f449ff8aca1b724f8c4e10fb52546233895093df13dc4b649eb87aa0baa4f3c219115d27961b886ec93b713dc22b84349073138c41c4359868a1b621aac35907d60d5241cc8390845275e15c8216916f126c491862109b2436445b49cf8f3a22d686c87e7080a22d423f49c7869a0d2469449c186f61bb24dfc2570dd926ee2c6857693730d343ea49b7802a105a4d9d09112c526be83784049353188427185c4934f13844e549a38a661aea4d0c52d0d7526761f683f706a526668718424932f1a7431842cd859a2656123822493271d343ce49898dda18e24c0c45f09a5223e40a888f0fe925f6014892692f31ca41354973801e115420c496d889e10d24b3c4530869258e11881f692c3194449f495d858209aa4a8c00f08312526007841a927f1384213493d89c21082498c34d042d24be1a683889257413c13548c789b2231a494c2bd042d249e2298436924b194421249238936272a490d1730c7d246e31d863706f6244e2c786ec92230ca40fd490d80160172484c1b10039240e40a82bd0f3609aa47fc231214923f6115820891f7111c60848f98dc21b2a476c4e320ea11fa475c229044a074c474c36d06a5239e26c89ca91cb12844e548e38a6a042a470c3370419236e166823f0449235e00984c7898e106a46ac4a111a703c404248cf850e230a462c52d1189231e3818698918b0c5489c48c1902a1e6c143826b05721fd484888c0918708e40fb48c1844a08ac0fb488f8f36424444748bf85c2089245bc43508761012457c229044e0ae411588ae916b10ec26c8434915f09ac85781f691570ae434d8694914f1dfc3ce888e914b126c838847e91271ca4447c1f7111709ac441c22b11030ae4112487f80ca426243dc6e110d70d9442286da90b70e9c1594859901621aa428c62d0e061a6c34848478036106a364c6e10d921964316484189b211fa41fc01b041920e623f843b092a105a418c065035e0672413c4a108fd207e009915890031c0c36b47f989c6109a3e4c1af002205223b5c6a511761ff20e7c265039d0cb6039876a83cb1a1c196403583ca00d23dfc411114d1ece33a87f88f4310443e445e580e61e8207ac71901e901161bc80448283002c0a045b78bca02520c9c4110325078e0f185b68353078c0d447078e261c1a382c7130e0903e60f380f882cf07940b3416383ca058a0b2c1e502c9)) (q (ReplayFast.packedGroup 6 0x1f44bb871f0e3608044cf809503ca01f41fd83f9019a2dfc07e854f1745033638f871b0402267c04a81e500fa0fec1fc834f01fa03342a7c6270c4a24045218982869f2cbc1fc83ef06a21f3c5ab420187f20fbc1a7838f0e421c7c38e852312de25c430281730a7a46042a741e5871e1c8438e866d0cd601f40e8861d0c3618441fc83ef0402009c011802921ca077c87d83530a462b2406881e50b021cb44b48513090a10bc2a1472d81a2186c1fc802321f6009c30883ef03be00a439082c3215a19fc571842f0e5a27322c0c3ef07f20d4c29180d10e4214f42c085a1058619fc571872d9146054446c458182e62eda2a7c9c90cfe25aa243c58112e9080639690ab111e1c74390866b11ee1004336807d03a2121c100854e8b031c8438d88b912f5153e459861d0c36153c121872508e9153e1f783f906a2227c1fa83ef071617942a7448787ea0fbc39690ab0716223c38e87210cd623dc20081d10c3a186c1fc9197044a0d442c08475001a001c03984870a9d1cb638e87210cd623dc25e84010cda01f41fd83f507de0ab403a827d10362aac49a9197071a16bc2f280070b02187430d8617085211d43968542911f1c74390866b11ee12f41c7866d00fa223c4ab892b053a206c49a492b925625de40d8aaa92af01bc27f80e713b210d2447c22511ee1c74390866b097a0e3c336807d03a20fe41f7835112ae42ac291888e92af0fec1fa83ef055a01d413e838d0bca13fc56482c3167d24d655587210e3e0fec1fc825b225e117431b492b87f60fe41fa83ef21ce179c5944915840200348cb847491ef1004390871d0cda19ac30e8617014b133c05291b6917319f44bb48b3886a227e2438006911f034439082f9215a13fc56448698cee188241ac02904b11e468c781f68d430d94407863282cf18441f780e701d6047603581da80fb0744390871f00fa18dc31c843b045604745c4816709df2ce41f3c6a11069068e20885c30f21059e208872100fa1c741fd83f50e4a068c07b411d80fa1c8438f86370876047430e81d10c221434208871d07f60fd4277816707ce1c94156867305f61254434880589c22012434c82f162e0a1454d48058c921bd6869847e87cf01f4390871f0c6e13bc31c822b08760f9c5c786490e421c7421187d10fca1bd423f43e78c921c8438e81c909c220bc1f38b308f67139c2708aba8f230be486445e785820afc559416789de192438f872100fa18e431b811d0c3a0744308850d0822068c3c88255210e1ecc87385e702cd1ece03e87210e3e18dc31c81a30f2218740e88611023a143484384ef0c9210441fd83f907ea0fbc5948ab305821a0a3c8c7210e3a187430d83fb07f211b412c84c9055619ca0d1c72100fa1c740d1884c89df1c7c390807d0c7208ac31b843b0c3a0744308811d0a1a10441fd83f517062d24277916d055a1e440e482c1057e2af45999087004a421453b80ef0076108c39e87d68f230fd4208811d00fa13bc1fd916d055a09fc5a4864b17061c7c3908637087618740e886110a1a179c599884d0d3e1ecc211876504d51a7e01290bc8bcf1c7c390863907f60fe410790c904b2421c3d942fb8e421c6c17d44ef88222d24325871f0e4218e4115871d0e4a2ccc15f83e784261e1c3cd88f6878309fc135407d823a18740e886110a1a1044390871d07f60fd403e8b49172a192c1e0866d04fe0ab41f381651666103e15f905287cf2e0c5c8861d0c3629dc23984450df90f062f387210e3a068a1cbc285111d01f603e838f83a22eca137c8bb10d101f6324807d039213840b3c683105d0596121851c80fb10445aa807d057e18740e88611023a143430d840f0dfa11cc0b2851d167d059630e81d10c2204742868411057e0b04016871b07f60fd448a8ac9167e19fc843824315520ab4593828512ad01f62f3861d0c360744308811d0a1a103c37e8473001e00b432484110e421c7c38e871b0e2226444c5898f131a13bc3c8869f2226015402b8879113e079c1b4858700fa25d41cb83c107ce22cc0b2810f02cd01f65aa83f507de0dfc1c7826f031a1e7445c887f0fce2aa403e847e89df19242088804881f192408e861d03a21844286841108762e3c27084ef081e20163418b4a89df2e9430e81d10c2204742868b8f09c210ec20884ef088a201433f89158e420fec1fa8b5515060b0415f8ac9167e421c1218aa9055a2c9c14289528fdf12544e546838e421c7448a45e78c36187423581d10c22047428685e70dfa1e84325812f0e421c743f790870d06245682a88f787c609aa341c61b0c3a11ac0e88611023a14342f386fd0f42185c16086831512110455f47ef8c3a0474390871d0c2e133c33547bf971e2e042208ba48d07186c30e846b03a2184408e850d0bce2e1427786fd0f4204bc20882c10f7e2aec12190870269179e08e841103a22d3c5bd8b9517122e7c22085e7163e1a0c202864d22e51a0e390871d092a127433982ab1541179e0e88411169e04745ca864d0bce1cd4390871d07c607da09ac7210e3a187430b83fb07ea04d22f3c233047208ac59c851d14f90bee2de82fb126916f60e487210e36254c33f8956838f11044de414f80d212f4247411d91a2053c30d861d216e11ac23b81d10e421c74336866b04fe125425e811d038e1bf409787a10c9614743df88f48a3b) (q (ReplayFast.packedGroup 6 0x10ec5cd896b00fa2eb432289cb09b2456c8af4841917210ec03e8bad173619144b58b71102a1f944208bb7086215944958afe92df1a5c5d9496b973601f45d684950e0e26dc0e54969805210da4abc29b00260822225c6230dba112a49ac2f9158524ae1a5886a922b2d7c08b8aee9217125417f8706920301f41fd83f907ea0fbc5d68b25050e2d5247bd16f11ee2c4c1448a8c91ef0a1c1468a908f7f00843df48f58032105a473c2c11315234656187c114f922e65db86e117691f0600f90bc8f7f0034121805c8f43003452446dd87f60fe436e47079736126c5c046dd886a008c8bc4683804e10d2272c07d0c3a185c20c8413002a134a254c07d16c6045c57a426f91ce456a12dca8b0cc904d640487f481b307fc157407d84de2e6c45c8b5501b201f4390871d11a219b206cc25b174901f606c807d229612544738649176503de119821280fb04d421d807d22b61b7421a40d980fa0ae406c8683105d036606c84110952456c12d8135087609bc07b8727083e1384220844516f629f427284c907f6104409a843b0e421c7430d861107ea19b415682430aee0e7a07bc07d05721c8438e80f70cda19ac13f84950e9503de06c84a90822096c09a843b0e421c741fd83f50f422d2c27284c9088a29bc225824301ed12a613782018c3a184428688030a1d0366208825b026a01f415c87210e3a0fec1fa83ef05ce0b948ad914b01be19b426c80d9092a09fc3a587a10992080212dc135087612a209ac07d0e421c7c38e83fb07ea0fbc09a825b01fa18dc208866d0cd6132420682ad0e4a0b9c17287c122b50f8e19781f884b7096c5d243c1850a453209ac25b00fa0fec1f788f507c62d2c3df91510e0e13648ad843505d604d4830826f172219345bb807d05721c8438e861d0c2e2a74267849d0ce6273c1e047bf84b60f8c383826f09b2456c393470784b623d41f18b4b04de2e44326807d05721c8438e866d0f7e19aa1f1c8f500fa0ae4390871f0e3a187430d83fb07de18e431b822b07c6213423682e704aa456c8a5866d09b2125413f8707137a2c448648b168e0f21345b990c9165d0f8e8a5849511ea1c1c39287210e3e18e4115826f0e3a0f8c336827f120223dc4de864d163124065ba864d16850f8e8a584950e3e1c8431c807d11ea1c1c10c872522a21c744808b43162a0f8c45749018e3e1c8431c87070e4a08ac38e83e300fa0ae447b90db04d523de4de8b1291eb09bc390871d0c3a185c8b6866b0542133a406c61d0c3620323a5c64d0e95234613f807d057242ac8248b27167e22ce11981f70bd743741094359a19e208a12dcbb5176e22cc03e82b90e421c74370825b16aa193440a83650f36203c422826b0c6618b413f822b0ce612544e584d922b62ecc2f5867d06b1096e8558b27176e1b84311871f07f60fe41fa83ef16e20cec19488d1167e148c12d83510466242a468c71f0e4226c438d89b504de01f430e861120920b4c5d985130cfa26b245cc07d05721a0e3268682916709bc5cd489f845628e23dfc49504fe1d2e4bc847e8e0f01f4390871b07f60fbc17382e50a161a4209ac26f22ae04d22f5c3fb07de0bac1738025044d1396390871d07f60fd43398ab7082e005415643cb8832000421b426f89ca23445d290b7176a139446887bf171e227c45c84d90c361874235841100fa0ae432787210e3e1c6c5db8b5511661b8432585051412284456484230f9a1f44403874b0c66030c0608301079617ac293870704de1a923dfc4e511a242dc3df48d9973e11045c448b9a2b61044459cb550c962eca451c7210e360fec1f782e705ca1414348489fa16e1394468807d05721c8438e866b0cda125413f88f4903708ac02d46d78dc21b5a272c7210e3a19b433584bd00fa1f3c36e83fb07ea206c156807504e2221c27f848509c9223e8c9840489cb18441f781df033e1392443c4390a82212240dc07d0f9e1b741fd83ef21560bac03784ff0872150424947cf8e421c6c27e86908efb438c211472f84fe07da396c353044d1b761fd83ef004e00a417646858586084a312c023086d181601185208a9f0a840338278871f0afc10941358e421c7430e861b0c2e133c09a89150ce50d3e8b98406814b029436e432d8a8a211a0e4c67d1335033636c80a58f26152a03ec0cd00fa029407e871d0e4219ac25a832d0052089433681d10c3a18441fd83f9053a098c22a800f086a0ce428940cd871e033438e87210cd6029425a81c9092a420c1a7854f13962d7a2a7d0830392272c5a482c1157a01ac582434f8e3a1c8433580a50cda0cb403e802907ea13241fd8201855a079600d8006814b01f419680290e421c74336866b0c3a185c052807d065a00a4112822b15560d1410080cd03ca0e3c390871d0cda09fc335861d0c36185c30884bd12ae2a241608b43053a01d458a827d03ee0dfc3be8b570f4e0ca4190432d819a07941c787210e3a19b4335807d03a2187430d86170c220fd41f7834f110e2cbc15082c3099e2a2403a84ff004e09f4196838c869f1c74390866b00fa03f425a8201071e03340e484950e3e0fe41f783510e5e19fc342834f0a9e2d7c5998b910692160637089d48a9f0e3c38e87210cd61254066872f03921a144e5434f93962e62100c71d0e4219ac0f28b7d096a2e5c1c780cd0392125432489ca819b) (ReplayFast.packedGroup 6 0x1c6c1fd83f907de0b940f0856506a20e7c31c840301b20d5c22681730eee08f42158696889b01f4378439f8e421c7c1fd83f9144609621a8c1e10aca09940d583fb07de0b940a68001000a01f4390871b0c3a185c1fc820906a2008c085826106ae03f427484cd0d2e02b411e817310e10d46000820903c20fec1fc80d9073e09840d5826507f60fbc1728189047a07842b2891507f20d4442c439f87f60fe41fa83ef04aa29a45c2856d174507860f081ab029a1c8438f839f01b2113442b8402873f09941fd83ef05ca1c8438d80230e0a1134292823d0d2e10bc3f6839e8a4b1614216856a847b09942f3893483c309940d583fb07de0b940a68001000a245403e87210e3e1c6c30e861707f208240f080230216098431b80fd09d210b42668697015a243c11e82f5057e261a0f0c001041209940d583fb07de0b9448a864d00fa03640c481e104aa2afc5ce8b8500f624cc47641e1805606ae0a689150c9a000400287210e3e186c3088025004e007c06c844d041208ac0d581e10c6e10ec2bb8601124a0fe41f783570b6e01f438e8b870a4a196c4e84601967a2e342918088889b1c8438f83fb07f2113420141e187f20fbc012856506ae009c0008005122a187430882090356078442c88970a1a064c30082bf10662cf244bc1e103a121c603e8bab05122a9a42cc7210e3605cc59e8b8d2192136434b909c83c300941f7826507f6037a0a6c26507f60fbc0f08025029a037e17380df22b505360f080270e421c7c0028001029a08240d5863708760094115871b10b21a4c30e86110a1a064c17d84ee90b32454326861d0c2209ac3cc904d03a2143417d829184262ce20f0c001029a08241328005122a01f4390871b0c3a185c1fd83f9052200a48a880230216098407e84e9099a1a5c17d80ad15860be40f0892c829b0994390871f029a21641488ab1005245440118705162229ac31c82bd163608dc47748598e421c7c1fd83f9004a009c00f80d904b218e458d414d922a1934390871f0e3a0fec1fc814d004a009c00f80d904b218e453688f311e221645d0414d84ca1c8438f861d0c3618441fd83f907de0a44014915100461c1487d81df021618e45368897119221c447780b7029a2ab2148c2650c3a1844287915b0c3a184428780d90002001448a807d07f60fbc45e82eb15862e9c5cf85c30e660a444a6c4970159144628891328e0f01f43838bac92871ff450e493d904a1f8248fc2890e95243e1fd83f907ea0fbc48784a1152e126c487c07d16f2127454f48e7893626f2468c067015922f630e861107f60fbc28982eb05f51fc600487f090cb11fc3f3877e90b31b0c41ac7f5212207e23fec71f0e3a288432d894c8f8312744e547b780da09e2301c07d0c8a180c5d347539632138458b47518052089a398d0d9080d1c4603281af01611c161fd83f9004620d2201c07d08062e72378cbab050e2c8a0e4c441037d00c601887210e3a07244c746e59032198a04ac0950cb200c2371c01f229d162603985af0921159e03a827a8aa701d413e44878aa6121a272c069096e123a26fc41102960fd41f7838b00fa1c8438e89df13c2277432c8b0902322d8a24fc4d70921125e24a81a58c8a272a0b0c07d0c3a185c1fd83f50566134c148875702c22a841608a9082c3128414481a5169d0366390871b02c2036434842f389c606fa0f1c4e30de903665c781e301b225ac25486451172188c30e861109b2143c04784950de9023e03180150c3a186c047841684df0b840b241e382c212a44b588b90e421c6c8ad84d903c620bc54d84a1051225c43a541e38c8a1bd42508aa882c32ed4254896b117201f430e86170c2214340b084d303c625d42508a9a83c710441fd83f500fa0acc31187210c3a186c0f184e1034a09bc179847283c70fec1fa807d0566191438f871d0e222a840f08b4f14ba272c14481c509b6137c4a786e31299058630e86110a1a2ed406c896b0952191445c86230e421c7c38e871b0e22186c03c8015092e11cc27284170a8a125424f826f14fa29744e584db09c6137c37287b71422283c32d86f1128a029c04f88bd110a1cc43a887531602219487987fd0e0a078c0b085670b120d923dbc6e117611b96390871f0e3a1c4404a8a0b14121b8e37886e10dc62164382449f80fa1c843db915f13f9125e208807d0e420fec1f78943092e20bc3db8b890f822aec17584e711cd125e01682f311a219140df42f3893e125c322807d0e421c7c38e871107f60fd434e84e1012a28ac51686e50dc6197c36186f312a626ac40a8365055e07fc374905b123e44cc49e82f30792243c2f18a570f7925d603e87210f6e457c50a49438c8a250c5c489cb09ce1f0455d4943805a19144a189cb11a3138c46849438c8a269a137c69d09c227f206cc96b0952191445c862300fa1c8430e861b0c2e133423580d916fa126c4fa869d04de2eba06cc61d0c2e01f4266861b0c4611ac208870700fa1c8438f871d07f60fd44fa89f913ee25d43618627128603644d24977893625d6390871d13ea196c4fc497185721a4a487c07d07f60fd415c85bd055e0acc0b290870bcd036606c890e92d7104445c807d17262d24323896b09b22e6403e8b930e421c6c3488365172a203c34e862d0dc22e5a4b5c8b908222d245c1807d1726191c0df48b99082)))) (q (q (ReplayFast.packedGroup 6 0x10445a589150e42187430d861707f60fd4266846b16ee126c0e289470e9628544f982b3057219fc46c812f210e06220a6c15101be01f406c8b9d08222d2c01889150e421c7430e861707f60fd40a682af12aa254c32c89470e96134c15c85bd217a06245cf415181b22e1448a87210e361c9c271869705c22afa0a6c0df082200c403e83fb07ea0fbc00d81511492059415990bd0299054600d80d9170a10445a58031122a01f430e861b0c2e11cc20b849509a642f455f81ab09c60ae43a540df80fa03645ce8411169600c41fd83ef04fe100c1448a9d0026292406f90bd035605368ad82ea81bf187430d847300fa03645ce89150c2e13345bb812f12ed02e62088031122a01f4390871f0c3a186c1fd83f907ea0fbc31c863701722ca4068825508da037c17a90bd166201f459b841107f60fbc1728ab30312138c17c875681bf02e4598807d166e0fbc1fc83f507f61044594891501be0b94559818909c60be41cf40df8172245403e8b3701be1284547871f0e4218e41f783f907ea0fec2088b2901a2095430e86370c3611b401890bc81bf02e4598871f0e4224541f783f907ea0fec2088b290c6e193421d871b01be0ae434b8b3909c21bd206fc9150e96138406f40d180fa2cdc390871f0c6e10ec31c822b07f60fe45888259050e119c4738b2e8173456c20883f507f601f439282af0e421c7c31b843b0c7200c448a8603017203441a1814d0ea60a1c4f382fa829b03442e1807d122a0d0c390871f0c6e10ec37c87250172180c31c822b006229f458f8ac3050e07dc457877904321ce401d80ef02cd0346390871f0c6e10ec39280b9122a180c20883f507f601f4157863904561c740688ba7163e0a1c4a9895503ee196443240d1922a1c8438f863708761c9442680b90c0610441fa83fb00fa0abc018861107de05345c384230fa21e6c3f2848301a223dc43f90bd03ba2c24175818103850536392871f0e4218e41158411029a1f443bd8151162e0a1c0fb41518e421c7c31b843b084505361fa83fb00fa0abc3cd890101a316f413540b9922a180c208882f169e13840df4031922a01f4390871f07f60fe41fa83ef000a000401880b901a2104406c882f169a2ca45a580250c721c942748733156a086c15784e3031225340b040d1817200a40138ab30c3a0fec011810b0c220fbc0ef87210e3e0fe41ab8b3d01a210bc21686370dba2cd445c844b089212ac36887aa81a302e40148b3d07f20fbc1ab802715662454390871f01a218e40a6842b0bd2139c06fd15b1671034605c8029167a0fe41f78357004e2acc01189150e421c6c1fd826109d217a43c784e70d2e2ce205cc91500fa1c8438f871b0c3a185c05c86390c6e037c01380fd085610b4399878f099a1a5c0688ac717562ec488182c309ce2612068c3f907de083c1ab87210e361a5c30881df0bd205cc4198af715860d3406885a081bf1c8438f80b90c6e10ec31c822b006210444178ae916a602262b6834d011102e601880b9082203645a540b9841e245430e861b0c220fec1fc83ef0046009c87d81df0216098406f843b085610b41ab819301722ab45318ac7046e0d34465890702a2226205cc3f907de083c1ab81e108e202e411b8607150102e6466891d017221ca0f0c3f907de083c1ab861b21f601f40f0821d15ea299c57d8645046e1b4c350421d869a056c0a98a81046e22520f0c7210e3e03444e189050c4e2712068c0d10e3e139c3da86cf22b62ec20c9c3f907de083c1ab861103be1c7c1fd83f5157e29a45d185e9069a03443ec86cf0f69037e1fd83f9041e008c1308027122a0fbc1ab80df0a4612aa06fc20f00fa0fec1fc83f507de2afc5ce8a69174619141a68365209a085c10a909f0572074448b40318e421c6c1fd83f907de09940f0803122a2008c01380df047a1a5c274842f0fda09841ab814d057a2afc3bb8ac6829b2cd43bb8b3c81bf00c4011826522a207840a6827f122a1934390871b07f60fe4135879d21b2037c0c98b3504c214942c2842b0d2e1dd459c419380fa2cdc390871f0c6e03f421d863f165d037e1328915029a19341fa83fb00fa0abc000875c8063078413283fb07de00c406f81e1029a09fc390871b0d260a4448a80d9043a1c8438f861d0c2214341cf807b032618e431b822b08762cfc15f83e6873f1c8438e8351131d0a4606c89150c9a1c8438f871b09b21a5c39386390c6e08ac21d82911662064c391429189c213ba10ec07d0e421c6c5ce8b87043a136434b8342843b1c8403e8b3704ca1c6c864869322c100c60f0814d04fe24543268265000201f4390871f0c3a18441fd83ef05ca143c0c4823d04d61e643ce905b209a1f9c10e86390c6e08ac21d829100621ecc1a88423170d0d463a586591315087606c891500fa2e1455f8b9d0e4e20e4395847e83c309941fa83fb00fa0534157827f122a187430d80290042009439280d9170a11cc55f8b9d09c606ac15c874b092a126c55b8b76835703645c28915157e138c03e8b9d0c3a186c23986110a1e06245cf86fd092e2adc097414d800201f430e8611029a06ac0f0802901b2143c10e82090e4a086c55f8b9d0312170c5cf82c10ead08760f0802901b206ac0a687210e3e186c30884030c72087410d857703121874308850f089a20cc41b41e18356053413287210e3e) (q (ReplayFast.packedGroup 6 0xfec1fc83f507de188c05c80d1087620340188b25005e023c34e8bb322b61364211408f8c6223f4331402f87f60fe41fa83ef00622c94311804500f62d5403e8bad0c8e2ed41b390b9016e02e4068880d08760d94407854b103a1ca452a802f0c6208ac10482b3011e2b2413582b9058206245d9402f87f60fe41fa83ef00622c9405c80b70c46011403d8b5500fa2eb43238bb506ce42e4068880d0836151430e861b08e6152c40e802f0e421c6c34e865917661b3419186930416090c4514031817202dc311804500f62d5403e8bad0c8e2ed41b390b901a2203420d854508760d94407854b103a0fec1fa81f1050e0abc01886c9176d00c6390871d0062252c4a786270d8607d2068c07d175a105c55b800f164e233c54140b9816e01f45d6807b16aa191c1b38729005e1c8438d8495096e2aa4144826b15460ae43498bb2816f01ec5aa807d175a191c0228367217202e405b8ba481731c8438f861d0c3618e431b822b08da095404a40b7970201145c7807d175a01ec5aa86470c424364871861d0c36188c220846b084a15940178405080e12542a285430b5e137a04acb27120207da049c4b70101011603e8bad00f62d5432387210e3e024c5d2863701fa10ec5c0862121b210142038495094e2aa45da802f00d2151407e8b810e421c7c31c83fd0c36153456f8011000e009c3998705008a02b40ff814681272edc1fa83ef00f60e2c03e8bad005e1f3c5d9869d16aa191c390871f176a1b844f4881502961ba42f284d909fe44cc1608ac880f7024c03d8ba481271044017807501261254247807d175a1f3c5d986430e421c7c31c863701fa1174115843b08562e0454184a706ce1884554873d21b200f42038007023e004456f409380fa2eb401784110f9e2ecc32187210e3e01ec5d2863701fa10ec8ba8b8080f72bfc03e8bad005e10443e78bb30d3a1c8438f83f907de2edc5b88353176a0d2c2c0402f805e2bfa018c7210e3e250a017c02f092a0584254807b122a01f430d83f90e0e072c485801521f62a0c20d80b90e421c7c38e88ad0cb222c2017c161122a12a4322807d0e421c7c38d861d0c2e00bc2668b81012a2874018843b080a1f1486c87e510d211fc0978bb2806301ec390871f0c6e27dc4208ba4805f03440b084a900f600c448a807d0e421c7c38e861d0c2e18441f780fd174a22e4017843513ee283c50484d909a6196c34e894517660a6c04f850b16aa22140ef8ac90e9602dc46f402f80f603f45d28161095201f4390871f0c3a186c30b83fb07f20fd422a90fb1506024c269810d143a22a444487fd0d3a00bc15981931765024e03d845501fa2e9445c80d1122a12a432280d70126255c115819302a22eca06bca830c360fe487d80d10036058438f841b115202e60af855d15bd024e03d84550172006c04980d68173006c05c8161095200c40b3817322b2052a0b9c7210e3e1c744f6865b13d1059e541861b07f243ec0b080310e3e226c4a0815f15be0f940a540d182c201ec03e871f0c3a185c1fd83f907ea059c0bc84cd01fa03441578ba5120222e44a2845504c605cc47840d18c3a185c03e84cd002a03420c9c4a9122a19140e890490572429459f417982c212a403d87210e3e1c7450e8a210cb62c9c0bc86390c6e03f4115843b137a2e020bcc3f507f601f425481610e421c7c50e87fd055e2c9c38e8a210cb601ec0bc82ff17022e9445c869d137a2ecc1199049167d05e61fd81610e3e0fe4131891902e72e945418239164d059e254807d0e421c7c30e861707f60fd426982b71285058648a84a90c8a01ec390871f176e2ed43708621174a436431b80fd08762e04383840482a30d944078996829b2c043b74095812a071206fc2370425036600d820881af00c400340d1806205e205cc03107ea0fbc1e2407b81b22e9405c820f08221c8438d83fb07de01ec173812f01bd01ee30880d700f60344208875b0c3a053433a850d0296121a0a6c7210e36037c26c896e81bf245406b807b0e421c7c31b843b01be193430e861b0c720954236803100fa2e3c21187d10fca11fc85e81ca81bf10445aa407b88220fd41fd807d055e02e410780d9122a1c8438f861d0c2e0fe405a814d00f618e431b80df04b200b423384cd0fe2243c47b892d10ea07144a582f70cfe149c094876d01f501ee0a6841107ea0fec03e82af01b21c8438d8b4b080601ec26c86970e4d01ee05c80d900fa2e742088b4b041e2454390871b02a21a4c03d415192661d2a0a6c0b901b20ae40a6846f1749053605c820f07f610441f782e70e421c6c097c4d90d21037e390871f07f60fe431c863700aa096206bc0b9041e104448a861d0c22143c8ad80d701be04bc41781a3156904be208820f07f60fbc172807d0e421c7411e90c91316263c5c3865b06a1037e48a87b30b862b0a06bc4110172083c1fd83ef05ca1874308850f01b2245403e8b4b173a1c9c03d875702c1034603580310e421c7c30e861b0c7218dc12a81e508d902e630e86110172143c28688030e421c7c06f86370c72187430880b90a1e1044018891500fa186c1fd83f907ea0fbc59480d104aa11b485e801b000e0acc06b806b039d037e05c80d904022cd205cc0d901722cd406f8151029a04ba0b0cb9f00fa2e745a583fb07de2afc17582c1073d04be03e80d9173a) (ReplayFast.packedGroup 6 0x18ca479c447080d1b261138229048208fc36448f18412000c13d48ef80ea1242476c6ab0c711db62958416874313b416183a081f3149c07c876d0ff5239e2b684248f0f1ba43c348df8b961c0246dc3ab0e01236600982ab041123466b78d7909c235ca466c02302611d7e88b875e91930a7413b48c5a1c6210a45fc069092122f61428754881f192c20748b98d561a4a458c50509251fee18186a48ed70c0c293876a8f7701a425e8490838f08cc0e3474b89ce0b043a5456f8f761fec2b748af8ea6047a2e6c305056d08f62e6823c8b2f0a140fb417586ea04e42cb8174915b0b4c11248a98582192c34548a3814e15aa187c30f0219226e25a84908ec3191c3b0489985b609f244bc4370a5610e232ac6550d9922561da8889860a0ab2442c4910a52124a43ac4af0b1121ce007841490e317242694869901e1de2432c52d0d79216615580eb09920d4633783510ce1215e2ae919c8c4b1154312484d8a8a05222ffc5ff0e19210e325862085af003419c42c785ae0b1c07e44c7802a131a420c4b7091920e61bf827a906f114420c4833880a11e4211482f8aaa1062406c00920c9200e0fa85ef09211ff6229863a8fe30a340fb47ed85aa1a520f7c43b045618f20f4c1ef03d2009c27f80e48bd708c42f589628fb32154326907c8f9f09fc0fd47bfa0de4244203812b03f11ed61b782268f670dcc1b582268f570eb41d886708f1f111c37084070e4e18ca075c01305560832074c0e9000a03aa3bbc1970b9a02ca3bac45d004610d23b7c6390c7616641bb86ec856b016402e853902f50ac615883f305691d961b5820a8ebb13b484d475b8c9229d2094c3030a4e04a23abc5ff03bd1d4e2c9858b086d1cce01485b10bde15d421c472b85520a9407e42a385460a9c07e4727a1b22082392c06f09fe123a391c4290c022adc2e788768d7f1afc50f91388e43009445f471f89be1af429d805a8e3b127466a471b8a0a123a383c73700751c16010800d04861e840b288db04160b7c36e802e8dfb14bc2f785148df3004c25e82ab01591bd6121800d0042286c10587a10de3089c1ea836b005d1b76010800d0dba0dd410546dd80b2049c3df46b78d6e1b7427384ed1f851b767ea84e31f9119fe000820a8407000410182248ccf0a4c33345b78cfe0b1413885b68da309ec13e829905261b2616880fc8d6f35846ac84e11ab519fe1228003000a08241398a1a88e309141bb837108e2082a333c299048a09c450d822300020f34105836b01f916de122827904f6121c10382d106d616da313c29b0c4d196e296833f04f20a4c14e91388cb30a74337462784f209ec0e185808c3f0f741e985528c3b0f541e68552843317ec10c461b8bf6185e1e9870c8c2301d42f4844c8c0f1a4434c830b2271180e2f6811f0b1a162c43b460180a217d443b858b023d17a600d841b09222adc2c985ef0b8e14ac08f43ef8bda0fba2f3c69d0cc5170e24e84048b7b0a74338458180260a6c4ab850d0b0208322dbc3a501f9168615c82788b0b0014000827b04f208241068523074a16122c0c3a50b0116161e78581860e03f22b5c5d7016514962e980b28a4708341b9820884a30034128820a8a1f111c202450d8536004c4ab8373041913be014843489d303c401d44df8a6e1af226ac00d0486125a268c02505c208a2255cfc508863eda254c5cf023d125e10483ad0415121e122820908e30004113446f805210e217dc29907e60fa413b827b000601b4106820905da0ec412282fa889b01d4247444b89aa1854268444988861012215c15f00790fd603682d3004a0fd40c3441184fa0e9c13c4403844a001413c43ff85aa09e21fec24d0a390fbe2c6812c837700a411283ef04f902be15087ff015e23441d48191002206ea1fdc4b308a2047a1fcc0750052154c1fac22507df09e41e6836d073d0f1603382b683bb0b541e281dd07cf0f440ef41dd85aa0f1417a827d07ae07721e2c5fd0bfe1a620eec07103b90e7e18683a701f90e4e2a684068723091431e41ed83de07b4010800d048601621acc1ef03d20b4c071435793661e0a1a8c01b0762199c079841a868719b433783b106831754380433f8a5a1a3c18586bc85fb1104318842321c6208217dc67105f319b417bc5330d790bd616a827d000a08a2173c5f5023d0a5e3498699118a08920cac3d10be606540ed4291a09a416c21286d3042908f61d981ba843b0bf4352421b8bee086208ec0eb01ce17e41eb811c84330f6438642018c8e09aa0fac4b5091d078618b810c83a308dc31983590429073e2ce8170839700440a141c585aa153a0e1c06704f20f3c13d41ab8d56068c1ee869083471aac34a4193816202ac187810a8313184c0db81798ab605ce0a4814506ea43ea0b3c4cb02c31aac337402f805e292a096c02f025901460178050829700bc895412f805e44fa08fc02f0c3d03f601783fe81af0e441f4839281a30d041f8833e81731af435b830b016f0a5c13c40958eca108a047c2b920b101f624a807b89b2123a022c4ff004e221a018c6cd2322210a017c07d175a01ec5aa86470e421c7c0228b8f06ce188485c90cf21c600bc5d286390c6e08ac21d842309b200c459f8725012900c6390871b04260afc15c896e805f02dc0228b8f00fa2eb403d8b550c8e0d94407862121c6205440c83672172))) (q (ReplayFast.packedGroup 6 0x108c5428212943b110457090e321b228720f6c4d503da090c3d0829315e528ce21d8a3295eb09141134af38ff603f2578c63d062a1aea577c50503452bb66c086491aed1cc6220873115c12bae3218fec95d3190c7b94ae385c2068a570c77f0f16284256fd0170c9a3e5256ed01f0c963e5256dd0cf14212b663248ff295af0a7c1c2827a930b125433844758a5e0c4c08540558a16205c1708055086a16344c2847495ab192c7604ad38c9a19247354ad18c9a19247bf4acf8c9a39c2566c6ab0c752a161158a849547192c5514acb854212f4337468b8d361a2a564c45b08652b1e54e885d01f92b161a4909e95132a247cc4ac3848a0822560c29d07fd059e1508166957f172c3354abd8c9640ea55dcab51f512ae6815864920752ad6326902a82a7054c01e4ab393620cf22d3c4f109f6047c25c85a709212ac625c85a711dd2ab624e8cae95573ab43248ec09553192c3268ea6941f42e4507477b8ef607da553c64320612a3e1a58a8e83d310d40f4843895470d9482682bf12612a7614c88e0923307b454e41bb85aa06ea0f4c1e909fe24643924aa185724292520c2bf14812a7e22b86ba953b13540b282430f42089c105830507aa1ecc07e46f19436091410586f104112a6e3d9802e952f142c170869495230b4c0dd4a8f9c5a0d1c765499786563cb2393c727132d2a361d2833c95170d346ed492b8dc224aa544c64b2051132e87486628987130c26547f78c9a1fdc4534a83850e09aa3c3c6430f0d2a06324836694fb126c32288b48857111c2154a678c8a299a3fbc49b11691dce3b987f68a13142427c811e94f322d43bf4a7787da0aba53ac6490c9a3e92537c507087129b63248620942308cc50848f78c8e3de208ec8f71039015640b850b05c21344390811d00aa10d2533c64714cd12162498485091d1f7e0ca87de890b121427783ef08dd29ae18b831500b51e1e34e87868e2f1c6438b862e94d318340ef4a678c863e6a531c2db0a9d29763a1877e94af0a2451647958f2a239a4aac54d12a929563c190911455292e253828d010d2926119859694870a348a649d3876609ea093c059024e0172429c327193520f6429823b8476274c41e4a39894e099a518c329064e3722516c64704d90816130820480631534197803094570c9c0fc49f3888627ca511c6471e6d229e14388a680f7125403d8422944311043eb87cb143b108c03e8266942b3e4477c83811f8128460fb85a101ed283e193905e9417379c3218de494130d1c3ea49fd84520db411249f9870209b24fbc9f71fce192c7be49f78c86191c7bf49f59fbe190c7ee49f3913a1122131c22504520db413146578472195a4f6c44308451dee3bd866290e7119443949e988860e4a4ecc9d900b11b9637287c48f0f1a2c3c380f683b70f6c0ed49e781de00e24f0c441212241bc40381f704ce197431849dd85aa08a24ecc16d02e2166c02d44cb8996047a4b8c43b09b213ba47bc0290eea093428e822711ee25c24eac43b0aca25a24e8c0f90c6127360d78144939319148b948e386220c5c05640b18152238c05849c5875a0aba4e1c33b075e05124b0c64912c126f61ba859121f524d649a8d7692d711044b549b7822e34b24d8c3af075a26c41f983af075a042c05449b5845607e240cc3ad074a159a3bdc8190ef506de00884cb036e02c2396c64b06cd091e1f683f7048e1cb24d9c4cd032526c60588535015112ee1e680fc896312c425d49ad888610924d5c22911d208924d2c3e907e60fc41a98263044d248632284431241267e321849b134d0b9e249888505cd158e305860d0ac5266e01082269323008437d498f8b8e158a4c6c3db03bd262e3218620930b13dc356869492e310a44b88984930f0c24085495792ae34741938d62930b10a4320852d0d1e1aea4bdc57308b225a24bbc97712f3045c08c8d2092ef34a408a8d3c92eb045c0898d0c92e30c2c320496f85aa10424b5c44317ad255e194832f1a212556848906f101207e4203862b0d95254e16a8224929f0afc07b494d8886101a2e3c5c70b9e12424a5c2331289251e08b8d64890719342414945869a085451887ac9287110421249418e7a208a41cc06909e612c424745a184fe168240ec02308ba10da3e3c8390641195e0fc86c50c65195608b8d2e8ca71aa42034031928200c420487cb0f8e42e440e865503f500c632b8653006125062a583670d4e207485c86cd0cbe07ea49ac64d1aa924ce322849b0d4d24b6220834e924b356c24d8d5e924735dc3228d7e923b04646a04761850e42c43b044bb8976047a48cc3ef0925245e0a190ff0291245614a82c904f1243e3268a5a8a23190c288476b83ce1daa485c643154505463218150915b191449146dd84861b72382c1ed0e0902be03380ae8b030f3c2c043fb889e0fea0ddc1bb1555062600881888bd317a424740358e2e00d23b6c5290ed903e618180f88ecb0db43b24803896a200a3fdc2d104490fe61fc8aaa8a4f149c3fd425f804a22b212ec25f07ee0972417c463105d241e14e85848e230044388484180d2210237cc0690df10fd61fa84d086b301b41ac490585120802480c2d50d31228e326847e91330ecc45145ff80da22620f4c06f03d10f7e1ef85fe8eaf0f7c3ab46f583da1bd247bc58f13c9078629d81e0839f0df40e742918522) (q (ReplayFast.packedGroup 6 0xc141f482ea82130c240844ee9871a035c1e782789d970f743864e558ab2104c2a186130c1610a42bb48958cd622543374e0587da1c3252ac231069229526dccb4921521ff4000837b1226249a6d8c58d023d0e7e1e6839e9b5b0eac07e4d8186f603f26bfc3150c6a137a6bcc46308311d9e3b3816286fb0df42ce90fa96ef14d45bb4d3f862219a415982b108960eb45964d2f8b3a0df43764d1d85860afc6aa4c9b874a0f3c07e477b8c920a34250869d0ef531d600d8029044a1d44596820915370f5454d41bb80e206ea617c6ab0d21276e01489db12f6047c2ba8a6e96630c8c5984c2783ea226c0a58b4c984b155408f4b1f858a03f41c38b1e983b00042aa859b0831305e29785d4969713b41618b4a98271664295811e97d73dc41948f5897af30ac617832918392ede6128c49065231d25dac32918092ece7408e4506523b0a5d8cdb1046e36e25d7cc3f088231025d6c23317bd2eae2558c3f1882110462244ab89562ea622284471f652e9e1198c44974b0d1c1a48d9c97473a1474b844717f52e861188bda973f157c20c4a5594aa085227bc4f7023d2e760898d9c973715d408f4b99857a0afc07c4b97a28207ea5cac32f191d2e4e6d683271dd12e465c88327065e3f825c8ce050652374a5c7cddd0652384a5c6cfb9093a3f4a5c5ccf3070233125c4cb89051a0a1476a4b8999820a1c65c4b8787e60fdc19e416d86ea05b25c2cf57022e39525c1c28503f52e060cc83a90715274e1c289d28f4b0d2410b87a506412dfe5bf8c1f184e0cac5ee4b7f96fe312c1978be096ff0ca41938bea96fb14a45bdc45f082d294e011800911ba09545298afd88ba008c02d4abb87e20dcc0a14ab5956a2aec3228fa095372bf454d4b0b95fa2c2a254cafd0951157e57e855e8b8f2bf42e342e795fa0b9a58fcafd163d12ee57e84ba87df2bf41f748af95fa22ba4a4cafd12912b1e57e8ac689872bf426146f195fa1bc20ddcafd0375169e57e85a68c4f2bf4313448595fa1212284cafd0a1112c657e84b08d932bf436442a395fa0a8a368cafd0da11cae57e872a920f2bf448342c795fa0b1a391cafd0e45199e57e86668b6f2bf42db439f95fa0e7a301cafd0c05161657e85848b032bf42c0460195fa1802308cafd0c210fee57e83fa87f32bf41fc45e995fa17a2017cafd005d04b657e812c80a32bf4028414b95fa052a08fcafd023d03f657e80fc96f312b45bc8003091d2de622784ad082d22c603788b096ef027c1874b758036082455b86690c7529760fd88d394ba234a5b9c4b503ea000c20b4a75801e0cca533ca6714e9237600688dc96e3236c3364b6f90be017a38dc06f0e352dae271877c96d3127442a4afd95fa045c5b74b6580161dc243cc2c310f12d8e3f488a296c313642f24b5f853a082238ac6430e292d6632490a4904f19144134b578c8a2ae25aad09107c52d4e1188b51a2a608523e9c23103f11e363c682168f5b1f4c3c987ac969f0c8c1bf8320969b12d420b4b4b818243d41094b4988a6106248fc4a1057a247a5a2c24504452d0e326826a83a31b840e847d9892a1f624aec64b12b92d0615e88b28f0345342a68780967f13b42134b3d80ea001c107802a96770af41094b3982621a422afc55f0ac2047a592c30d04c10cce00f83329293252411483db01f92b962ca86ec955f16644f2468d89da1a324a4c227060e08a23d7c245009d19ee235894908e51756189810c87630ec438044cf8a52133c22585d50cd914ee0c780068137026c0bd409d813a2c9218bc53b062d147e1868aae86bf2d0408b8ae486630ebc05941258dc2111c0e840f5846611043c282fd1672108c3cf851f0f9a1f5c82d9091100e433c0fc8633042a084c1cc835f0d8a0c6c09283310f5e22ec07a867b06c92ce63c2865d05f92cde11b8445011112ee1b584ba966b1abc1a144cb899609aa599c73b21b200f4203815d166315140a3442b8f4608dc865842a8287050c0a385d303792cbe11890de96170b6458548af915e1452596c01b04152c7e03a86d08b8f171c58f4b2b800609e2594c07504f1274e03889d3032d2c9e3098576858b08fc1624221804a08822ecc5d903792c962eb81bc880701c413a4317862e0422162c293058a100a3dfc73704621efc01e4b238d562c86337866b01e70ed40794b1f8b160b9a58ec49d09012c6e1e8838a96330e2c1e8819887df0fbc2598051092512a620c84170b1612a24e4c9c90c7d287e22b8a1f0c6d2c5e79d81171c91168611889630b42084a56bc2bf15134344396476b835e02c209dc0a3027615aa0f6c02103d9169e03985a68e331c643b54a7594ea2a2248cc02112311b761fb86dc956b191c55a4abd8c8e2af254ec017153929d63228a74922b019c48a43f580e22b5a1acc3f5004a0d6258ac00901fe007c02d49b5936a18f2589c37f033d2c460d78196961f0dd419d48e9804a06b23f5c7eb04be061c1e688e8961b1a6432dc65b0d252c2e16480fc80ab00a454b872100aa2c2618a86be952300a41ac806d15211e461198790960f117431e4b058a6e28ea581c64718e5266e126899a8c4f019c3134b01a1f6184c0de4aff84aa003410541e980de13fc01381e88d171a2c5424afb869224a257cc6ab0c6d1c568998715084522f632588bc95ef11047bd4af3854219c2542d05b209a) (ReplayFast.packedGroup 6 0xcd487e841895e32bc431b50d187ee0fc415b90cb9dd209ea864c5a3023d2ebe1948a8e8523111411b880f05212ea6118904a97431acc31c45b18b9201fc2d84861848a1d423b6c01910c1042631284550eda042421a476d8eda25b2547c23903f121b62e5886c85bf0fb416f44cb8c8e132a2c1ca8f174104ae2c1812a953f0dac54f43dd85320f72563cba9175d06b601381ac86a30d4441f4a838c8e2a0a332c6470cc91c1600b8ac684df09bc38250758b5e41d2842c0112109431e0078918a17f241c8d24b5788ee2d5a1cfc00d12310db61b6839e8d07142c341470b8b921c2a46dc5cb11b507761ac81dc9483192c52048a78c8e229a563c2c5158d42ee39690b78e522572859c0fd0546093c06c50b1a2a6084a7b5c53514fd3b0e3268f6a9be70a344b141c385d20c240e182ec919b007c46645f7822a39ea2c8c5f50bee1a622c5c58b0b211a462fa85f70d213326142840e8d4b046469d4327a1e21a92024c3271f96012478f4b95822e38b2429cc211b190cae1958853172a33226dbce7f06923b0a5d8c1191c312e8670c83491c59265e1a68ff4864f265c19383291be5265e4cb8db68bc736245d08d8682c7178c0b18bb0a15f0c4435e50ad8bae0f9a2f6c5c90bda047a855c11917dd42760888e1ea137348470d8afb1c5930b65d68c53046630b284cc5ab023d179e32185e6a12f119c4a88aff04aa04e402f46038c2212b425986030c02212284ac5a50ab6150a849c00b0dc5422e0049078953312d454c8b4c991712d40fa88030a550cae429832b0652322a47ac6431c1914ae8ce88f50a56157a03dc44100f50736034801311b2073437c45818ffe16042a7483d82223862314c629107906fe22281bea11327a48c683e2a10f00a41125085835e4492788cf111e57046408b8e289e2339f46dec1151dcd36e61a4821496fb114c31b85951b710e862b6834d074123562298b7c909b323c0878ca683b703940ed80e68e7f1cfc837808708120684426475f851a23521b1c2871685058e11882391b7904ae09583630aa21d7c0b14cfb822a3b8a610c327065e39fa5eecba51b192eb66108f2b046e3c42389c65111cd178e5f28bad17b90f2638983c90bc61ef2666c209040e005c5c34853999a214c6774ccb99b633ec1438cca82770ebc09d508380361bc2840c58d0b1e2be283fc4ad023d41f62208392a0ef08cc825507580320fbc8d54b7989e22de2530c44111cd23e63218a60839706bc0e5423d8aea156408f4135826a23e2056c0ab047a02b2838c7b301f941b643b853109a517164c584ed0b892df621b843516fa042264dc5fd01c226324d8c5650a8a150a27bc50709ed14be2e7811e81ab14bc06a421f844e082c112821f04110f6e4d8833a87b30f341eb819685bf326c1ed8196852f0b7c14b83d904511e5619b80fc83c719140f1434b8dc215b41a58794834b126c0d2506589da1c52831c14f097a0aac37c8505026e19ba54fc35307d20cf23f7c4e30fde106a046c24d0119062e037818a89770e9425d470b8bde14a408f451d8e1617c42fb854287bb0a4c07e83d307ba09f2254c5990dd90bfe31e8a9f0c7104262fa84a8818f003c40e895105fe1dd42c585cf0bea2df408f408d8a3a0084233800f0102016c29a8771018e023408442e587d20fcc1724665894e0a24332506189c6108a565c54f15960cfc0a7505f924e259c22985198bea14621f7c001000a157424883ef083140a62d784b7095a12cc039855d0aaa047c1d489878bfa17921d4c19f03320ea42b543ef88160fbc2a1440d80e616bc20691ab130e102c2168542930f12b425984190aaa047c2ba84fb086110362598001081a10dc2b982e6812b257427680948893129c22440d581aa261a350c6e10d4118761428b4288ff139c324849d08fd00be1b585530ace18740174a9ba052084a10fc21f153541760388307853a2d7c13d8279041a148c1838c9aa0a70d243d14b1f8a6211ca512c85d153a2c7a461c523161609e2416c445105a230a3aec2bf20b20c7c56b4723846617861b287f5209a424482982148b0f1d3406045198032105c20c85290abd13be27789690a521c8a252c84f0bae430441f8091144900d6220878b0f06438c39d90d9100e108c212875d007a099c31985190bc2161c2528034944b0ebc0de48fb91f6110451248fb91f63bea829c31b03f141464d691b1089114e625386a680bb08ac825405980ba016429c846a9387270c0a3504f84660d24825d18f03f141262239042955b126c55643e783320f9c0ce504787ce0662822c6951d961a42821c34903a14106599862094db0fcc1fb833a9177191424d875883c7126c0f1476389c2126c3c2471989c21df4536467989b212543c2407da1c64364211807d0809161e3c5878321c61cec86c88070846109401d803d080a101c31986310bc2161c2dd871880f70d943ac905b00f515f616090588a4f0d94852873920b61114814842286d308e422281f90ef2416c39c880f084a108c01e803b0c6218cc2be836902c619e429388bb0ec5069627181a48d9704d4365503b822e3a1a815c119022e387a0dcc1b90289266622289988b2316440a25029817600ea7cdc0010262106a4ffc69908721c0c4ff4f71874a0f341c6486d91be0ec41db8148847708ec4364f3787d20fcc1754f2da27a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265254bc0290d062a5c5848720a36b224c39651b3a0b627b245bc645116d46c62cf908ca35f0ae486e51ad80ce278a530cedf14c238728d4c4e313d91fde01487f6960f093458346a380c61a8a5d7c4c923391cd639a8baea34f42e45404a2d8e5228b28d1c10f022638723dfc4430f7d1f3e19187cf068546862208718a1530afc270868a9b5713843c24b7d89c227ca345c3bf0d1527060898daa8ffb1ff48548b7d138104260078023021126fe56689bf15f1467e1948ba883df21140f75197893a22d28c9c3292325388624d8a269a43045c7104cbb9976045c69051958652045c7155193864207ec1bf827f04ed45f6115917c9a43348464f880d17dd463677681171c5d04ae15c918c807b04ac01e519186462cca8c7c2b90456463645c88ed0e061b7c36c518b8c9a3b6a8c4cecf022e386a53dca7d0efd07be53d81ee886b009c21a8436a30f1364400517b888221a269ec49522f52e565ca8eea997734f4606880d197546161949076a30308c42444219917208640d1483f8e560d0c41f44ef89de2ada8bfc24d22fb1174566517b84fe058257ec01120f12abe5668aaf11d9294e6168b5f053a18d41a14a018e6a37ca064c00d04aa1dd45298a0115fa032418b507f87e2245a4f4d17313d1413e010821e90d3291c43481f883df416c826842503de0852770cd2f20fe051a284c329209d10d628484349c47388c7705179921a34bc31e4e23822e388a128c33504a1200657c8c2f0dbe20028b8c4e7115945be26c88aa931311944c4516d8c8e240a8b5c49508762012329c43b11cd14be10a84410ca514a6294852ea033175c04881bca027045c73548d191a2404c81284e32031404e27684e7202545a61a483471d55459e0878e7ea2cb045c6e04db39e26044c6d9516189c21f025e2cbc518aa12746324b819702067a8afc3a507152ffe08b8bc897bb311408b8bfe95172e945458bdc8a1315cc284515b98820d1c5fd4e1f8232387a8abc1191c3543368668214a2a7349c73184e31cc94546767914b822a397a8a4ceeb022a3a028a3c287050a33aa8a2cee12283045473b513f9dda44ee0888ddca2733bb489bc1151d0544d67f68fa907023c12899c29d06a144be13f80d88bb30edc2ec4b7387e60bb2056c069015924de24584f3126d256e296853716e50ed6851889b076a19ba423c4f512b5114655b8847218e420c2c98472876b0ed446f440b88a2102a432c86516e61ae235fc50b0d06009c34a86990a6e0f7c38686bf01da03a41f6877500c60432896c01500d2309a886c5a31caa122a612c44d029623ba439c55510e5216e247849109e64322228c55508a2104a205cb7910b6432427d910c87970f2c89585310816114484c85428b9344842ae85c90bde44c22e7c5cf184944ae2e485cf0a850c4e00786e280970c4c29a809900960432219c023086544a62aa90c8a24f2e1c891c3ad056544862ae85428ac7158c2a14771801e1dc2546c83f0a462a3288fc4b700e641d41d4511d9bf20a3464a44298ae615d425c885b0aea15cc25c84f1085208f4209485b96f24324245430d861a216a88dc01522c5444e84887f0898f047c2ac84c694ff113c20c8413000229fa83fc377122529fe294896c949b114c578498988c2047a2f6c1db021a29fc1f68a4c897312cc83f42e7897212bc2f682e692371ad448d45d5821a17540f083f71311443672a811ea18b12fc23090c49ec71dcc0d44e058e4a17240c54c2d853a20fa3bec98b09da1df244bc897221a10da35fc6bf1c0a181a5d6cc2d175a444c11c8f62a233045474946d78dae0d92584c6351611436e25390da8dcb129c37284049157037c45591108d531aa428744fda23213f42f2911b022e3bb288dc115223313f42f28e2f222f046474150c98b52432288ac4b9095e047a428c6071d961c3434a83ed14891b5e422880f0dc2214436b4ef782223bda86dd0db1209444e1188baca22308dc318510f822a3b22886c459023d442e89e82b306221a52883c2bd01bd441611f824101f9224e14290b9112536062298682969703c45a54b57850a12745ab861c93ab1a844ea887a96af1e743cb874321b242440428405006607da55cc30d1b012a9e5ab8aa71571440e2fd870c8f5b08cc244478f869a15b43d689428caf201c84884470472195c3c7510184660af4852456993fe0ae449845258ad21ef209fc13f0a4943fe6538115197502de05b80fca1eb00343b850f384660d34825421b8436086421c47ef803215743f74811850e191c40850f18a8e10fc20350ed8c9240da874c8830c3929e63bf878b0b41165e24e8a790b2d439e0049162a10f08ac15c90868ed700443b54dad879e36b2509c49310c5027e04f8a12a1cb01ac07649598346058426c895896ef12f438d419580ea22c438d85050bfe0b6c0ca827916ee03a286fd0a712512c460328b1089d3111c27447d9815202ac13f87d8819b1b840664519805210d428c8436932713b43ed495f910a124425c811e92b7140c08f4959892a228a49dc4510ae610da1c7c237071d24e625b871a926f140408f46c593260302360c6c10d8a2564363895e8d8b1b14361895a8d8324ec49c86c1126d1ed61bc87b4a1bb08a44fe826307da0d4a86bc22b1629434e326900295b742e456d4ba986922ea20bac2d101f905b600d817502da) (ReplayFast.packedGroup 6 0x4432206c40d0b112d260e69062827f0ebc09f4a4d949a39e47bd8115021e46344e78dd2949b046408b9243231a399c4e7c071078d1fde3fb8fe491ab1f0465646b1939e44421e2c7fd149a26841fb86ec823b04741e2852c88b3150435842cd88ae116416646b18ae615d41f381b109ee047c35890448bfb351c08b8d248a5b174c7af43c588ee00a44bd85fd0a5a259c27b850711aa0f144f5d14b231917f62fe89e5936646321e2c02905aa277410d88b9078926ce08c91368ea33b048b88eba8bfb26cc03881b392f600a41258a1f160e04f600381b30aea16ac21c85fd0a86158c09e819883671d4408f81b30039276e0878dc093673e14484c1171ce1165e9118f74864b045472e411d823a490408e83250a27045c7234325823a11dc4f585130cea0c9429687f6864b144c014859702ee490c08b811307ca3a241928cac8b2f099433a80290b2e045c7498d3918120b045ab8113196e0f946cf475187ca047c2d2817900062422125c6ed13ca092c3a845138a261fde08b8eb48a2700a423b897b0fee25f44b389db0a251fde08b8ec11d261fdc75d89b313df044c6cf49eb8ba6047246ac5a511aa395400190ac939f045c0898d8882f306c40bc4909800e24241f345d3822e39720c9c1af0332064c3ab8c2f09990b3608f85a50a86174c1f3411d9e5244e408e867504ca3d7c01482cd0b2e3f92166c9cf1d063f9482f82cc939f00a462789cf1f8219344f591b518fd27ae1608b5719e5273e014897387ca189238acd29021e344237dce81021e376a312ce83059b043c6ee411d84ca0b3401186fb023a189449d897313de08f237dcf591fbe165e123899b13d60ff208ec0230df6193438a811d19d23edc24e8597139e43a238ac0230df63d546688f4f08ba165c1159179222104768bf811c859b11dc16687151eb23f7c296c02912fa259c289c5750a2614b43fe4715859a2d2438a864d005224ec4ed8ce921ba0ae482a861c93b700a44f7845312fa259c46a8575047a13dc00184130b4a42b238acf5508a61db488842cd9fe61c547af82cd188a2e647db42cd989e3f0401482cd020e19343fb89db13660e5c42649db84ca11dc22582b119d645546af471583660f2438a89db1eaa00a41f2923a93b7276c7af50eb821e375a5a4c87f036600540148f551eb220bc3fe8b4909ee1ac411e90eaa10f2d5c8438596a223392c0878dba973333a47aa8b57005246ba4d9c6ab0052276c30581b10b4a156c1f3800302921ecc884834292db183c4d947159cf2276c72541b380ca182c0d985a507cd0f2673e8f59021e00a41f28dd6861f110438a41ad846e111c50c80df1732444204bc3c90db101360d6850b0d0601b416d80270d2a039c13c8537009a025c18744f989f225b2922c1171d2d490e08b81131b29470e73791c3180d490608c918ca47f043c5f0523d99c6203461f523b821e374a66bccd7101a30d291cc115231948de0888c8ea46b0a4462151a7a34e0f8a919c80d18a548c60888dd294c719243228fbb14c63ee2917c233111948b632686491f1948ae6eb89f11bb548a669788eca44f22d43105225822e2fe2911c1171cc1488608b8bfaa43f045c6c7521d8226045c6c8521b821e2fda90cc10f1ce5485e6e79215821e39d2909c1170226364a908cd3d1ced483e8ea8117241b044c6c5520b9622032c84245978c9a165a904c49d19d5481e1b29059209a0c7c10b5205a09a42442d0520382323de2900c17d010d47fe67383c11fad47f635982b6a3f70c8c599878aa187007c8614bc7978e031c68a4b69822e34aa192c64d06ce18843a290b921b21f9c192477380e218122d9c1171d4515fe08b8ca4864b0a1424e8b6903f6021c20484050b660ca419281a90afe1dcc2a847778eee067a8fcc1171b2547de0878dd4a3ab37040878e5e9a7b043c6e84a85818e247e8ea879d0eea008c37d84d914fa247c67148a389c61aac15e864d150a1e643f1826b1a7a228a8fac4a91599212e273884aa3e715b44a551f19f0641a472f51ef822e399286ac1111b9d2ff61198b5985862d620c2c2330d41060608b8bfc82ff0af40c28749018605fc0c090d4830b19343cc87e3030a43828f6c64506cd38863228e20890713b4161868a830b061424151eb8586192447f51e9887600ea55ccacd15722be28f3c47f0c9241ea400c7931001479600791aaa3c70ca459748d3851a234c6f951e19dbe13f477351df9e3e045c71c51dd8c8e0d9a1abc28504620d5c59d47078e0e1f328edc445222113a611b84e8a3b3110c03e50cd869a15b486646b58d6a14525cccb99007545b6143916ca3af002c02d51d5857a2a0a45fc64306cd052e00a84b709ca22fc0a58416a3a70afc32590a48bbb0afc2ee51d1846620428e7c53503b5148600f8520a39b046489d514b8232452a8e5c1151ce947267bb91c7822e398a2acc559126d471603682db04f1204e2708812a38701b4302492f857224ba8e0c23120d146fe222871893f7019c4fd51bd8226369a4e8cadb06cd233e326862121c61fd440390910e6e08e422288cf00761c64446906113a146ee1a490de878b0b5412389dd13fa0d4c1f483cd04fa0f1413b42f585aa08640d188b90c360bd282fc02920bd03e607c803a9b4b043c6d251b1a36244828dccdad236f1aac3364b098a8a270a4cac0250596)) (q (ReplayFast.packedGroup 6 0x13de14e8b2b16bd1166776807104fa09e42088387052603f46ee804f866a013a22bc64d1f2110de324903e886319343248fac863f193478d42cd9c6a09760878db482c748ec73c4157822e044c6c3413d822e38ca063c0c7007a055c0b18ad906ce433c09e8d651aba35140c9c9b91a5104f609e8e7d1cf22ff471a416384b2045c23b8aab02c5055e0c98d67018e064c01e8f29041e0d547f282331fee0b344418e831ff243cc1a6894b20d20cbc5c787910aca1e0c13f88072272055c5238071086e10ec13c825d0862326c46542cd84660d9c88090cf23e22b6c03891388327031c0c9803c84b3045c69c4193822e3b1c7238eb50a123b120aac565086d031e0aa8e8308ee031c0aa8aab1a7200f40b1c3670e520464089918d08ae0d2418f8ba51d7e39148f590e1180e1dcc7374155818e045c56c8d67007a04f61b3874f219e0454087918d027a3fc427382c3213e0554061413d869a437c834909f1efe3c946eb80710462181462440c7827a3a0c063813d007a11dc0b183491c8e3b141948ba9209645f4604412b86ce0d9424490cf108a08ac095821682c7083c08c8113231a058c6ce413d818e045c01e820f08ee064c441862522721bac09e41938d56083c1b38365022a42e48678845231a064c37d813d0ae615d4432853d08b2047c00181b102921f3c7934193869a24c48c7906882c704f42b9857510ca14f422c811f000605e4770845d15f104f640e9095027a225c0028001059a2b3457c843106f609641be84f714da155c0a3413da12a207435587fd0c1e16ac53785070a86001400084310326284c59140c7818e34e409e80c7007a10b40b187f506ce39e473d8e35212244041198e5f0fe22b6c0338ca682c7083c1b2904d0232044c8c68ec71b721b6c08481630aba006441b46db86921b6c71e8e3f1c6e1e8c45b802317e11b6e3918eb488af0d94826909f125236647208e6b230201c43028c02827b04f40638e82827b00f409e8349123d04f6063813d08ee248c691803d1a6e1fd48c0909108ae15944358d3517921b7c194845d1369115e40e8bc8827b031c09e842d8c8a3aea09ec0c71c8e00f4063891f23760d94244918102324134422822b231a085c15c89470aca15cc36d86df0c7a115c229845d085a04f45fa49478a961e9c3fa9091103a30148c98bf4923f031c76346eb80e21162063c03d14fa031c3758347069a251c6b246eb818e11dc53e8ab5123e1baa4a3c477156a045c7938a8f1fc5247e011803d0912045c48f90df1aba08cc6a2491f822e293478940c794fa1bac01e80c7128e0d1c1a68f271aca3fac7c18115123e2e524a3c477156a1bac01e8b9b128e04548c681171e4e3fac5428f82973720742b2845d007a21ac51a848894fb1bac011803d14fa0d1c1a68feb116e04247df4a7d97361bac01e82650046045c5de8a4d022a043c8c687731b6929362448621046629347ee8a7d1f6d2e6e375877509b2031c01191ad022a46340388605022e2e6c5dec6451fd92e6e4e58a3d23ed2a3e8808f82827b01c409e49718c2618342b9889691e701c491c4795822e359a375c03d0dd60d341a38ff88dd700f437886eb0c8a460408b8c4e8de3045c79446eb822e3fb232bcbf3021e2f7a2fbc5f71dc90f2e6ea810f1cf506ee37d8029079622d440f884c807b00f429681bb2271146673981151db9113e00b8029021224ec22744ef822a3bb224cc795041906ee0dd862488b748646e643cb8fea126424e884d13220f2c0878e350dd639fa1e5cdb517c2195c6ec41bb86e23f041e58649110606ec7f943cb80520f9408ec499093a33ca01ec1130232045c296811d007a0f2c8c6444f90ba157442b90fb094a05121e5c109005221fc22d83711a1a2f6c6448d9b01e21cd46c387f518ea13bc39b86f086e300a449d81090a3200642ae8857089e05e41e5403d8232045c7178113022e00f47498029103e116c1b88c89116b127424c4371873e116c01483e5002e3b1c0148499093a2ef4223821f06e232ca24cc7f520de272c4b88404807b045c22d803d1d25116e23b864d155606ec738403d8226045c014845b1b3a361c3fa86210e6e424483788b509321274644899117b6195c11c8447151e00f4479445b822e00a41f2845b18f21274913445b80520f9408b8ec7022e00a440a862106ce1f9422d81bb14fe11fc65b4a7fa32e32c222dc8150f36045c014845b14fe275415c826b1c8e2aee1428cb693ab00a41148225068a08ac4ea4a7fa32e329222dce431cda224c659411d822e047475a4439821229fa21bc023212a10e421b845b09ed29fe2ae883790ae05e441b8a7f07972e6c1e549af802e41724aac64d1e99246e3268f7c910719347c2483d8c9a30f2378c22b23d10dc611586a0848f091c41e8d88848f043c08a8da0823b04741238e5d048e0bfe08b8f5e848f00a4378801310c2091411283d5048e0d4c1f8836b06e2081c44182ff05aa44f2441c8ed053a0baa1b1c49d135d0326011800d0192001a181c2870efe1e740fb888306c50476311811c84770c0c11d41798c2605e220bcc25082d219622b891a8ed712d459043b5896a0ed2375c32f12a918a6032876a86030c0431442df87d60b7a1bcc3791575092e12586ea847b155411e44df89be21926a3c5af223d349608891a29a2312d43384b998966) (q (ReplayFast.packedGroup 6 0x45c08e8e8d1cae3afc7588f111d7a412460190930175047608b8ec7023a045c10d824b004639847338e6d20922fd4849920c84970afc1a48a888437045c02a8e5c823b045c02a811d1c5a396c73783810bb9047602a8bb106922b5c8ab408f811e008a062c48f0316053c25785a9219217b42b98ac8811f10a427f85e480ab01540628511011d031601180270a161344170821b0d31023e02a80c5023a023c084d0eb1cf903160118027127604242d3801906e22bf406282ca811f0154084840b023a008c08b8e6b1d7e3ac45548ebd18061cd40478e410702006c0628e2880ab008c02a824b0a162b8c54b424b80aa15044bd811d041e008c01386eb1efe3f5473e8fbb04962c1c6248f1100d6043c1e48dd719da43048438f248dd704743fe4055804607a40118055023a083c3a78fd51f762b4437588b5079233b23a7c11d0e9e1d4c011802700aa045c7538e8d155222d465883e501751d4e011805520251d3e01180550dd70474788444f8c9a121208ec675023a144422743c5898a0f12227c11d081610a44d98023004e1bac2278e811cbe39e470e8e771cfe42f48a7881513aa329c00d879b0572187471a444f8dd6047401180271366113c0358733878e1892227c40b089e3692375c11d081610a401180271366045c717887f229e0c4c00d90dd05720d9c3948e710cd73ab4723861d196d06ee44a83410cd9047608e85411d0604744d98023004e463403581bb0a1343044f741bb9ce210a439680271c8e044c4498d9f15fa32da08ec023004e279403585410852045c08e8f8503764304122886114362a7c15c8a3f040d06ee4f281170a8210a47c2872d0046009c79488930dd5047608b89e50a8210a4011802700d6047486085410a123f0408781bb1ba5047608b89e50cd63f040118027023a437415c85410046009c6278fdb1e522d5c375c97319e504762a084291fb6264408e466b822e3e1227cc02709f115060f48022889f008c013893b003204241b8844f0b4e0b2a288c023004e24ec125845312fa259c50f843515e215042628e54885319d43248484859743744d282cb05ba41c40a1440b88520fec20544fb80ea2ca42b383cf16e63ba21fcd0050a22402a011c3f909f6008c71744fba22e0fe691c80238e9e13f401185af0b1201cc1fc85e52256150c27884fb0a5222bc1f3855700022264291820d075e0cf21fcc74f00e616242d783f8855319bc33582a911bd169e3da90fa8a27046471144859f42192c8184455822a388a011c0230e9e10344f24433881610a45bc800f08aa10cc20c84fb0b9d11be8e6918c8873045c5d843fb92d211bc27d83fa885f3a9c08b8fd485cf3d4c08b8e50807b47bc7bc4029930e077a011c03d004613f40148fda836747fc6e8408f811e2752051c7ab067500a6011811709fa1baa011c0291ace008c0148e82804700a47f98023000606cc01480a3058613bc2d78589092a3f047fc89310f16413486c84090a8a150c2b982e715d60d92051c003000213bc0518f5e87f315cc2ba8885215a047a0d9c03d1fb600a601487fc814716bc2c48485110a13ec051402984b2144c0118029022e1bac7638ac5209a0d9432180011d76046471785af0bca06cc2d34029822e397401187330006045c000842f07f2221c64d84f1005210e2217ce710582192c39690591126044c1c08cb71b3e0f9471741b38ae61d4c2a140a387ce175c457811f0ae6150a014c5af0b12274c0d9819f03320d0405c85d7014609c433684d68047008c7f980231ace008c014874f1ebe3f0474182c3022a3bb42c4849500e616bc8d58ff912621e2c86c84090a8a150c21784928047008c28947fd822e3b023e7c11917951dce2b28542804700a43a78117087246ac0118ec71cba30245d483291d8900a63a7877300511e762548638805300a48d591388f2b045476747738ee6045c014874f2356046470b4773822e1d3c3b980292356046471447738e9e00a48d291ab22c600a408c8edb198a192c8da4751822e38ea3a7c03d1fb61cce08b86eb807a3ab236dc071231a450432cc071248114f608b8fda8a3f045c7a94509822e34f227bc38120b1113e42b818909821ccc08f8575224110e608c8e2e86e30dc4227403d807a10e469c44598f161e745204439807a1e520aac117173904ae1058b250419031e0888e2a8177044c6cc403d88b23a0c05d8459018e00f423b8aab0232044c749801b1b3e41ec42b8439092a212c714403d81761164063803d0ea211dc5558365209a0464089812b158a46ec7888d99135e39aa05dc0bb08b23a0a05dc459018e046408980bb1c5e3a4c00d84391b3d02f6322900a8177044c08c8459017a02ea09bc29d0b02133c32c40bd818e00f409580bd159e367c4d78e2e825738b46ce801720ba243c73740bd86920d9486f8489025641341158217057213dc84d8e6d1cce362c824887b02aa2fd205dc03d08b2044c08c820f085a0d541b2854b209a21143d38ec7007a031c1a48db915f6085c11582b90a1222b426c80bb017a27fc34a8699004604dc3ab886e8a13389c6cb8e69002e01c41058b4f04f9141e105851f0419116608b803d08b2141c7c180c70df6005c487803c8a0f0d3444190df1f09116608a80c7022e00f47fc8459209a0d945de8eed135e189222cc10f126241a415c822b08b1) (ReplayFast.packedGroup 6 0x3c848298c22808b10ec0814027959e3992011c023004e01540368099011e430437d8055011e008c013806d03ca008c02a808f15220d540228099023a062c0628fdb03b6008c013806d218225c40b780451d06008c0268ad9004e01b4860834d01be0a74497827881bf3f042258c4f19e61274450815f1bb9031602a8099011e008c548818b03b60114013806d2182031473b834d04b90316011802700aa01b404790c101322a4408e818b03b6013422d80c5053a09e415c823d1cf22fdc65380df093a1aa211ec9310f16433c91d90d9069a08f4287842b093a323a11eca811891031622d80c51cfa39ec73c8bf7155a143c11b84470e4d031691d834d047a28f4062923e847b37542158c4683b70b5c011418b8046009c0368155a1821ac208ec023004e2812047c0991ff202640478f28818b1aa43d1408f804601540368099004e1ccc0aa811d08a6008c02a806d011e031404c804d004e3f6c56c86210fea0d9c84890cf0b4230fc8cb8bc0823b008c02a8099004e069c166815500aa023c2a782b90046009c0d3845301320134036842915b21fd41b39091219e16844988bf682070d9c867834d20d228d4435408f82aa02640118055009a047411e808f02063f547908fd319ce310c3218a008207008c036802709fe1c940c585a90bca473c2f6408f9fb6008c036808f004e13fc392818b1c0a16a42f284d70206076a11ec11d02aa02640118055009a114c22e823d086a39f471a8e7b1cf22fdc65382370ef51176229811d02aa02640118027086a38d473d8bf71ce6329c53d8df2886b02640aa8453069a10d479444538046015403686050132189208ec0990046015401381a7023a10a62a0921084bb37446218fb508563f4208ec023004e01540d381550132013408e8429047a097473e8e351cf636345fb8e730c9208c424480311b6d097604c815504ba0d3421ac4770132008c02a804d154e460462744298046015404c8155004e069c08e804d085239f471a8d8d1cf22fdc11b91a71cfd10a60118027034e013485e834d085210d47918c1f085636d221ac34d08ee2a9c219c48923022e9a214c34d041e298c5d6848882ab0264011805515223d7a08ed08b00450266011805500da009c21980992182055204cc4290866008c02a804d00da099404c80c5022e39145558bb30fea42443e991c317390266219802300aa013401380990a8208f408b8eb91d5622dc7484099804601540368027086a13fc392818b1c0a16a42f281db0a6a047426b8099000d10d60118055009a10a42198027022e3afc7228eb91d663aac119877b23da32d485c81a714563672022c045004510ce011805500da009c08b850908520d2408b802300aa01342a0806d15560d9c86787a90226085c21a82b904fa0dfc19084331c8d10d6011806d0c0a367a219d181176910a601180550fd6174a205c447079312748ba43c5894e143a062c023004e13fc2f280c485972ba47b7421b982e038a047d0c30045015610d8ff904363a0c047805500460b2c40b850b0aea0dc42a08ab508510b2e02a821b0a820f14165808f0436015411e83c51f821504227834d0792008c2058c49004e3c448c0810f1e4a281c6eb440b8eea117426c87c10912435c67643c980aa2a8c1e2c21b1f09015602a821b1ebd0b2e5518fd48437150408b8ead011e1504011821b1b021a0c21d81170a16205c2ba8371078a2ad401383c900d60b2c15c86be87931a0c21d83c90c42046486c863f1c4d0e061c08e2e8793360470f43c59cca0f24730437183463b2c617421b8436023c2a08023004e045c484924100d608f47568aa905960afc74681130c4236641f28a7e859727bc1f290c1102a1e6c335423d8046009c4b884f908a6249c4b3823d08260f1421a408f86e23a0c1b88ff9011e0dc416580550866102a227c64d1fb510ce27e84331fb510a6011850b004e10a2205c023102e1594341843b09fa142c7ae8f551ea6193436b8f5a8597008c013840b229e0dc404788170aca015479d8f7b1f060b2c4a28f808817015404783710816452427e910f08aa10ce01180270a161934214c34d0a960d9c3c990cf0ad1102e8a88371811e0dc420581171d8e13f4756864d0692008c013850b0a960d9c3c990cf13ae27fa206c64d2069102e1b88023011e205c2b286830876142c02a811709fa396c7298e511cb2193436b43718046023c40b856509fa01541b843c9939239a21b8c371022e39947368e6f1cce2b3c1a4887a86e33d047a48e491e863d2c4aa892a8497045c8ab40bb9eb633446dd83c11e1d023e05d8055011e3d7c7f98ff915463a0a05dcf85011f02ec011802704364904206887f229e0c4c00d808f089e092c08b8ebd1d62300c39a8e408497045c15f872d0e5219aa047c0bb2482008c013914f00360c4c809808f022e39b47338e330e6a2fd208ec023004e01bc27f8b790866062c88d85a90bd902ee05d8e8300aa02ec011811d1fbe3eec7f88f59069a3c447f781251892424c875411d8176008c013811d229e092c1b8864b15463f8c853838f129e31340068f2686e3008c013914f1ef63e0c1a682cb042a1e0c3c490cf100e1e4c7c086e1150e0d9c33b86d8859708dc1198c33001a3c4a125c05501763d7a08ec0bb023a092c5519148849702ec3ca411d80aa443c05dc0550046)))) (q (q (ReplayFast.packedGroup 6 0x441ed436d85aa254c4ee83ff06da09f2439c199130e0f9a437c4b70b1121ae14684a70109219603a85af110a16242b184d703ba175c0cc4861804620de08b8ea0906b12542c448178b3611ca408cdc10c7e3b3a402c64918d91fce3218c768f3b472c76f478da1aa3b7a3bdc24d155e266a39fc28721751cd673e86431cf51bc68f38e9a85bb127439f42199cc239ac8b08ca4825f16bc60540e399d63f9c8b08fb881c31fac07180231f9e038423b80e30e4e0b740978721045608644068f85111a33ca10cc2190de204ba351d0e3021e48aa10cc0e304321a060118fce8433038c09782e109a21c8410c822b05ba3e144088fec85bb038c7944201893a33b2097c02301c6038423b87271ff23fcc270862121c60b72071c7eb01c6080492080e30e4208ac32884d1025e038423b82e104322ad41fe80250b261a8c5188834825f038c100924101c60b84268899501c2193401289fd00d61dec09780ec8cd7045c65540e3804619ac07191c68cd703840719241004a044c33586808e5b110c2e146819b961a8c340466b80d600941e3920e81c74904070843106ce1ca408b8477004a1bac351909301c60ae433546eb8226045c6cf468188623eb467091611f210806920872105c2009403585dd0de21dec3f940e1840203843408fda8db3339c142888b11191a0610080e100461a04170835909a21c8410c822b1e6a1b643758adf20660ca43968f9f1f0e45ec7cb472da1a640d48bd90268dd720d419490328db31a043c692408d031fac10080e10ca2050434091ef0fea4244194802503f60a1468186a324251a0610080e12065089e08b8aaa81c319443f580e1044d0cfe3408edc844f089c025806f004600947c28ff31f9e3f0432588430e5a224c8ec86ea81c31fac32880e1067d123608c8d20867f012c19f89090c963caa19fc02506ce044c08c8edb100a1b6216ecfcf0fb63a0a072cfaf0c9640f2070c06f0b5e17943dd848d0a42039407080e2844f012c0378023067d080641b8201044e0d64390822b05ba205c79042dd956a1e7479a4227906e08043288fdb154e0d9c85c802506520b7481882271f3222f4089891119961a8c6fc42dd80da0b4c0fd827f04f1089e81883291f42009439a88bd1c021a8c6814201844e3fb411387eb1f0a012c32887eb0a2e20543cd881104560a1c01288810401089e3f586510096145c11381171d75089e194802506ce42e40fd8287051a089c08982dd0d460dbe08c8cb885bb04646d1422786ce42e40fc822b004a044c1128227022e0b741a9836b06de362c0e58ca4906f40cc3f586511fee012c28b81131f5e0d9c0128e130d46224c684463b8d3618ea40ec2971355205e7e988111ef1131e41784c68d03298477145178a2e1a02402c6a31b5d143e8b9850e8f7348b47c347b595a2192c7ea47ab8c9a192c800479d865220d23adc893093a2d8a2f3c5e7127a1d6a3c9c4e1104d04be26c87b9025d1e3634f83130b251dee170802511d51dd668890af21451dc626c89ec8ea704446ea474f850e28b48ee4735941e4772025c04b11211cce80d850f18c11c9e441844f1ef11c963258f848b270b8407141418862121202cc00b0f6a1ecc124890d0282164c02c410d87160e9483f40e3804a08a44d583d701c50396035802501ca2e0444282dd0219038e035802521ca038c60b82248de30b8401290dc8dd7313c8738cf28db3224c66246878f3a18ea340cabd1f5912360378025091a1a04249404b80de1414170804b0e351a060e980e1135519f6220844318c5039e3258eda80c3039c4bf89830cfa0182073c2b900c21a1c3408a0c80970094073804b0449043601280e3182e04344ce8220891b0ea4248412f833e04bc0cc40e580de03b40728f6b0919173601090e6860b0c140dd45a381c20ea2284c0710046168c284856287b715741ed908e8b47158c2d787ba8ad702b4477450980ea0fd42f285af0b1221d42b58199130e1452231c443093a201222ec4c116f510a603a845c882701d444d8803096a14242d184290aaa118c20945638b5e17942c488850a2a182c4c385f51a8e066426b81af0ac5070e3dd82a1097a153c0e180ae856f13ec2e682b70aa60fb41c646d780e21dc235fc1f510061aa61da895b0a290bb603a83e907e60bb42084683889a21242d684b88cef12743ac46518de2391a215c443085518fe0398b648c0b136424a89f28bdb19444f645dd804a453a2d3d0f9018115d600c855d083645ac20c43db939a0dd41ed433f896a07d444d8803076a256c86485152252009420984631afe0cfc11245738aba42d22b4c4b50b1114ae281852a82af055c794454189da22a205bcb0b016d149e25e8af28a23445442d450b9e72192c78d450980ea0ed44ad80b889ff0ae43c64435888a10d227cc8db0ce1133e22282371536108a22ec55d00320f1c1f78b991f3616a4272844d0372307425c445390e6216a225c2370a4d10d68b78422885701f4310442980de211c88a848e870b070405f43038652316213ac4cf02c1047608e830284bb0e1413a423d850a359c5a08fe483b70a1424e874a83172b1487b884a82df127465c415f850a09b2093c1ff04ed04763f38826820719243228fe681bf03ac106829d00ed03161bc8126813331dc8cf903c811f19248064055823246f2026cf331e62) (q (ReplayFast.packedGroup 6 0x1b66271882680ab1a8c01085d100aa19645b240558db2264402a46d9822637845058c9109c623922acc0330ab2008436c811902261734706800b23563b545c486c10cf51b6601985590042046408985cd0db2002c8d58b890d8219ec76d46d99b9632741cbc64700420e5a36bd0b7117d1a8e08b8e8a8c77008408c81131bd6002c8d58ef88afb044c6f38dc3192222f418e857c8ab3224c0198021083a01d41b4856300ea2d9444b44df9f72262c7dd436980ea0db21b1c63b0cc50d4e2ac84de811b02346b3808d0066003c01088930d460d4c1b186d713221c9c36c43538d460234019800f0042224c1b489910dae0d4c36cca370d9b20543cd86d91ef10da601983690d47023489c435386a6191448d435391ee3f4a14bc29706a5163e56c8fda8207040c2c7467b918244d48cd465f95a21ed47bc408d811a0962242c95703f50236019800f0042224c0468485023246341588117159e28da264c64d1f5d1216449808d006613240078431146d02364498033011a003c20e84850cbe431448f8559969a2a6425a867b2192156232fc4850066197c3518119231a264432f8117156a399475483290eaa0a1466546a3801e00848d581190d4642e41b386c19db6191c782465f804217461589240890b224c019808d083a003c36690c509be197c089848506ca416c36044df969a2a6425a87750cf61744380876b07e6137a366c8930066197c0078021248246ac533836520b6044c360d03109da108c21d876d1c011a8e8b18b89232a07ea32fc03309931b5c9204369804247921b1c073184d071600a84c91646106a019c3691ace0da444980330d46197c27186c11f82313c2f68443110627b40e287cd06c633ca360c8930cbe138c0198369189e3f0456c85ec8d4700cc44983690cbe138c36086a31f722ef42f646a380660da4449865f0c8a1a8c360cc3f034a311a351c8a51f81197e019836913ca224c6278fdb0bca13647e08443113a20d22c7cfd30c863f5217ac0730ac50ac6038836c84c71c947f94163916a3e12019c36913ca224c01984e30562058c42b849504c60bd444189ca85eb01c41ff82d50cd209f434987ed070e440a131cad91395058e0198369112627941588c4f02c6220c23b858f06ce098c17a90b923aa0f046c642f5935215b437d416389c601c41ed83ff04fe0bd441681628b1f459c45743db95b20f6c351862087b739fc429865f1cf90ac61b488930066138c6278bbd13ca06fc1ed801905610f6e44983690066313c5de89e509c60f6c426892b10fd0f6e3af83ca856311dc1ed855d02f21b348ce89810831098e46f884c83bb486c5f0403393ca224c1b4841d0066098c7ed403386d2279444981dd189e00cc7c286df05621b047e942b1a0ea21bc06882b1228e163a360c6c110de0f6c90846c1850e0ac436090751fb51b0606892110b1f01cc2d784930922140481484b30972150c37f858f0d811b7e7eb80730b5e41d443784911bb233bc24a88db021e3082019c03309da3fca019c6ef0dbe39f40198e7a8dbf27dc36f46ef9ef2397c08790751b811b7e31090e3021e1f6c6ed90751fb107764f281dd1fb50ede35581610cda0d0c1a083b720fd1b367ee875f19d1098e039826286d30964449892713ca0da446583290dd618ae32684e30fea0d944e5906b13524244404905b092a167c2b281fb03f241842a1827f050a0a1c115843b0a8a1c4436586cd0dbe18ac377863d0ce23412465c893124e0da42718113119619341b2905b11d627b448648cb8c9a224c3f781171b350da64498927022e044c1b484e317ea2b3c6c587ef0bda39821b4c9e500e2224c49389110652045c089865f09c6232c4978369065224ec1ff827f0ea924ee60185ed1d190da61b4842c925f27944498d9f003215741ed8179233a106429884d30fde0da63278aab18120bd41b48eb49257000451b465f89c6192440989610fea0d944e5859f0aca4244404905b092a150c0fd81f920c2151413f822b08761b2c36686df0c561bbc32f863d0ce23aba493c8cb123f045c75648df802a28da465c9e51126232c2d788df123e360c19489270f7635b45ec88350f9642e40fd8117050e34c2493c3291ada2f6441a87cb217207ec08b828518f1247e46f8b69022e16bc5e48d27106a21243e184d92365237e46f891f1222045c0898e93065216bc3dd8073181220d446287cb217207ec1438d971d6e20c40d784930a02411a48fc8df1222045c7498329181220d43e590b9157607ea488c1171d89243608b8c0491d7045c74748df822e237c730860517e920d622188350809237e2d788ef1092125426c8e9313e63022302c5af00e6124c3028588918b231411c48db850a2972465c9e520ea1baa45bc1131c151afe0898d9a83bb16bc83a850911de07746a3426384c61afa45ac6471fd922962718443114922be7eb87ef1bb122a61428cf28d6b19bc0b086b48dcf1d0c90046c5896a215a019c28712ba0254357879700661b9a357c4ed05821b144ae468f9282291a131cc2703ea0ed400086af0d561a3c131423989da27b20a8c44504720542450cc710886401244bc113023236ba440c011110122560d785af033a06641e8810c9127008c445c8611f9d221e4308023242d22064e68b0f0f9121ee08b8e9487b701941ed475f904e29943af43db835e) (ReplayFast.packedGroup 6 0x1bfe52d8d5a8ddf296c6ac46df897e2dea36ec1630daf045c11d46cd9d32045c7e346af85c61c2434940278e4e045c01346ad94b634a2283ca411ac10c361068b2d0a0e0c340ce46a390f63f0a33dc2591acd19e619c819485233f2c7f08ff50522312a339cfc31fb248d47e84641a06a409c7ed905318d918ee00c84b3095a26245cf462b9ef213f47bf4625961601c4461827d0bb30a4c1c380fc8ba3020446e809f212d0256437809480ab008c02a45cd8c924582263c015098d037e00180de8b93172442b45a780362a322ccc4c9206515f637586248ac324e40a5455f80222732129c6dd006503860708032809f094c02745598c9242a22a0c023080d137e305896c898b13142b0919c88d7122c23544cb89c641aa245c5010d5623b456685991826445455f895e88fb27b407885a688d721241b884298be230ba20ec019095a12cc206c55f1af2047a203d07508510ff62808848876b12d43558b23076a000c20d43db888a410a1d9c4e30032157442b8419092a12fc262843b20c21bdc3e882b90fca11f42cf91210b2236c21cbc55703710da60d188b90a020d8630f870c808b15b4022871282cf1aac3ff82a102ce2dc218fc117063d0d4e310856d13310c7e0118e38862f04543604309885a3ab2182c60f0aed0c060118e84852f40343258f9084cf0dfc3b0424d88e6256c5904249881a3ec211dce710c8e3aea10cc83d18d907ae2f981de83b7190c760411da146256c3ba403380661942071c53f126d025603985af20ea17942c485011a8e12cc1f381df07d202ca046ca231e35016618f8f3480ab43141a940338066359c12c8033811a00cc010889300aa016404a8991023a076c07182b10ef61c9c36684e30f82072467440e383b6224c019808d00aa016404a811d1322107435b81eb13360ff41ea80e300e22d941ed921083d7163c4c881c91fa233a48b08fde83b701640468fc0823b264420e80730b5e17942c488750c7e136424a83a9130e14543bd8fc101471e147f2409580b23bb402c913680b748c4771405980aa224c019802100b2046408b918d1322016c158877b1d5a138c04a8acf0392235204ac059022e044c4498119231a016c756808d006600841588deb1d1e3984194862a80b704648c680331322015402d899b07fa0f54071807116ca1baa02dc05b1126025408c918d0066264408b808d0146138c56981c904323ac40ed8cac814701c45b28113022e490c8d08d9880b7025402c88930232463401989910226045c02a808d00b6266c1fe83d50146038a02dc119231a264408981170146016c27181170042272c83587f506ca26a42be84950b3e424482d85650016150c2118b21087629ac38f822b03ee39841428ca8814701c45b28d8e812b224c02c8119231a00cc4c88113022e01540468e87012a266c1fe83d50146038e79b82eb06160c12051c07116ca364a04ac9910c9e00b4107809501463e5c812811d19f1028e2e88141039102560388b651c01016e3d587b880b30154449808d0066008404a836900b6046408b81130ef607ac31f8e1b1dfe00cc0108893083a1dec02c863f0b9a3c2c05190b9065207ec1428c9e81471f2c411826701c6125405141eb8ef6381c6d781cf8bca19e42c440e38f961f5c005841d0c46110451082670846101c034849509b215142458147029205ac0f585d9076619cc34d86ad062e18c4235881a812b015444980330042016c0718119022e044c04a8d99001646ac78840958b9a193c010802d041e073c00591ab1c3602541428cc4839f1734327802d041e362c04a828519390476142809481c700cc03a8b650a12225a02dc08d0c7600ca02ac05500b63fb204ac95d0d5e02543cc879708820efc848854103f607dc1b0823a80b7038c046805500660084449805b023a073c453874321b21f9c710824919ce26448a242498042129c4358a4b1472101420480ef02463f4421d8dd1049a475a0e7c1a51ef104760108f751f6a138c08e8ce31322146202dc0e3011a0154449803300b6073c12480210c8e17341438675005a083c14b830907fa0ae45418797212207ec0fb836106020cac00591ab21fd0c0625390db0602132a184c5cd072e33a214bc07b00e619ea124cf810b9a3354253828d0f02452c40841cf8b9a3dd41cb8ce280b717344fb824900420a5c14386d719da129c3ac8fdf049a266c1fe82b907aa0bac86d830b061210ec320805f00b6002c0e742979efe335445f828d094e14e485c825b03f61b1c7c042499eea1cfc7dd40e3811a01544498033004210741248fb9235a33ac14b8fd3171a138c3c28fdd049a254c08180e2852f00848d6807510ca2d943a98ee4849300cc01084df12a62774124824d052d137e019808d00aa224c2ac8021235a137c20e86b7115a3f6a26fcfb519c61b643f087e721221fc4115895309bd156601091ad083a01d44328b65227d0d8e3218ff280ab224c04680330042156402a83630d46046408b918d13222ad475284e31cd21d6c65746a386c6045c0d28eac8ba313b475343638d4601540108119022e46344c8903b09c632a408e8e6080ab008402a85d106c6046408991ad231a01c45538b651c1237e48b08c9886c700842e88119022e044c8d6918d00e22a9c5b28d9909da267c3be87f50392447464a843b104a37dc253824d06c5))) (q (ReplayFast.packedGroup 6 0x14c0de8059085210b62b2805906ca416c2128f2e885305248c691210b92167c2f980e9057210768468f1909ee3c820dec0190aba106403b9093004610ec04c8149231a10742b281bd0765107600c855d031e106403b880d212613140dc8053004625444c48857092a02640a4918d224217242cf85f301d20ae40de908d06ca1a8c826859103fb45a410b41bd82321c9a0c7c077101a424c0a4855d004610b430a860f0c3215dc89841498aba00645cc806f20ea29d41e3818b0ae602461f881b9037a0dd40a44077813202440fe80190aba106442b84b5097e2ebc011820f00560f1c03b841d032611cc0a2858d031e448220ec857096a15745d7820f004600ac1e380770032106421d84bf098a0edc20685ab0a8615940a083b3885e0d920fec0190aba024420c843b10ae12d45d784c50ca202640118951131206042d585430aca07f41b287f520b6424421287970e9e29248e441fd812200642ae8419098a26244a88857096a194404c80230e4e0ecc27f8ade8303157400c807703fa06e2048c09903021074048860f0c3210a426088568853083c2ae8023003200ac0b983c700ee063c2bb8542812310740c081850132157400c820f03260514214802300560f1c04888568853157400c8193028a008c107842900560f1a214c0770362134c42b441d8132060455a818506ca416c20e80230aca157400c8419087610a220ec65110ae448424a859f06ca416c826908d083910b618b802310ae105603f8b2709a50c5e42b8871224107f602383c68303061404c818103fa12b442b430982321b020fed0751732157400c81931386051c0dc83f7138a01a425b8a508327008c40b876c830341d40c286510132008c0c8857303020d9482d81931f2a07f480e41938aca157400c8425087610620c8c0190aba06443b6912108ca43220c8c461095a10520c2c20f02971db422f855d12a2467400c882f004600ac1e3814b02e6175c04884d282971db422f855d12a2467400c882f1732052c83a90c90372150c87d89bd07e240648474181862e08ea04cc651013215740118019030211dc0c2806d0672064c2628857097e106424a843b08e618342c6859b224244c40a2859f032217fc3ee827d04fe0ae445990ed0a5643b423d88ff18dd064e18483670e4a27445ee418b8aba00644e18c1d21f5061600c855d085a106421d8857092a06040118099076606141b2908d209a167c0c98543146e15947e68e751f8a252c7e541858046062c08b874f1d3e061474e43b38046222c1d98e831fee3f948f98ff8876710dc1a48655076634e46be91f31b051956324847721da2aac8f9903c886f36147638437068e0eca216c18101320064011830906ca41342168193146e3f3473a89b91f89064e6b281931ab910b601183091116062e1b2904d146e062c4e387ad0ca9062e6bd8a091a6d060600c842d0672060442b84b50f71060600c842d067201b404c867303160602339c06d00320ce4011867920ea19cc445868306ca0d9c1488725188a31348f98bf68d07313c4fa8735166e3fe2339c7610d0619cc3cc476186ce045c39290aa8ce71a0c08c8780885b00642ae842d0832215c25f84c50046101c04c820f0d46164427f8989023e00ac2c689cf226113fe8b484ff0f5a409a2c8cfd71fb23f448f98e7689ff00642ae8419087613fc5768aab0b220e8481a4591a04a40b41a5902e89ff45a400c855d083210ec27287cb224113962b284ff0b2110b604c8023080e083c0c58365085a00ac33989cf248110b6011840703160d94826905b083b008c351855d0032106c20c843b08c2119421284230aca13648959121023e17c430388d10d6e45a43ea4309977a09ce08b842c831714f418440998ca2062c20e82730aba254404c802304e61db421d87d106ca1594217d05b08531094445441d80321db422f855d233a20bc01182db083a44ac890840d0e1617c434c441d8b2215da139c55d0eda062c13986510aba25443dc418186ce1c940c04273a33a139420e418b8fae0edc13986510aba25440c5809981322b620c5c0230fae0edc139855d233a12543b6843b0fa20d942b2905b084a062a04cc649013210da1dbc76d08be1314206855d233a008c3558691224204c421442738046101c328855d12a21d843eb876d08be13142068023080e15744a88019041e10bc01583b70bf609cc1e347d78046101c2ae919d0eda117c4a88019105e083c0d347d18aba467424a91b08f9716ac92047b9a06a31b47ed919f2065069e011802b034e01fc26987b58aee44aa281c293049e3332259c02b2349107600c84b300ea322c233841d0a0643443d5d0fd03711a0e321876a8a07183428186828f33045c74c47978cd63392295c3670e4a2b6c62f44e5896e14ac27247819dfa389c78191f31e011dee31e8d2f00bd1dd673b8c4323823f6223dc64909c2108c839847a8ed71ff47f94761a0663f6c6bb8c6d0586478a0c0c18118851d7e08b83088eb70e1c0e5816901f91d3e9228fc48e7f045c6044725a172433c2d045fb834617ec45c46df8dbe1032383c0f10e0e418238fc71f1eed0b960358b808317408c80f8d7103163f3a0ddc2e5111206ea18cd079101a11ca0fed1dd217245b432382871afa48bc3d681fd0e9e0c6463f471f9a9628dc7bc440d80321032384c1171f85) (q (ReplayFast.packedGroup 6 0xe61af8f9d1a9e2d1c61b8cdb088603c41b385ed069e1cf427584dd0a92151c01d80390c1208d43b34141841e01440b980230d6e050400b818d079211f47bb8c411ab20604672447d8bda313a1e4cf7f1f9231246b08ced057a11f20c6c1410046005c6218fc309a63f520b9c141030a0f240c68023002e18840b987e71a9a11fc66c418d89c217b40c6836509062f321e4c023203e050463b84430bda138c1e48c86830b008c8188141002e139426981851f2513960c28c3689a706142f684ed1a9d0146011801700a102f605e9002885f1b647114143885e050a1bcc017066a0de410544c1977a3f6a1d8c3430d7a0bdc30a83b10b790b1e163806d094b09f42ec827888e7005c2394499802e083c239c07108e511ee22088a088e700ac0034293a0ba1894553427796160e3407e829304ed118600b8b3c81cf039c76b43f38c563dda153ce9f180e110c82040c981920742102c01707e60fc419b82a7040906460c88aee88bf06bc0328b191061116600b8337054e0832130cb3504c110de27187c0885f2c0448b41d183a2460c0a780cf0df110b620a8f76868f36dc1a38996885308dc38343d581e2046443e8ef507aa21e2212c0231d2d107611b8035220d105608c8ed0881b008c24643e1831e31221dbc6ab04aa47d431c43b38c92269a18ccfc31ab6339c6218b4b1fa9040e08186b7139622b490443179a9638847be43059ef23f5432f817285cb2b3425488ec8193032446c814f0df2093c278810a85c7005c52d42cf9f2e30dc2748d4e83b30de413041d7939232120e8cb49029e1be437e87ba837b32947338a391cd1069e08c8eee83270ae417182cf214a03f411584968323013c00b82e3059e1cac24c418f8c9605ca0c6c64b0eb9061652d8367029635d20c0c0f1057a1164273858682e70d9c0a5c729219e290204ec22b2161016637f8f7880a300ac8d5404d842a084c1a282b907c1011e2ae804d00a2011c406805900ef157c0b687c880b30144023880d0aba013446b8857096e21dc298801900ee0c642c6805880ef013400c88570aba0144023880d00a605b40a2884f041208ac19b83350c4e035c1078355096e216455a88770a62131c859863503b21abc28e8aa107c1011e026885700a212dc3138859156a157443b85310046006404e804700ee3e54377811914b63502023c55d10fe157c023819280ef013442b8051096e189c42c8ab50aba21dc21d84950032052c03b409d809a014442c818480ef2ad4711920302321bfa029c85700320834427908e80a301342ae88770876215c29884950046014404e805300ee05cc239858d2242167c0c0908d0e4e062e08b8ace830306041b2904d0c8106062cc8727049208648b4811703a23a8a0b9c04d10ae157443b853100a2014c00c882f0baa02740b981bd2256008c52f41738aba21dc42b8531003205e420681d50b560b948ae8543079e180407440538046222c026825110ae157443b85310032014419980532126007c252814500ae0824395820f06aa027406b84c51312076433486af0a3a0f8415c814104fe10ec24a814902970d94846905b0b3e1dcc2124149902a0d943cd905b04d610947cf856d1cc902762ae887710ae008c00c806d05ae0c1c03b831700fe26ea028c04d0aba21dc42b8531004600641078051013a11cc0c986130b1a05140dc9121005614ea04ec04d00a2083c04e814b003220bc027855d10ee215c2988023098a0edc206851d05d205240c081d7005605cc1aa818d07c1060600c87aa829320fc3958d7f0411027600c882f0aba013443b88570a62014403b820f14a6069a04cd0170c8a4072048c119188501de2ae8019173241d40484051809a157443b843b10ae14c4011801900a2014c262898900ee06042d585430aca02641b2905b084a027452d89b70ddd02768e3871e81331c9c1248adf02820d24272407796be417402b81b880a7008c20a831680a3008c02685d10aba21dc21d88570d8a150431d8191142e1a442b28517076501362ae8023003201dc0a48053009a42f40c5818907e22204028805910ae130420c858d08e501662ae80230eda215c89884c114e1014602980770292157402690bd03160fc4440818901322ebc55a802300321db4417919d087605cc04e8051085a014c03b81490aba013485e818b07e2220404c8baf156a06248ce8019105e05cc04e80510eda117c08f91210b9217cc07482b92242167c2ae919d092a10748c640518eda117c00c882f023e10ec01180590aca01442fc80e905720d94852905b209a08c4212915b042d01660a491210b9217cc07482b906ca1f4482681fd0ee901360298077029202642ae80230032063c02c8305098a215c25f8419092a10a4239858d2242167c1b2904d211a0132214c019085210320c7c05300ee052404c855d004600640c7830510ae12fc20c8817028e0c8c21787f5212207e4119823117b910be393824917520862182c053031e01dc0a4855d0046006418b84190b1a0c1423943178eda215c2988316831f014c03b809900321db4417845f031e131408f8429837a01ac8a781d50b562e041f5818a837b157400c80918372024487e418f8eda117c2ae919d003220bc03b8149004601fc2bb831680a701dc0a480990aba008c00c9093101a063c2628857083206e424a843b1312) (ReplayFast.packedGroup 6 0x110c08c840502de388a028c01700a2116422f804f035e245c011873f1116188486c84430a7e10142af849506fa43f4388885f0c79014600b803502f2013c01183650c42045c82d90d900a21cfc4458099802e045c31090d901320d9482d84430bda26b41a7840509b215942a284950a860aa443681e10ce209fc39581d301d20ae49038149093a329204cc099080a110c6044099955a3ab2028c0230b5e17942c488b109b2211c24a8557080a150c21d85651226109c31e8e631d3608ac8e94035806a09d4149827500a200d454e820f0132189c17180170b1e09dc58583ed09822d7c46481d907a622e205ec3631fd9026602880350046005c0238099179e355c6ac8a290c42189c86c8c7f0892170c6af90bf1ab50266107827500a200d40118017008e0b8c05e812b062a02647d98c3f1f6a3edc27181be8133011c02880350046189c04c40bd85c601440238fc100a200d43138023002e011c05e829d16be083411583430d561adc18c89cb16b2080205ec02301333f3c31090d90132138c04ecc431fa6112467340998132272c2f688ad178902667da8fc30bda310a028c03504ea0a4c04c827500a2011c5274099841e09d40288035002e011c171809d02560c5405e80470046069c0238098813b09d41718051006a005c0238503013a02f414e820d06861aac0479002813b011c01181a7008e189c54e80fd013a041c35581370355041e02386210fce0464779842f1979027601182ef153a03f402381072006138c62d901119ea0d241ea409986ce0d9439e90cf20b6046477884cf181d014601a8051052600d404e8099041e014400b812b05c6063418a8922831b0144011891d041e188486c805112d6189c18a818d0a25026601a827501320a4e2868378813309d4107809d006a008c00b812b059e189c17183150232306c1498098862b189c00b829d16be0d0c18a81d8859f09d404e803500460b3c1b3873d0c4e046477d8c1109d232fa167c09d04ea008c171836520b6046447d82ce85c7083c00b8035004612ca13ac20f006a008c239423980e2008c2b1409d806a2a74023804f0a0603f404e805105c608e43138aed04ea248a171c023123a011c31090d905c6189c08c8a2f1c46170c63d42e380ea47643e7409d809e00d454e8017013a0324171840c84eb0a74355827503550b8e00b8a9d009e0324313823905c60bce08c8c1a85c70464149ce23198a08d627182348473008c23040c9804601c482e82930c4a158a04ec035013a0144206409d80a2013c54e801706ce0d9431090cf20b60324585823905c602746dc822b02322d7c71181a5182908e63d490cf002e01d42a991d906fe02741a48db9113e0c82064d05b219e08e406482e388860464167d0611c4508e6867807523b2032652c8ac5013b046460c40518046126201ac035008e3f0401a8047041e027406490d300a240aa073c349091223f48cd40c9806a03240238b6881930b8c04ec035008e488a01ac03500463f3c064809d006a039c6b341d78d423592073c11b1fca313c7fb8ff90f1e1072064c09d006a008c0238f771866352c7bd8f81095608dc225872702c6074466a8f830d1e13a204ec03500463f3c01a8d6701ce013c01a82bd03ae113c0b182630192313c04e8cf283af0b8c073c04f006a008c7bb8c331a96110c073872702c6098c0648cd501e20b9411590b100760ae439b81a30f9a1dc2073cd4b00463ddc221804f002e0d9c2f6873d219e136427184ed15363de47bf822b0856082424b82e500d2442a01ac0e7006a046477f8f0b1836412478640e7806a039c0eb8017121e25e20ebc03501ce008c11c81d7082908e608c918a83af1a9417984431879039e01a802301ce1234027823903ae25e432582bd02321b046628c1b1e0e02760788443013a0b9211cc0170283046452d8d4281cf00d401180e7082a05040ebc1190d82032471141418c42061408c8e2300d24762073c035004610b402781410d4a0614073836e830b046460540e7809e110c078830901ce0b941158b5102320d2476c40e78232039a0a0c36706ca188439e905b21b2046469d8cb9181603c42248443047200ec76a8ed704560b9201cc023028100d601a803907c905ce2cc82191f4641241244039841e008c0154035841e00e4011801700a200d4393818102e61bbc1718d5d0cee31fa01ac20f00a200e40118047006a061432681d705c635bc5e9840b1901075e32682e306ce0d94310873d219e203c86c896b0b86320c0d68bb8831b170c0eb4185804605cc56f8935043211ec67084291f4505ce0118f9502e6063201ac0230236061480b8035022e0b3c49a8219083a409a167c36706ca0b8c867905b101e35cc21a8bd4806b353c61b8cdb059e3e5c39d8737046e045c01a88210f9a10d201cc023041e00e40a0c02b07c900e61078051028200e43938023002e06041e484378dde3e521e4c3c905c6359a1e4c173186506063938f7905c6356a01cc02300722b7c7ca82e3136d00e60c08117007106060c08935043219342718ce1046b12744f94181830206341718bd8831b2f3421b8bbe830305cc22185ed09b2138c310920721b20ae42e181a303ad05ce22185ed0c42138c86c85c318f900e60278039126a086455a844304920d24172822b16a203c46814039823600e400b8a5b1aed))))) (q (q (q (ReplayFast.packedGroup 6 0x144313809d0e4e203400b836520b63fdc05188d90456095402c80c91aba11040eb40c9921e2bdc83040a3807a00d40288627013a1c9c31087e7101a039a04ec03500a2189c406803d0046005c0e88163086e00f401a80510c4e008c0e8816300d2203400b809d0192136405188390926123c2d490c90aae05ac0a280a711ba2142051c3670146296c2768f7e81471ca486785071a95014601e8017006a09440518339153a014407c41039342268c226405180464174312805102063f6a07cc03d2271028e01e9139007a028c39380352126008c00b8437006a424c051803d03021c9c128801701f204946a58c7f031e12746b08759076e3572092c6210fce243c38e8a2681f300f405187270c421f9c01a909301cf060400b831714b6359a051c03d00463f3c01a8251007a039c13181630bca16241db84d9092a028a073c035002e424c01e85e509b20274064c36520b61f6c7c18a5b1ac900a603985af00522e0204ec6ad1cbd00f601e86270192008c04e803d006a12340118a9d04a2005c19c8625022e19ac74a86f11a590326011809d007a2a7401a8251002e0ce4028848c813b00d401e8a9d04a2005c19c809d01924902027c16b009d02761b390cf002e045c04e8b5f045636e4763409d8c421f9c00b8117013a0ce47568aad144e34e204eca9d002e0ce4128924100a342fc3128238807b242401e80510c9a247a028c0351212014484980170232045c1c080e71c5901460288908809f184c1cb403d90c2005c01a8333004600f422c81d102de013c1848140809f11640b7824a807b242401e8017006a0ccc02781171d6a110469c8ec7057a0d2408c86f716c238ba027c03504a2005c46e83b704fe013c045c117009900f600b8035066600f436b8051802e045c52d8d38809f045c52d840f1a6500f601a8251002e0ccc01e804f0dae188408b90d90379013e12a88dd15fe125c04591230ef612a45d0403d8a2e0d94310811721b2349c7358483037900d601a8017008e00f4027809d00a23f0204ec06d060e02f40ca84c080a3013c01e80350046011c393826302c6064438d85051fca125456384050f86413440788ab189d013e01e80471f8200f40118fcf009e005c01a803d00da0c1c31090d9026e189c028404f808e00f47e08023007a3f3c0a5803d013a11640c48701009e236407582ab066a08ac107836706ca188424490a50e7a416c86c87e7057203e48e98125188631244ac8260824b110c4c2840481f330cc72f844302a626b2027c09d0312052c01e8035024a313c1b2905b06ce1ca48678063002e17b422189ad09b20d3c2b285450a8603e4898860f0be2290478886990c0e013c0c9412582e63de204ec03d0296027400b83650c42211486c812518862f04095849d0b861d644e5843b083e31348c38c44824b00f40a5862121b206141b2905b06ce1ca404e8035002e17b422189ad09b20d3c20285650a8a12542a182a910da0784338827f04d60ae407483df0d3204941824185986633543968f78813b188486c8051813a313c221805082e730cc4908f7c82df16bc22f414b807a00d403781498c4204de8ec8c4e825704941f08c32824b188486c85ed088613842e18cec80a324842e18cea807b00d400b803d00a201b4183875f032a045c04c41078fe631ca04cc1db1d750146023809900a103f622b90d31f0d026601e8035004620dc04c80fd0432166412481730692049432685b281fb026408b806f009a141475a844100fa1e2c41088ab1811026636b8117159e3ab40c8804d95aa39c201ec0990046011c08b803d1d0a2fe47478e8907b63a4201ec03d0c4e188486c8017022e026401e803500da0c1c011804d0d9a3a5c5fd83c51955013600b811706ce433c011804d066a082c1158db9054d026602381171d2600f4313803d009e00d4011888b009b005c08b862121b201b4183804d013242ac2218405155a144a04cd1d92155013654e82c6807b011c026803d00460d9c1b28117219e416c4078e891cc23a145fc838f086a3a3201ec04d006a026403c806306ce0d94310811701fa1cf4867880f21b2103401e81191c4a2fbc8ec81ad1c4500f607e840d022e188401a809900c600f48ec8bf481fb083c0268099040a117c2d7803d00f2008c1b383650c42045c39e90cf101e436407e8e951d2e06b45fd40fd802e083c0268099040a117c01a80630e7e03e631090d906ce1cf40d784430a7e10142af849502ba279c055403d806a026403c804d016a008c01e836706ca188408b873d101e43647338e6317ea476c2238237237e286407c4099809a026410783670232045c8678e2517de160c3d14099806a008c03580fd1116005c1b38621022e041c39f809908860cd4105822b1665041e00b806b0b5e22c40a591d9180503f602680230afe188408b90d91cce398c5fa84470856170c01e404d808e0134028c1171d25013601a810703121164031805101ae013c0118017008e1034095873f06ce0d943108443219e416c86c834f135a10142a28565092a44c42a1860f0c1a17c42f986ed08da18dc31e88e30456013407e412b80a200d4083840d00c604aa083c051081a041c01a806f025710ac39f41078c4243641b38729219e005c08381191482388c90382b91836188486c84430bda24842e184d91982068c6614107830a) (q (ReplayFast.packedGroup 6 0x5ec27e8171023a09bc63081b7023a05c40bd826f039e31c40d1c2450345073e62d8c4f039e0bca0bdc171073e076a0b7c9d9056a05bc0bd408b8116098a064c4fd0191076e61e864b18ed0716882872b11c106de0b88219073e03820d1c8ed08e20b920b8cb171d862c5c3238171064a13f46188f6f1ed23b3402a80730bca16bc2c481491eca144426c84950f0a3db40c5c6ab210211a431b85950a8505f60058acd15f226fc12a82570b2a16744e14055801e12d4040805482e33d343258f7282a709145618161165a125c0a982b282c309145ba88ed08e212a209ec0350279056e139818b02e2056c43081130232045c0be918d00e20fd4100816103b60fd4038849508f2068c33786710d3607143808d07036e381a0e2c23305f9068e13f82a11a0e342c1a4879082c3045c0d1849502c20a8465b41a38c4604648c683f5022e05f40d182b905b20712100c119231a0fd4038815b022e05f424e81db83460ae416c81c3038b045c75a81b304fe2ae421d8405111e1f0c18d9056838715c457041b3a36e0d040b041a38232463408b817d00e209e413e827f070e071c75a817f8bf61c3445c417d806a391a0b8c113022e01420adc6490ff9053662d804717d901460288d9e8293140403985ad092504867d1864d204d007e16d85ff032a1414458801f0fbd03fe0118e4e81f73d9c4ae8f3e81ab0a340b840c380ea07d440184130d5102be2a78527097a1eec0a785cb015e070c07f80d48153068c8fe8694810b008c004c0091f9d018e7b185508013018c0f080090c421fd484880850152004407d80c32272034603481af0b5e21ca061c01100d209941998bf7022a225460640a983c2018c00480a901860a1c13f808500d20f2c0a784bd0f7601ec2f785890d6a016a054c08500d220340a44085810a33cc14289031acd021603780850a420522042c035010a030c14280a881871fd48488903090902a63fa90910c4243646778c8f06560f8c83e854d07261b2c1158a3319d1021689f85af1162076a004cfdb001246340a680c28013018c0f08009010a019405480c39ace018c0f080090fea42443108085002203ec4068c4e810b3f6c08d80c3010a33ca004c06303c21fd4848862121b2099401a820f01a204840048dd11fae00c41f1839313d241f41978fd3045610ec6218fd1159a2c5435b8fd505de0ba415f89648013018c0f0812100c607841b2904d0fea424440a879b0c42438c0be817f189e002438a82bd12064384494827f02b505fe8d489570fa505f603181e10fea203462791810f7e2a2a090c7f5212206cc09080c386ca413440a879b0c421f9c3a690e3057a240c27184cb20c2289c8708929167618741418281018616d42ef843f087a0eec1ae8a9515261ef2090c7f5212218843a18cf3024202120a6c4e302fd02a60d78011102a1e6c310874d057a240c870827f06fe02a458880ef0709040606581012132066207dc231088646443e940858fea424440a879b0c421f9c3a18285111a1f0424e8085010e2c740af896303f608b426d80fb02fa16e41cd814d03510486142849d010e04840fd40639f82018c023921680c7071401a8651046e45b412584b50b12011c01a81c500c6194411b916d049644b425a910100b60204100424b808e0f2a0e2c063046e092c01a8651049a0af40238265041e03440e282e905de1adc4b2424d857a240c0f990a4838b44044818285049a00540e28a371fa1093667388a319d1092e01a865122da3f4c4818a37002a451a11bc063008e1c52102c4b700d2114a056c56d20d202248668789087613644004063806a018c7df8f1d1f7a0d9c85c90cf0e5202b491e823120d239ca056c0351e3a099414283c102be258c6e68a15212630fa031c04700c629d40f08205002a02b2102c0470401078601a865080c7011c0f08063062620348c69237050a48bc02d8081092a18843a190671bb9018e0f080470402005402381e106ca081490b845d098e018c90886fb038a15640228e7c80c7018c023846f0df607542d58045033e214c1338e7a840b0d9c85c8365008e10cc1488a8b021e0f8c1198e7884030774118888d1099078601a80470599076e4268cc90211055e01a815683b30b248dc41d791ea38420e8c643207d073622081c90e32138c68d41bd893a1e142718d66825712b42e7812a835b192427085ec835748746e741a780ea0644284419382263fda0c8c5af0b12168c2f2418f89d615ba0c6c5a907f906260898fce830b16bc81485428307003418340ada16a15544378b99096e211c4209129020202b20c0d1f91ba1056e32688150fca0d943a484cb1352138c51380c101861254077818302b6450c70e4041a2b2010489241258f1a044c092411d839a04720b9c24f04120c4434341718942179a0b7c61902e1047600981d10df223640a7907908e903ce25a811d083603cc1a841538d66093c3b7414b8a9a24b20a0c10f1cd904de7c78f891cc22cdc61a412b8836106423284b8824b04646d440f986ee23b2073c01b00e62e642d7830d224e0cc42d3819c806b00d42be40c9803612d454c83b5169a093420d40a38a0a22c45778c2f0be23b2a04ec4b50bd101668b98448806b00d40238fc1006a045c028c0471d2500f60238e60806b00f401a80510c4e0274393880d0046005c21b803d006a) (ReplayFast.packedGroup 6 0x78453c80c523b23b947e080470ea503de01386dd005201d40f08a79018a476407b9007008e22da07bc0f5004e07841948ba902323c0a07ac0270dba00a403a81e114f203148ec90e30bca162426c84270aca06147e09009233e401a062c02303c2009c8118fcf17520ca481040919e0e190c782408b832a20e448a84b7002a042c2b5405d8efe1e2c4b182690425012e222834a80531d7c2604027804e022c260808b0ebe009e06280f502b61a04062802701ea056c025805d030605ec328808b01ee03e47e0816507ea05fc7f280910afa059c0be8169028e00a20bfcae108822daa0b2c0c501ea056c89c40f981f2031407a815b1acd03de0db80f582ca14b2062c0c502ca022c17340c582fe031401a817b0cea03e4328804b0c9e022c013818f04f20ae40118b5d16b6356c7e18fd101ee1e2c3c190e32122201c0d382330e6211040fb80f50386250c2bc85bb0c6213ac26e880b107608720c7c08b006a009c150827f02fe031407c86510096008c5ae8b5b1ab63f0c7e88ce7031e069e7da80472421063e56d882315c2438c3c8823308821cc40e389430c66108c2bc85bb09461b4c0ac818e82ff00d40bd804b004e05fc0d38091053e0eac8db4091961602420d3c27b04fa0a7c585417f811600d40bd805d04ae2b34476802707e206cc150814704fe34bc233843b018a19447da8ff700523744197854d172d031601a817b00ba012c0458027023246341fa80c501222c2c12b8acd11da34bc0d982a1022e051c08980291b25051e4318b22818b022c08b8ea3011600d432880c504fe45a43c840c5806a19440258027011608cc02e811702260314743817b023246341fa802304f20ae458580f70f0642440fc831b065237f40058169039e4052062c113008e47e2048c14704f90176045805d18860464045805d1886069c01a8651183631ac1a4809118c646146344091834e022c02e8c43018a009c01a865118d60d241fa8c6903660ca413f904b03f608ac3bc82e5209a0fac4eb817e80bb02440d3404b8096069c02e809182b6313a02ec04b0116009c03880912319012e025808b0db6009a025c1d9004e01c40f6817b231a01b403380050006056c0118cf31ace3f3c27182151f8206f40888fe51bba01740be843b00962c243cf4215808e44ea0ecc1d9004d07b6013803503b301c40b284391ebd069e61881658116009c0708165120e0a743d080c506b20b5456089dd056223247b880de82cb009c070808b154e0b540b281a700e2306c08c8c4e834f009c0458aa705aa03841b683ff0002062c04683dc831703841ff82d504fa199c32d8900811b090442e8223153e082a045c0270116023431380e0811b023472e808d05fd061e12181ed001a082c129836b05a60882083c2c500ea2b0414e8b290ace16dc05c8dad04820ec410340b9853a0be42de408b811a009c05c818d0a5a015e03a805707fe0b542a9866706c2022a05cc08d004e062c05c82cb020e090c01084d5001a07b48d58253030e1fec1c640b9811a062c0138075217e0a7400680171652159c0d383cf071a20641d582070b7a19b425780b9048a195a05bc07506d202dc12b846a816f0b6403a80b7053e07642b3414f89fa2b2c0a784bd0542140435a40e5801e20bc25c8080811b039404640e384561dea046c0e3011a0806100857c811b086410a8e831bba00d40bd8027031a01d407c8651143a13bc068808d1fc908560138075006a03e4328821902f6287408b8d9f1d6a06344f280d1011b023410a4219806a05ec27e888a842b03e40bd8047004e01d40c689e5036317942d7858909e60f9c0d884d68403011c0ddce93022e3f020bdc17b022a445c0bd418b82f60384192417b81c205ec7af80e10ba505ee3b580f90cf603e40b8802702f61944161818b004601d471785e50b5e21d47418ec71d8a1454194898716261e920c5c11700463f3c1d08ff882f7009c0bd864304723c120bdc02704723c1a0b8c2270b1d051e45c83d302fd03e6071802700da14842be40e5823615f2062c80518ed022e03a8b0c81131ecc103405d80160fdc0b480c480af0d64019404b80ae48a2014c00b1386051c12b80f8804f00a4013808b1366022436e804b041e00d40b8802900ba4624046c0730b5e062c288405d81121b74025820f006a05c41b88651005230ec6058c4f187201cc1a4832900ba122a044c023037600a402580350112142c56e817b1f62110411980e510d20ca41314089804606ec014804b006a08040468f951f463ec42208233011208ea100c1bb00520d7c02580350ca21fdc327867508ee008c1008ea1022e0fca100c67503b601cc4f541db888208cc510807d2172433c41090a103ee03dc10a87170c620d6c07a839905e20f0c28d8326839f08cc83b8b310a5d06ee014804b1f2206de023857c82e3028c35585a90bf61eec0dd40298052038e39f8c4e8053038c326804b00523ab40148163822e1c9a014c0350afa002c199811b004627942f2858901a200a426c849507d20fb41568171022e098c67981b302c505c602680511d4206cc3c28eb482c700d411e865081c7191c75d811702c5012e0b881b701c6145c0258033073e038c5818c3c81c705c407180e082f740dc3258fa281c706dc0b8817b09fa073c25a801b0836027454c800508a2185407141cf836e))) (q (ReplayFast.packedGroup 6 0x9c052415f804e057a101c0270e250806013848283eb009c3d641ed804e10ca0f5c027240d076e01391ba83b3009c29c41d7804e1a2a0e8c0270bc1073e01389e88393009c8c04135804e04d20e3c0270dc907160138a26819b009c06641c3804e23fa0dfc0270fdd06f601381c8836f009c3e041b3804e06fa0d3c027233506760138722832f009c3504195804e1d620c7c02713f1062e013825a830b009c3534183804e42320c0c02721dd05fe013836682fb009c2a5417b804e1fd20bcc027102905d6013875482e7009c3314171804e12020b7c0270cc105a6013868882cf009c1364163804e09aa0b0cf5b022e39620adc0270bd9055e25a85890d8a091a095c18d001e19e4095841682ab06740f581968297009c2444147804e4292090c0270711042e0b986870616080a07ec61901f31bb41c840f7804e0d4a07ac0270c41039e00b885d0e56071410440df804e45d2062c02706c902f687a803280ef031406f807701ce02f45e840e792422ffa06fc02700ee00d42fe80231ad22f4c24d89c91266143c846843b0a8a35bc2cf83910a8611c448940c580ee008c6ac8bcf1242355a03bc977018a037c03b80a281bf031423b801b0c9e028c42b855d02f241b2062c0330bfa011c05140bd92422da203bc55d00ed01ee013807a817301d40348c7c815b009c6898d19039a345a051c9750e29026669a81171ac5023e129816f0f41022612282c5053a23c424380518976081a025c5af00e641d444d886f01cd00ee22c845e8057052c013c04b004e00ec324802b00463da4051901e8097009c01d847700a1009e013803b159e00ec013847702c5009e0158027005303842964027807611dc0b88029053a1604025803b0056009c05191c519a608d46a4404b811200ec014804b0862023c07082c5120e0a748998c2d21060bdc1a1404b8112026401d84770052009c05180fd0992092439380e10096058409040a3807611dc01480e1058a051c483835915820ac406f89dc813300ec23b8029159e2aac74980e1028e241c61682b11ee22772044c02b0a5900ee011803a809b005c237403b93ca00ec026891f0e4d013601485691116009c02681170c0a3a4a026cfc10c0a009a01dc03b009a022401582e6811300a4070829d00760134044800300e208342918e2301320b140a388c905f605d204cc02901c2241c162803b009a12ec4ee810a811300a4070829d120e0b14560827904f60b442db80b9075636b48828088809b0264026405d90ba11ba026c075009a00ac01486b1022e028c6458f4e809b01d401580291c62241c0aa403b805600a401381f101c200ec7288e4b00ea03fc0898d891916393408c86051c3100ee01d804d00ba045c0f880e100563d3c051c02b004e0454764860500463d4202ec1f101c200ac28f404d83e2038401580290a3e01d4645403b83e20384358802b81ee00ac01d8047030203dc01d804702b6377201dc02b00ba056c393803b11e6013201dc03b00bb01340158ead0056045c02e807108a90136026802b0a7a03140f0802702b6028c53c90e321b23f0401384431065028e0ad805d80561c9a028c02315bd01360158ead0077056c741402b804e078407b802b00ea29e444991d900a2224c0158075004e078411880f70052045c01d804703ea13648668dda8077009c0f0802b00ea045c53c889323b23f02015c02303c203dc014802b0076013486c805d15ba37d46b88b770e36011c67b84951ffa0a1407a80bd05722bba02ec03b009a0784013857d04024764001807300de03e2026c02703c208c402e403b81ee372c056802306be00ac0f080f70052193c0268ea11a4e362c33a806f008e3a4c0ed80a31ccd00ae01180f7041e009c01680b50056055c750816706be362c8bb802703c203dc6c580471d26110c5738231194a03c45a990b100760f0c15d87390e6e1de43e187cd12c61f4c4a6840513da26b4145835b0af216ec25184eb0f79059e1078027005a008c05a802b03c203dc1ab8d9f22ee32da0abc20f004e00b401180b5005607840ab8117057a15f405e91771151055e07b9165015b008c08b8fcf03c2045c02380ad004e18148a84137806a3c8401a875081ef03dc08d815681ef044c07b40ad804e08c4014802d026e3a4c14b80ad1f1d03de0118029242a059c07b858f0186098a07bc0290046485401382311d063fe459b80ad01ed059e01382311f8242247fb40df8976037a0b2c2d30f6d051e16a88c8821704642c740f9804e08c42218977057a2cec8fd8b2e81eb009c0168732817b17ac01340998052041c07040919aae41847da402981ea00a404886dd00ae3d7c07a8029012213f436e80571ed202647668027005a06540898dbf0c0a101c07c4091813203d436e80290596024407080bd022628940eb410980ea0b544b7818b0aa6187c1c640998dba042401481150132015e0c68056821303d419240f99eca03d607a80f9008e473207cc0f5004e1b74014807503c229e406291d9223103d601386dd005201d40f08a79018a476407a90111f822ea4194900e81eb00a436e8027005a011c07a8daf03ae065404a40f5808e03d432181e1004e03e40848a5503a103e601486dd01ea0784013802d032a158408980271dda359c6798589092a234a07bcfe514aa40e207ac0f701ea009c36e802900ea) (q (ReplayFast.packedGroup 6 0x7740518089048a033c01183cb05aa010c49080fd01b2116a051c023024e010c093802908de077403880a3103e001c426801b08b612ac06d40a3824e00a42968001004a241c05183cb034a086422d41cf98ce31745ea8c6318ca314433e9064828739dc6218fd11fb203dc7e141278052189c29681270e0a00a2093c127000a14b4014801700420fa41f582d1039e040c0a141cf824e001429682d104f200a40ff8127000a14b4168827d079a088a093c029218201c401480170a5a087c1bc8a9d0e0a0e7c364814305a20f3409340fd815609143438b0501fa28ea0e5c6190dd902ae0558471160a0e420e0c0771abd06c66218fb5039e3742020ccd1002201020d7cd890022328a0b8c00b05b9059e123914c82cb00448c6415d90de022a09cccd11eae3d4402c8c2a803301d42908019047204e40d8413d80ea0634258885a8273182c30785ad093d04d61948174820f01d4235402f805e14b202bc8ef00ea13e413d402f81c2041c02b802f0fd604c44bb402f81c202d4098802e81570904055401980320f1c5cc83ef0aba41d42d481b9183a12e442b410b848a042a079c01b01e5040e08184a48263008c17a412d80321b7a061c0230185013e005804e820701c408140b187d602c205cc06f0171047e0ed8026823700d417340bb804e02ea086c1eb004d04265aa817a806f00d401b410591763002081c29904b9028672580271cbd01763cd817880a30a740b2867a805f00bc0828101004609043138075030e014402e801721822a742c2885f028500be02881050202008c017820b002e017603a812500f6016e02d8119138100be08181070c4e01d4162802f0142017436840a18142088a017c4bb005d040e03a90cb1032081a028c2c500ea022412281090206043424380510acd043612286390cce11c436841058c22180c1fd80b5080e11ba080d02b0a3103ee591886715f22b341bd8ae481a3000424b80d0801300d40048f1281670014012877702aa077c30580b281df3f146728fb31f862b1c06d40e9847e3332073cba319563a1406dc49d01bd0346000802504160bac1f5833c819f09145a28225153e19fa065cfcb1f9a04d47e240bf8e8205e2058c3e907ae2522055c4710c71027e00d85dd08dd018607a8e4b00463d4487180611b76157443b86531eb901860878e4a8087487490b404181c236ea01fc0271ef100ee73a8c411f9a0d340e44039804e3d4201bc13d1e2500460d780650022456401b85af01a220c40cc86e307a2043406e8848806f00448ac81af006e156c2ab8039007644940218831074e117c0088065035e456401b855b0aae00e401d80ab007e075408f853303a6036c06e80230dc6219c24a912504fe00942ae854505361a54387804102c2194411e8bd717d60ca40308f5108863d3a020c039035e00448ac80370ab6155c01d91250aba0194055829b0dc6125413f854500f20102021c53f006d01060bf90b9030a19444b181fb060648f201fc01100ca06bc8ac80370ab6155c01c803b015644943718b1103321c2c0748271079e043201dc065020100e60089159035e019401c803b0ca2010413f8043015600fc0e5832302e9010e01b8065007206bc2ad855d0082155c01d809f008602c415084cd0c1e032a058c0b1074e2c6a058c1af00ca20c40aa85ab07d20fb426182ae8087155c0d78065162206641d385ab025a130c07382950eb604e45b74041807619440328039019e00dc2ab855b0aba15140089159004606bc8428711046e02c402080ef008612540e584cd023e16ac4188199074a070419d845f06ee153c31e82b9017e051c0bc818504661f947ff8ffb038a35aa05fc2e70bfa02fc3a3874920de1f8c20481c51ec100ee01c81af002200ec02082088077033c01a82e700ca00e422c80370aae156c0089159004606bc13f829b0076092c2cf85ab023e041405588cd0a66046c588898d01f5046e1bf83d3079e1f641264039819e00e2073c3a714ee0e2a067c065006602f406780e705560fb431440cf8022019405e80370aba06bc26f80cb8a7e0f9a058d0850a6a1c4201bc037047608d201bc6270f92157c1ba815d0022456401181af00ca046c09890850e2208dc06580ef092a14d4588819922be0e941e9859f0b5616941f682df023e22040588c1d006a082401280cf05ce08ac34c8b1710aa1f8c39c80371ea230ac7a78b7d1eb100de08b8037044d04c63e4855f06ea00448ac827f0262009411d80350546074c588837f02f21e6c0b38b1682631f242af8375035e0194098803303fe0a8c1ec82df044504c601c87c9075a117c2d285ab0b3e09fc2af801122b2008c0d7806516ca203401f816b0156047c24a8131098614cc12583ed05be0abc01a82e702e21fa439480fb16220dfc1e98167049b1a5c1268f3e81f702ac24a85fd02e21fa439487570d2e03ec126874b1ee509364098f4684970e2c0aa42498a8a0612123d09102f5032e0d780650022421411b80cb016243ec1f68a68847b46647b2423b8f92157c1ba83e5110244241d2920a846f0194842803f13c508d60328881035e1f241f483a502a9089e0358bf30a423622042c5ab03aa4572013c027010900260138008839b009c0e64221804e132a02cc02700b10876013868c808b009c0224219804e28da10ac0270855084e01389a8814b) (ReplayFast.packedGroup 6 0x6403a85211ace001c02b801d008e006401d80951f7639f40498dbc812b03141df904d20b6001c02b801d008e006401d8b3f213e0b0c10e8fc10daa024c8a4406797ee0454606401980ae001c00c8047003a04ac02b80070032011c00e815d00ce001c0238035003a01d40bf8051022642e45bf8be5177607ec1da828d17cd0066051809500ae01d4003803b0156006403380c502fe014485c8bc318b22f446298329023207440fd8c0f04560a342f28c550402122c62b401980ae02540558019003a019c0bf8113217237a46f18c91065202dc0fd828d1bc9006604a80ab00ae01d40518095000e00ec06281171a56019c0e881011d1208ac2f280190402122c74640ab822e044c6c780111c3d028e02b809500ea014403a801f003a148400380472449025601d805713ca024e062905b0bca16242d784d9092a109c4d8818480af001c02b80c5209a3f6c8198135023209fc8c6807104f20ae40fe4067833a001a02bc137000d00ee01d80231d2a008c384803b80ae1a04003801d008e008c01d806700ea023420685e50b1216bc43a849501ea045c86c8301081215142a185f50a2a14849104067800e00d40118f1f000e00d418f403b800e00d401191df0076019c098840c80cf001c00e8075004614840339220811b001c033c23103a100ee00e806700ea148400380230075019e01181310f39015e00380350046063400f865100ae17942d784f3012a019c0468fc71f663f2c01880891b9e0044672408d8046044c08b808d00223642046c0230b12135c30987b480cf001c01a865100ea008c062904d02fe42e42d0818d0a22019c08b8a11084a02dc84080fb0a85019e00380350ca201d40118c41016e28447e240578046123433a802323964782017c1e1000d007600380350ca200bc06180070042019c051820f015e01d401a817f2172015c55885e50b1216bc0c883a9108e2ca406980dd15b609fc8d2816703ee00740468fe080af00bc0618021012609fc02b408d88d2038a02bc0071652015c15c84950242023484e834d1ded02360c280c50a9a41340468931018d02360888f08805f00bc04680230a120492051c11300410236017802103d20622017c08d005e001c01a865100ea00840bd80c50226424482685a10146024c05580ad247a33cc018880d188d02b6088828d1dc902ae7f48c4b051a2034677409382f6424404940a38042001c01a8651041e13ec13f809383f645340888b92811b00bc00380350ca201d428485e50b1216bc26c84f5092a05ec062817f212241bc82d904d15b6109c21185a10aca10ec2a1912b0a8a263c2ca84d708122bc4919402f800e00d43288021005e064c040c11302f6424452183ca805f001c01a807500421944089817b018a05fc848904d15b616846798fe50126313a010ce13004606ac0178021243e3732010c007006a19446ee8329026a045c13f80211652159c15c837f0f4a3672010c007006a19446ee80211c2204d413f817d0f4e001c08b8329010204648c68dff00e20d243e340818b9a3222010c0071bba045c0408021018a36545ed8d991b2620342708d0d0586075a044c17b21220a3425381d903f61b1c0c54081805e001c01a86510112020400382310046070c0bd82b92122258c0fc827f06522ca46e88dcd035a373a040c007006a1944003823103a23762017c007005e02045f480898112383a040c02f004605e43f28df10042380c00780810672125468d81c51bf6024c0564089818a413401a8651046236e46eb402f800e00d4328802f001e000c046402f805e0224051802d0672020424a80ab015b001c01a820f0a120bb406182b6815705e43f280ab178e0ecc68b40ab90963802051c007006a1944003817b018a424482680a317da08c4342895703f1028e036808d818a41340bd90910802001c2d0814c8113001c01080350ca205ec0629091209a022403690c30b422f92044c021004637bc68c82191bee019e284846e805f019c017800680cf347c03390c317da019c00380350ca20146003817b240a0312017c0231bea367c1d08e148043001c01a8651046605ec84881f903ea0c6c6ee4007811a022402880230042044c08c8127005214b401780071bc6369c6ef8de10562207c0c38de7237e2f8a003c08d004600840898119024e00a4296802f0036001c4748071024a388c10c8d0e811b01440118021022e044c093852d005e0004012804312ea364c10c8d8e8113049c014852d0112091404680a300022b0c24b820b01560cf2051c0290a5a014401081170226049c8418d8e80a301442968029048a097c04480230042045c0898127005e010c4ba8d93034a365a046c0290a5a049c16a80ce80a3008c01081130232049c014852d005e01441ac82d5014601c4158810300020232051c05b024a388c68784e30379014601180210226049c014852d005e02b401282d7140a028c2968029016a014416b80230042045c0898127005e010c6c981d303660412056c0290c4e008c0108113024e14b401780ad00b6028c03880bc815b036c0568ded1a2a139c6f840ad8802073405684ed1bf5074e0218d9309c2366206dc1bd1bda06dc64940a39bee37bc64b8be508c6380a047c5370d7500860108127005e4842010c127005214b4051802113f6003416b8243011d028e09380290a5a)))) (q (q (ReplayFast.packedGroup 6 0x19ea01dc07d00d6038442c801b000e420c1228ac300a22d14002820b054a034404e83350076215a03ec06b01c2216400d80070eca29cc03e82451586033c34386c51a7e215a03ec06b1126038442c801b004601c4033807d0aba215c26281bf083212fc33d8817010300948a781b880fb01ac44980e100e2019c23780e10036177403ac2190cf501c606480f280db007400c406b83c200740308f0e80cf008c00e814280bf443c050405b803a334202bc01d004d014600d800702a5013e5a28487057209fc0b140498486004c8274043843603b201ec0fd158500e600d8b990aba014c2b9816d037100860128a04803b008c08b801d006a27940108039243a03fc74a8011002e177412c803d004632ac742849d10ba005c0038e6300861ebc1228ac302161a1c13f91230d561d2c74d404380460e7c073403d803a00d408b803901fe008c4f2921d0022005c2ee82591956217442b855d092a21dc1cf90fd17f6051407881a1017e020a01dcd3f0d0d00e608b80211d5a00e44f286eb003a005c2ee825909c6045c01d803d037a06cc1cf8bf8807b279408b80390dd6004400e80170bba00ec12c803d0086138c0db8e88808732a40178cac807b217407a82130442438c2b2859f20c2150c21d855701f100ee00b85dd037e19ea01cc01d006300d4296402f837a138c33d402180422794003801d009601cc01a81170226008c02186b11b1e0e7c10a8bda8043045c4f285af003a005c003804b00e600d401185e50b12136424a80210aca171c2fa8ee10aee163401783910c7a09547268bf302b603fa017c0f521c6109c07f8e850c7e2e8c06f40218b1212542f285af002e004403980070a8615142ab8529130e067c0cc837f027e083413f8185034e398200ec119003a045c70b8119003a045c0038e1b01c2007408c852d1e1a0d240bf811f0392008465d401d90c2045c00e802f000e38ca017c01d000e00bc08b8031007a483a018c02f03a208c400e8007022e008c5fa920f21260044652809322a606dc732402f803a038408b80071c910076089811701c2007471881af02fe008685c872917060c740af401d80420af408b8d3901c2045c0358031005e0044023803917e2328471b8443042a037c24e801c8073045c0e88231181100be08b8113005e361a018c117022620348498c891b0e366c1428134805f178c0e84021805204340148117000e04841a48e6e803f001c0238dc8803b0b9c48f80268033001c01180391eed002e8a580078042007c00c86bf0042001c005801d005e138c00f80191d1e06dc08c81651965001e0038047006100be017801f013100be036802f0a4200c6010801f00321afa017c021005e007c00c808d1809007e00f802180323a0a00fc02f065200c40108007003e011c00c8e90806305ec848817d0f4e001c1a481fb02420464190827f057246341bf8402804300bc09a827f000e05ec84883290fa6007432c80f521b243c400f827904f6046415c837f231a1e9400e82b90022006400580211a6e424c603402181ea1f9c062874920b6138c11087f920c2071406081b70bb610f42da81e7154a15ba00fc02f0226196409a827f04f20ae400380c5209a2e9410b401d80463a8400cc019000e045c017800b08ee008c08a810f231a00840388047003a007c0db86b72126025200cc0070032045c017800b004604548c6807102ea031413f904d238a09e415c8217126205647e682131ac9007e010801119e50066003800b018a416c08b8023003e00641a681591f9a24fc7f84019800e002c08a918d021e007c0108011005e0c8c00c801d02f6045c01181c9029607cc01d803119e217347f840318ada00c201dcc4102e23392018c007005e0724062905b00463f3c003800b08ee00d4011893f0fb62edc84986b6803f001c062905b021e045c011801f00861bec54581210ada1f6c15c88c70149007e003802f001604548c68071003200740bf8adb00a2045c0118011003e0d340ac8fcd189a084c8498d64803f03148268323000e00d40a5821703e60ae413e8279082200c400f861b015100c60bd81ed02e233a200fc8b923fa1a4a00ec007022e00bc0118fbf1f660d340fa80451f6d0066003802f0046011c0878117006a012437d8dd9151615b48f980c503de2e42005c007006a194402b8075000e006400e818d0016011c00f803101ca0ed40bf80512172311c6258be114862f02018c007008e01d40bf805115b631146e98fe119d20154040401f800e011c437808a80170064062904d000e025c0058fbf126239ca005c05700ea0064028803b0126019c003805700ea006400e801f009e00ec04985f701ea01f421d8097024205fc85c805b04560d1c01880891516002c87f8839027a155c0b5814500be06d404d90ca812f001c01d8057003200740c6804f02fe42e402d822f045a031482d8075057208445948553082209fc30b86990d26136434d8427084615ec7e08093087a07ec1c683b90bee05ec41280c5108a06040b78173073a170404b8b670a4a3fd204bc39d0d862db404b8ff880b7001c0a382b90e5e2ca2027c01d00ae001c027810706d208ac15c8146809f006400e8057003e053c03a818d0a22001c01d817f00a22b6c6228fb70126013c02d408b840a022a00ec057003201d400e809580a2313a00ec057003a) (q (ReplayFast.packedGroup 6 0x9c7c2402180420d5201bc00f000e3df47ba803719a900b6016806d0097007c007803381c203f4243402d80da008600f800f01c2091407e80e9040e0dac343802103961aea010c687011e18f200fc893001e00b400f876b00a6015400e802100a600cc1cf80590073001c033804b007211ba02cc01b001e08640e040559ada0b0427683f880a7008402a869f004a003c01180e10036079444885dd218e016442b80530aba0cdc2d8901910ee150c2c58b1e80b3008402a809f01c1015601681ba804314b402b801f801e001c02d80f50fce007c328801b006a016403180551f56354c7a58fa70042224466f87931f3d01560038059003e194402d800f00c603d4871801b006a01ac7d28f451aa2224402a406b800e016400f865100b6018c7d681790dd205ec40380f521c6006c003869d006201c4316806b0dc213847ce8891013101c634e80070876111455b8495121609fc06c87a104562a1c61c406b91f21082031c0071f6203d4871800f000e018c7d289931cd1018e0038fad02f21ba40bd880709da1df42e2869d02d210ec3678ab70c5e1254115912f1215016e01680071f21007e016805900d6007a02acf9913e239a200fc00700aa05842cb80070282007a02ac00700c6016c29680071aaa347402a84ed0f0d018e7c68f470466011c0848dc680b7003c003805b1f163cf4119817b02a242443f88cd680b7003c003805b00e201d47a280d505ce29d403140758466011c0078007021205ec8898dc480e3333c11980470212323202dc80d003a003c003805b1e8a018e0a88c2880b7001c03e4059800e00747bd402d803a01640168e79021e374c0088cfa80b300b402c8d06805b018c02c8401001e001c0118441005a05ec0bc88070f36016c070839f026622ec0ca849500e201d403b865d0d3a33b467e818f0b12330a03bc0070c5a01dc2c48b8b01ae277a03bcd010dc233fa03ac6b9062203a2038ccdd177e336c3be80b90429016e003807100b600d48e8865080e3007466a4049803a329a016c063005a194445d80e1009201d41734049846627840bd402d80c601c42208049005a01ec0f1807680f701c4024801d00f601d4031800700461adc7bc8d5b05820c3a03dc0751d4e03dc817404980c601c4220801d0092078c3b18d608093018c03d80710802003c00380230092020403a8c3717aa0b040e7408180ea319a03dc071006a11042fe81e3023601d6034807a80e300d4010880d003a392c61580f71eb9018e007806300b201c403a800f003a33ac7f380211abe13b40de4075806a01d2038c00f01c22e14007800700ae00a2031c01d1fb9016602c80e100b20074022800b001e3f747728fe700c601cc1cf8215188d018e2008b8d1b563f4a02cc045003a003c7ab801d008a003c00380271ef9011601b8289094e018c00591dd034e07640c587450e5215242a686f3010e24140d483bd00e21da201bc0630016001c022859f0102016404480370b5e020a01bc03705cd0206253818280b3038402284a70016001c0ca805901021bd40978c368107001c76d40458106150c2b284a7032a018c003801d00823e0c7bd9051008a02246198f3b0dea3c4a041c4a70491018e0318007003a3e02040c0071f2e16bc7694063894e0a2403180bf010d018e0ec84a700160204332882910564364394840514ae10fc1ca806281030e8c14484a7010a280c0408083038d02161d184a70e821f1404240818746129c0408085880a020e21f8063824616fc0314081874616fc25390d910860654094883b051e048c0d440718f6200741c1400b801601c4253828901ea1b9c0d34075801e2e12038c01d02ee003c2fb4055801e001c7d44041800e007472f4029803a3df2007c01d0d020074014800700460024296913701c2003c010867b00260aac29180eb023a01541cf80f521c6010403280111565010660691a91c45003e0708041001e008c07a90e300e23b9c77581a3067d01c607a90d900aa0384020839f00e2312467684430b86024c7ea407181c20e7c0d1859300e1010e4d580b1008501c607a90e300aa03841cf867b0126019c8d4802f18890106070839f189e0154020815b118a138433d8fdb00df01bc10a405f83623f5a02ac00f1f81010600380551ef2010426c85e522a1010600380291e26008c0048f3b001e01047ba4055800e003c7ba80290046002479d8f130082001c0148f130046002479d84d909c2138c7bf867b0e4213441708f81048a0d1434c8f831ef61c0c066404182b606f461986f51ef500a600e800f000e00a40138f751f023e0c0208f7b046611040cb4041803a00a401380071f0607c40708045014100a60f880288077001c020805e801f01c4296805700ea011c01d800f00aa001c00e803f1b8208646a583131a4900ee00e808100e200ec0f88007003201f40ab8f3b0bfa0b9c0bf81bf043242e400a80ba810301c401d800700ea007403e8c2b1e76055c17388cf1eaa001c03880a100763cec0f8817f022a1ca408786b11d920104262812d02be0dfc042407d808e009c6e08c331f0208c4084407580da01c601d806b83e2038201dc03b00d6431c070403b80d6224c070801b007601c4033807d004a01d203ec06b1126038401d807100ce01f400d82190cf6453c237407d90b2006c2ae84c510ba06fc20c90fd0102) (ReplayFast.packedGroup 5 0x1c0098313003a01f2009c893003a003e0048003006d002e00780070052002602b8005800214b2001c001001e001c4068005001200d408d801d014201847ab800309363d3a004c0790002003c0038009003a3cec7ab8f0f050e05840b3803a801300144068009003a00040078007007e00640138f7d186624847ba4009901a001c011801d00fa0022002c01d003e1c6c24a8939101a000400380a10032000c0138f7500de30ca001c00100323d746158f4f0ada4142000c89301c2000412280030026082c002801113c9000e00181bb00020384028801e8007000c221801d001633c410180488017110c200800f008a002c77280df01262e32006c00f000e33540228f7c8007038400086f5003a003c5e08045188d000607080011232007c007800305c2009440e4003803a008c7e780e1003a000c033800d189a3f8c0d984d90bca4522006c0f5001a438c00e80231cf2311447380390955003600e80f51d06438c00e802311ce00e45634003801e03d4871802308ee01645d5809120c2249406f400181c20034000801701c20034000800f0006004c00d801f0922221426b86130046124c28087b4802f16bc02680e08003038400980010006007c00b872105c2010a00bc0e1002e004c00d8023003a03bc017805e800b11bc00e802d003e03841cf80230066050c54f84d106460014015833d07d20ebc1d2815500ca00bc1968020805f003c0118fc101de00bc6ae81a51fb900ae00e802d003e03841cf80230066050c54f84d106e600f4111827f0572221c0bf80590e522d0c0154005806600b400f8a9f09a203845c3800f000e2914025833d07d61ecc01e915f0166001405381548097007c268800f00460fa41d783a502aa0014032822900fe26347658b39033500f629180010f6500ce00f8a9f09a20384237858900e605242d783e702760ebc44c8523067900ae00380231ef63ddc6e08f7500563e02016c0e1153e007402e804f00a9008600e802302860164065401f80a6008400f802d133614b2016c03300a600b400e800f00b600f40258f571eb20b9c27080630ca20a1c0ad8f4f0aea05840b38dba80c700b400e8053001e016c01e804b05ce3d5c03089211e9d012e010804a80b7014c010801f003a003c0038c2b01c22d1457a8487004a3cb45fb811503ba0044606403d80a600b400e800f004600f402d813900d2085202dc02d0042007c0708af5000a085201ec03300a6008400f801d007a3d3c7dd80e102f22bd4243879b004a09fc4ae8d56807b007c007805b01c2006c01e405b80a614b2019c0530042007c00e800f000e00cc79d4055800e3e12029c01d000e))) (q (ReplayFast.packedGroup 2 0x388436c8f7519aa005410c400f80120104003800f003a00243ca400f80160004146801d0012001c66a80410022276a001c0070006002400e8d4a8003194400080308007003c0048005006a002c0018007198e008c78b80451e2a011c6d9400f8026224c0048005000e0074767800f0222011c6e04013800a) (q (ReplayFast.packedGroup 1 0x59c6e04003800a0004007889302fe42e44b1800700120074619801f000608147ba804101261e52001c00300120014449800b000e05e43f2801d007e) (ReplayFast.packedGroup 0 0x3c004800511260004003801d000600347ba80471f02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39374 : (runProg 6 (evenMask 217) (s39374,get4 s39374 0) p39374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have good : Claims4 f s39374 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7744,(R u65 Z19 65)⟩,⟨Z921,Z5767,Z921,Z921⟩,⟨Z1712,(R Z6774 u75 75),Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R (R Z7271 u61 61) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z267,Z4846,Z267,Z267⟩,⟨Z1096,(R Z6024 u123 123),Z1096,Z1096⟩,⟨(R (R Z1896 u5 5) u33 33),Z6892,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2797,(R (R (R Z7351 u75 75) u89 89) u123 123),Z2797,Z2797⟩⟩,⟨⟨Z383,Z5339,Z383,Z383⟩,⟨(R u32 Z1219 32),Z6312,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,(R Z7014 u123 123),Z2017,Z2017⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7480 u122 122),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u9 Z631 9),Z5548,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1483,(R (R Z6568 u61 61) u125 125),Z1483,Z1483⟩,⟨(R u48 Z2254 48),(R (R Z7169 u61 61) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3496,(R (R Z7640 u89 89) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R (R (R Z7795 u61 61) u122 122) u125 125),(R u65 Z117 65)⟩,⟨(R Z983 u81 81),Z5814,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6796,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7298 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z290,Z4993,Z290,Z290⟩,⟨Z1131,Z6088,Z1131,Z1131⟩,⟨Z1934,(R Z6918 u75 75),Z1934,Z1934⟩,⟨Z2861,(R (R (R Z7369 u61 61) u75 75) u125 125),Z2861,Z2861⟩⟩,⟨⟨(R u9 Z465 9),Z5394,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6392 u122 122),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R Z7053 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7514 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z671,Z5586,Z671,Z671⟩,⟨(R u32 Z1534 32),(R Z6664 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2317 u41 41),Z7189,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3528,(R (R Z7666 u61 61) u125 125),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,Z3847,Z173,Z173⟩,⟨Z1017,Z5859,Z1017,Z1017⟩,⟨Z1821,(R Z6830 u89 89),Z1821,Z1821⟩,⟨(R Z2680 u114 114),(R Z7316 u75 75),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5164,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1164,Z6152,Z1164,Z1164⟩,⟨Z1963,Z6941,Z1963,Z1963⟩,⟨Z2958,(R (R (R Z7394 u61 61) u75 75) u125 125),Z2958,Z2958⟩⟩,⟨⟨Z505,Z5461,Z505,Z505⟩,⟨(R (R Z1358 u89 89) u122 122),(R Z6449 u89 89),(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u121 (R u105 Z2121 105) 121),Z7073,(R u121 (R u105 Z2121 105) 121),(R u121 (R u105 Z2121 105) 121)⟩,⟨Z3375,Z7570,Z3375,Z3375⟩⟩,⟨⟨Z724,Z5681,Z724,Z724⟩,⟨(R u32 Z1576 32),(R Z6720 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z7227 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3632,(R (R (R Z7696 u61 61) u89 89) u125 125),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z193,Z3876,Z193,Z193⟩,⟨Z1040,Z5956,Z1040,Z1040⟩,⟨Z1857,(R (R Z6855 u61 61) u125 125),Z1857,Z1857⟩,⟨(R Z2756 u50 50),(R Z7333 u75 75),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z346,Z5276,Z346,Z346⟩,⟨Z1193,(R Z6240 u75 75),Z1193,Z1193⟩,⟨Z1989,(R (R Z6981 u61 61) u125 125),Z1989,Z1989⟩,⟨Z3054,(R Z7436 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z580,Z5507,Z580,Z580⟩,⟨(R u32 Z1424 32),(R Z6512 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2180,(R Z7124 u89 89),Z2180,Z2180⟩,⟨Z3434,Z7588,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5715,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1624,(R Z6753 u89 89),Z1624,Z1624⟩,⟨(R u48 Z2406 48),Z7249,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3661,(R (R Z7720 u89 89) u122 122),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7761 u123 123),(R u65 Z62 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5783,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6778 u61 61) u75 75) u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7283,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z275,Z4873,Z275,Z275⟩,⟨Z1105,(R Z6040 u75 75),Z1105,Z1105⟩,⟨Z1906,(R Z6901 u75 75),Z1906,Z1906⟩,⟨(R Z2808 u51 51),(R Z7356 u75 75),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z403,Z5359,Z403,Z403⟩,⟨(R u96 Z1235 96),Z6332,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,(R (R (R Z7035 u61 61) u122 122) u125 125),Z2021,Z2021⟩,⟨Z3257,(R (R Z7486 u122 122) u123 123),Z3257,Z3257⟩⟩,⟨⟨Z647,Z5558,Z647,Z647⟩,⟨(R Z1513 u89 89),Z6588,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2266,(R Z7175 u75 75),Z2266,Z2266⟩,⟨Z3503,Z7646,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,Z7808,(R u65 Z130 65)⟩,⟨(R (R Z988 u81 81) u115 115),Z5827,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1796,Z6806,Z1796,Z1796⟩,⟨Z2647,(R Z7303 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z294,Z5026,Z294,Z294⟩,⟨Z1139,(R (R Z6100 u61 61) u125 125),Z1139,Z1139⟩,⟨Z1948,(R Z6922 u75 75),Z1948,Z1948⟩,⟨Z2866,(R (R Z7374 u75 75) u122 122),Z2866,Z2866⟩⟩,⟨⟨Z472,Z5416,Z472,Z472⟩,⟨Z1316,Z6402,Z1316,Z1316⟩,⟨(R u112 Z2058 112),(R (R Z7057 u75 75) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3328,(R (R (R Z7521 u61 61) u89 89) u125 125),Z3328,Z3328⟩⟩,⟨⟨Z694,Z5624,Z694,Z694⟩,⟨(R u96 Z1548 96),(R Z6680 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2332 105),Z7193,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3561,(R (R Z7681 u61 61) u125 125),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z177,Z3855,Z177,Z177⟩,⟨Z1023,Z5867,Z1023,Z1023⟩,⟨Z1839,(R Z6835 u89 89),Z1839,Z1839⟩,⟨(R u49 Z2693 49),(R Z7320 u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z330,Z5193,Z330,Z330⟩,⟨Z1178,(R (R Z6168 u61 61) u125 125),Z1178,Z1178⟩,⟨Z1969,(R Z6948 u89 89),Z1969,Z1969⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7412 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z510 u73 73),Z5476,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1375,Z6464,Z1375,Z1375⟩,⟨Z2153,(R (R Z7106 u61 61) u125 125),Z2153,Z2153⟩,⟨Z3384,(R Z7575 u122 122),Z3384,Z3384⟩⟩,⟨⟨Z741,Z5689,Z741,Z741⟩,⟨(R u32 Z1581 32),(R Z6732 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R Z7235 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3639,(R Z7701 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1046,Z5972,Z1046,Z1046⟩,⟨Z1864,(R Z6860 u122 122),Z1864,Z1864⟩,⟨Z2776,(R Z7338 u75 75),Z2776,Z2776⟩⟩,⟨⟨Z350,Z5309,Z350,Z350⟩,⟨Z1197,(R Z6248 u75 75),Z1197,Z1197⟩,⟨Z1994,(R Z6986 u89 89),Z1994,Z1994⟩,⟨Z3078,(R (R Z7441 u89 89) u122 122),Z3078,Z3078⟩⟩,⟨⟨Z605,Z5524,Z605,Z605⟩,⟨(R u32 Z1432 32),(R (R Z6524 u89 89) u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2206,Z7128,Z2206,Z2206⟩,⟨Z3451,(R (R Z7604 u61 61) u125 125),Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5747,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z6760,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z7254 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3670,(R (R Z7724 u89 89) u122 122),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3765,(R (R (R Z7768 u61 61) u123 123) u125 125),(R u65 Z66 65)⟩,⟨Z941,Z5787,Z941,Z941⟩,⟨Z1756,Z6784,Z1756,Z1756⟩,⟨(R u112 Z2475 112),(R (R Z7289 u61 61) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z282,Z4902,Z282,Z282⟩,⟨Z1121,Z6056,Z1121,Z1121⟩,⟨(R (R Z1922 u97 97) u117 117),Z6907,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7360 u75 75) u123 123),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5374,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1242 96),Z6352,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2026,(R Z7042 u89 89),Z2026,Z2026⟩,⟨Z3264,Z7491,Z3264,Z3264⟩⟩,⟨⟨Z654,Z5565,Z654,Z654⟩,⟨(R (R Z1517 u89 89) u125 125),Z6608,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨(R u112 Z2275 112),(R Z7179 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3512,(R (R Z7651 u61 61) u125 125),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z159,Z3823,(R (R Z7814 u61 61) u125 125),Z159⟩,⟨Z992,Z5836,Z992,Z992⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6817 u61 61) u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7307 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z298,Z5054,Z298,Z298⟩,⟨Z1144,Z6116,Z1144,Z1144⟩,⟨Z1954,(R Z6928 u75 75),Z1954,Z1954⟩,⟨Z2872,(R Z7384 u75 75),Z2872,Z2872⟩⟩,⟨⟨Z497,Z5427,Z497,Z497⟩,⟨Z1330,Z6416,Z1330,Z1330⟩,⟨(R u112 Z2067 112),(R Z7063 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3337,Z7540,Z3337,Z3337⟩⟩,⟨⟨Z704,Z5647,Z704,Z704⟩,⟨(R u96 Z1558 96),(R Z6696 u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u125 125),Z7202,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3589,(R (R (R Z7687 u61 61) u123 123) u125 125),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z1029,Z5872,Z1029,Z1029⟩,⟨Z1846,Z6840,Z1846,Z1846⟩,⟨Z2736,(R Z7324 u75 75),Z2736,Z2736⟩⟩,⟨⟨Z334,Z5225,Z334,Z334⟩,⟨Z1185,Z6196,Z1185,Z1185⟩,⟨Z1973,(R Z6960 u89 89),Z1973,Z1973⟩,⟨Z3006,Z7425,Z3006,Z3006⟩⟩,⟨⟨Z519,Z5480,Z519,Z519⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z6484 u122 122),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2159 u41 41),Z7113,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3392,(R Z7579 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z749,Z5696,Z749,Z749⟩,⟨(R u96 Z1601 96),Z6738,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z7240 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3645,(R Z7706 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4784,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1070,(R Z5988 u89 89),Z1070,Z1070⟩,⟨Z1868,(R (R Z6873 u61 61) u125 125),Z1868,Z1868⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z7342 u61 61) u75 75) u125 125),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z354,Z5324,Z354,Z354⟩,⟨(R u32 Z1203 32),(R Z6270 u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,(R (R Z6990 u89 89) u123 123),Z2004,Z2004⟩,⟨Z3175,Z7447,Z3175,Z3175⟩⟩,⟨⟨(R Z614 u75 75),Z5530,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1446 96),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,(R (R Z7144 u61 61) u125 125),Z2214,Z2214⟩,⟨Z3456,(R Z7627 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z883,Z5752,Z883,Z883⟩,⟨(R u96 Z1648 96),(R Z6765 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z7261,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3708,(R (R Z7728 u89 89) u123 123),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3773,Z7783,(R u65 Z70 65)⟩,⟨Z967,Z5801,Z967,Z967⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6791 u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7294 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z286,Z4940,Z286,Z286⟩,⟨Z1126,Z6064,Z1126,Z1126⟩,⟨Z1929,Z6912,Z1929,Z1929⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7365 u75 75),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5387,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1255,Z6372,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z7047,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7504,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z666 u73 73),Z5581,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1530 32),(R Z6624 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),(R Z7184 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3519,Z7662,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3830,(R (R (R Z7842 u61 61) u123 123) u125 125),(R (R Z163 u2 2) u3 3)⟩,⟨Z1005,Z5849,Z1005,Z1005⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6826 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7311 u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z309,Z5107,Z309,Z309⟩,⟨Z1148,Z6132,Z1148,Z1148⟩,⟨Z1958,Z6934,Z1958,Z1958⟩,⟨Z2888,(R (R Z7390 u75 75) u123 123),Z2888,Z2888⟩⟩,⟨⟨Z501,Z5440,Z501,Z501⟩,⟨(R Z1354 u89 89),Z6436,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2074 112),(R (R (R Z7067 u61 61) u75 75) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3352,(R (R Z7563 u61 61) u125 125),Z3352,Z3352⟩⟩,⟨⟨Z719,Z5668,Z719,Z719⟩,⟨Z1572,Z6713,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z7209,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3617,(R Z7692 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,⟨Z1036,Z5930,Z1036,Z1036⟩,⟨Z1852,(R Z6845 u122 122),Z1852,Z1852⟩,⟨Z2748,(R (R Z7329 u75 75) u122 122),Z2748,Z2748⟩⟩,⟨⟨Z342,Z5254,Z342,Z342⟩,⟨Z1189,Z6220,Z1189,Z1189⟩,⟨Z1977,Z6973,Z1977,Z1977⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7432 u123 123),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u9 Z528 9),Z5491,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),(R Z6500 u89 89),(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,⟨(R u105 Z2167 105),(R Z7119 u89 89),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3397,(R Z7584 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z770,Z5706,Z770,Z770⟩,⟨(R u96 Z1605 96),(R (R Z6747 u61 61) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R (R Z7245 u89 89) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3654,(R (R Z7710 u89 89) u123 123),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z247,Z4818,Z247,Z247⟩,⟨(R (R Z1091 u81 81) u117 117),Z6008,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1874,(R Z6885 u75 75),Z1874,Z1874⟩,⟨Z2790,(R (R Z7347 u75 75) u89 89),Z2790,Z2790⟩⟩,⟨⟨Z377,Z5332,Z377,Z377⟩,⟨(R u32 Z1212 32),(R (R Z6284 u75 75) u122 122),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z7010,Z2010,Z2010⟩,⟨(R Z3181 u61 61),(R (R Z7452 u61 61) u125 125),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z621,Z5539,Z621,Z621⟩,⟨(R u96 Z1456 96),Z6552,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z7159,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3489,(R Z7635 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5759,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),(R Z6769 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z7267,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3716,(R (R (R (R Z7732 u61 61) u89 89) u123 123) u125 125),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z7747 u61 61) u125 125),(R u65 Z20 65)⟩,⟨Z923,Z5773,Z923,Z923⟩,⟨Z1723,(R Z6775 u75 75),Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z7279,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4848,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1100,(R (R Z6028 u61 61) u125 125),Z1100,Z1100⟩,⟨(R (R Z1897 u5 5) u33 33),Z6895,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2801,(R (R (R (R Z7352 u61 61) u75 75) u89 89) u125 125),Z2801,Z2801⟩⟩,⟨⟨Z386,Z5353,Z386,Z386⟩,⟨(R u32 Z1221 32),Z6316,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,(R (R Z7015 u61 61) u125 125),Z2018,Z2018⟩,⟨Z3211,(R Z7481 u123 123),Z3211,Z3211⟩⟩,⟨⟨Z634,Z5550,Z634,Z634⟩,⟨(R Z1489 u61 61),Z6572,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2255 48),(R (R (R Z7171 u61 61) u122 122) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3498,(R (R Z7641 u89 89) u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R (R (R Z7796 u61 61) u123 123) u125 125),(R u65 Z118 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5815,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6798,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R Z7299 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z291,Z4998,Z291,Z291⟩,⟨Z1133,(R Z6092 u122 122),Z1133,Z1133⟩,⟨Z1937,(R Z6919 u75 75),Z1937,Z1937⟩,⟨Z2862,(R Z7371 u75 75),Z2862,Z2862⟩⟩,⟨⟨(R u9 Z466 9),Z5404,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1307,(R Z6396 u123 123),Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R Z7054 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3318,(R Z7516 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z676,Z5597,Z676,Z676⟩,⟨(R u32 Z1535 32),(R Z6668 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2326 105),Z7190,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3533,(R (R Z7677 u61 61) u125 125),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z174,Z3849,Z174,Z174⟩,⟨Z1018,Z5861,Z1018,Z1018⟩,⟨Z1822,(R Z6831 u89 89),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R (R Z7317 u75 75) u122 122),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5189,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1167,Z6156,Z1167,Z1167⟩,⟨Z1966,Z6942,Z1966,Z1966⟩,⟨Z2959,(R (R (R Z7395 u75 75) u122 122) u123 123),Z2959,Z2959⟩⟩,⟨⟨(R Z506 u73 73),Z5464,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1359 u122 122),Z6456,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R (R Z7081 u61 61) u125 125),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z3378,Z7572,Z3378,Z3378⟩⟩,⟨⟨Z735,Z5683,Z735,Z735⟩,⟨(R u32 Z1577 32),Z6721,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z7228,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3633,(R Z7697 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1041,Z5960,Z1041,Z1041⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,⟨(R Z2757 u50 50),(R Z7334 u75 75),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z347,Z5284,Z347,Z347⟩,⟨Z1194,(R Z6244 u75 75),Z1194,Z1194⟩,⟨Z1990,(R Z6982 u89 89),Z1990,Z1990⟩,⟨Z3066,(R Z7438 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z588,Z5508,Z588,Z588⟩,⟨(R u32 Z1425 32),(R Z6516 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u122 122),(R (R Z7125 u89 89) u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3436,Z7591,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5724,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z6754,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z7251,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3663,(R (R Z7721 u89 89) u123 123),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3762,(R (R Z7762 u61 61) u125 125),(R u65 Z63 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5784,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1749,Z6781,Z1749,Z1749⟩,⟨(R u112 Z2472 112),(R Z7284 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z276,Z4875,Z276,Z276⟩,⟨Z1112,Z6046,Z1112,Z1112⟩,⟨(R (R Z1918 u97 97) u117 117),Z6903,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2810 u51 51),(R Z7357 u75 75),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z404,Z5360,Z404,Z404⟩,⟨(R u96 Z1236 96),Z6336,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,(R (R (R Z7036 u61 61) u123 123) u125 125),Z2022,Z2022⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R (R Z7487 u61 61) u122 122) u125 125),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z648,Z5562,Z648,Z648⟩,⟨(R (R Z1514 u89 89) u125 125),(R Z6592 u122 122),(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u112 Z2269 112),(R Z7176 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3505,Z7647,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3817,(R (R Z7811 u61 61) u125 125),(R Z139 u75 75)⟩,⟨Z989,Z5832,Z989,Z989⟩,⟨Z1798,(R Z6807 u89 89),Z1798,Z1798⟩,⟨Z2648,(R (R Z7304 u75 75) u122 122),Z2648,Z2648⟩⟩,⟨⟨Z295,Z5028,Z295,Z295⟩,⟨Z1140,Z6104,Z1140,Z1140⟩,⟨Z1950,(R Z6923 u75 75),Z1950,Z1950⟩,⟨Z2867,(R (R Z7375 u75 75) u123 123),Z2867,Z2867⟩⟩,⟨⟨Z475,Z5417,Z475,Z475⟩,⟨Z1317,Z6404,Z1317,Z1317⟩,⟨(R u112 Z2061 112),(R Z7058 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3331,Z7525,Z3331,Z3331⟩⟩,⟨⟨Z695,Z5628,Z695,Z695⟩,⟨(R u96 Z1549 96),(R Z6684 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2334 105),Z7196,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3564,(R Z7683 u123 123),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨Z1024,Z5868,Z1024,Z1024⟩,⟨Z1843,(R (R Z6836 u89 89) u122 122),Z1843,Z1843⟩,⟨(R u49 Z2694 49),(R (R Z7321 u75 75) u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z331,Z5196,Z331,Z331⟩,⟨Z1180,(R Z6172 u75 75),Z1180,Z1180⟩,⟨Z1970,Z6951,Z1970,Z1970⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7421 u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z511,Z5477,Z511,Z511⟩,⟨Z1376,Z6472,Z1376,Z1376⟩,⟨Z2154,(R Z7107 u89 89),Z2154,Z2154⟩,⟨Z3385,(R Z7576 u123 123),Z3385,Z3385⟩⟩,⟨⟨Z742,Z5692,Z742,Z742⟩,⟨(R u32 Z1582 32),Z6733,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R (R Z7237 u61 61) u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3641,(R (R Z7702 u89 89) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5976,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1865,(R Z6861 u123 123),Z1865,Z1865⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7339 u75 75),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z351,Z5311,Z351,Z351⟩,⟨Z1198,(R (R Z6252 u75 75) u89 89),Z1198,Z1198⟩,⟨Z1995,(R Z6987 u89 89),Z1995,Z1995⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R Z7442 u89 89) u123 123),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z606,Z5525,Z606,Z606⟩,⟨(R u96 Z1440 96),(R (R Z6528 u89 89) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,Z7131,Z2208,Z2208⟩,⟨Z3452,(R (R Z7611 u61 61) u125 125),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5749,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),(R Z6761 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R (R Z7256 u61 61) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3672,(R (R Z7725 u89 89) u123 123),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3767,Z7770,(R u65 Z67 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5788,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6787,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R (R (R Z7291 u61 61) u122 122) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z283,Z4903,Z283,Z283⟩,⟨Z1122,(R Z6057 u89 89),Z1122,Z1122⟩,⟨(R (R Z1923 u97 97) u117 117),Z6908,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z7361 u61 61) u75 75) u125 125),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5376,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1244 96),Z6356,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,Z7043,Z2027,Z2027⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7501 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z659,Z5573,Z659,Z659⟩,⟨(R (R Z1518 u89 89) u125 125),Z6612,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨(R u112 Z2279 112),(R Z7180 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3514,Z7652,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z160,Z3827,(R (R (R Z7816 u61 61) u122 122) u125 125),Z160⟩,⟨Z993,Z5837,Z993,Z993⟩,⟨(R Z1813 u97 97),(R Z6818 u89 89),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7308 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z299,Z5055,Z299,Z299⟩,⟨Z1145,Z6120,Z1145,Z1145⟩,⟨Z1955,(R (R Z6929 u75 75) u122 122),Z1955,Z1955⟩,⟨Z2873,(R (R Z7386 u75 75) u123 123),Z2873,Z2873⟩⟩,⟨⟨Z498,Z5429,Z498,Z498⟩,⟨Z1333,Z6420,Z1333,Z1333⟩,⟨(R u112 Z2070 112),(R Z7064 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3339,(R Z7544 u123 123),Z3339,Z3339⟩⟩,⟨⟨Z706,Z5649,Z706,Z706⟩,⟨(R u96 Z1559 96),(R (R Z6700 u61 61) u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z7203,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3613,(R Z7688 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z185,Z3862,Z185,Z185⟩,⟨Z1030,Z5874,Z1030,Z1030⟩,⟨Z1847,Z6842,Z1847,Z1847⟩,⟨Z2742,(R Z7326 u75 75),Z2742,Z2742⟩⟩,⟨⟨Z335,Z5227,Z335,Z335⟩,⟨Z1186,Z6200,Z1186,Z1186⟩,⟨Z1974,(R (R Z6970 u61 61) u125 125),Z1974,Z1974⟩,⟨Z3009,Z7428,Z3009,Z3009⟩⟩,⟨⟨Z522,Z5484,Z522,Z522⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),(R Z6488 u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨Z2162,(R Z7116 u123 123),Z2162,Z2162⟩,⟨Z3393,(R Z7580 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z764,Z5697,Z764,Z764⟩,⟨(R u96 Z1602 96),Z6739,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z7242 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3647,(R Z7707 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4793,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1071,Z5992,Z1071,Z1071⟩,⟨Z1869,(R (R Z6877 u61 61) u125 125),Z1869,Z1869⟩,⟨(R Z2786 u114 114),(R (R Z7343 u75 75) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z366,Z5325,Z366,Z366⟩,⟨(R u32 Z1206 32),(R Z6272 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2006,(R (R (R Z6991 u61 61) u89 89) u125 125),Z2006,Z2006⟩,⟨Z3176,Z7448,Z3176,Z3176⟩⟩,⟨⟨(R Z616 u75 75),Z5531,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1450 96),Z6536,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2217 105),Z7146,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3458,(R (R Z7629 u61 61) u125 125),Z3458,Z3458⟩⟩,⟨⟨Z894,Z5753,Z894,Z894⟩,⟨(R u96 Z1649 96),(R Z6766 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z7262 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3710,(R (R (R Z7729 u61 61) u89 89) u125 125),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3774,(R (R Z7786 u61 61) u125 125),(R u65 Z71 65)⟩,⟨Z968,Z5810,Z968,Z968⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6792 u61 61) u125 125),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2482 112),(R Z7295 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z287,Z4963,Z287,Z287⟩,⟨Z1127,Z6068,Z1127,Z1127⟩,⟨Z1930,(R Z6914 u122 122),Z1930,Z1930⟩,⟨Z2840,(R Z7366 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z459,Z5389,Z459,Z459⟩,⟨(R u9 Z1257 9),Z6380,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2038 48),Z7049,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7511 u61 61) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z667 u73 73),Z5582,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1531 32),(R (R Z6628 u61 61) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R (R Z7185 u75 75) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3521,Z7663,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3831,(R (R Z7845 u61 61) u125 125),(R (R Z164 u2 2) u3 3)⟩,⟨Z1014,Z5851,Z1014,Z1014⟩,⟨Z1818,(R Z6827 u123 123),Z1818,Z1818⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7312 u75 75),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z310,Z5137,Z310,Z310⟩,⟨Z1154,Z6136,Z1154,Z1154⟩,⟨Z1959,(R Z6935 u89 89),Z1959,Z1959⟩,⟨Z2890,(R (R (R Z7391 u61 61) u75 75) u125 125),Z2890,Z2890⟩⟩,⟨⟨Z502,Z5441,Z502,Z502⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z6440 u122 122),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2076 112),Z7070,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3357,(R Z7567 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z720,Z5669,Z720,Z720⟩,⟨(R u32 Z1573 32),Z6714,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z7216 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3618,(R Z7693 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,⟨Z1037,Z5934,Z1037,Z1037⟩,⟨Z1853,(R (R Z6847 u61 61) u125 125),Z1853,Z1853⟩,⟨Z2749,(R (R Z7330 u75 75) u123 123),Z2749,Z2749⟩⟩,⟨⟨Z343,Z5255,Z343,Z343⟩,⟨Z1190,(R Z6224 u122 122),Z1190,Z1190⟩,⟨Z1978,Z6974,Z1978,Z1978⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7433 u61 61) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z5492,Z531,Z531⟩,⟨(R u32 Z1414 32),(R Z6501 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2169 105),(R Z7120 u89 89),(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3399,(R (R Z7585 u89 89) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R Z773 u75 75),Z5707,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1606 96),(R Z6748 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R (R Z7246 u89 89) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3656,(R (R (R Z7711 u61 61) u89 89) u125 125),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z261,Z4822,Z261,Z261⟩,⟨(R (R Z1093 u81 81) u117 117),Z6012,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1892 u33 33),Z6886,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2791,(R (R Z7348 u75 75) u89 89),Z2791,Z2791⟩⟩,⟨⟨Z378,Z5334,Z378,Z378⟩,⟨(R u32 Z1215 32),(R (R Z6288 u75 75) u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z7011,Z2014,Z2014⟩,⟨(R Z3182 u61 61),Z7455,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z622,Z5541,Z622,Z622⟩,⟨(R u96 Z1457 96),Z6556,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R Z7161 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3491,(R Z7637 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5760,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),(R Z6770 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z7268,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7758 u61 61) u125 125),(R u65 Z24 65)⟩,⟨(R Z930 u81 81),Z5775,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6776 u75 75) u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z7280 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4865,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1101,Z6032,Z1101,Z1101⟩,⟨Z1899,Z6896,Z1899,Z1899⟩,⟨Z2802,(R Z7353 u75 75),Z2802,Z2802⟩⟩,⟨⟨Z392,Z5355,Z392,Z392⟩,⟨(R u96 Z1229 96),Z6320,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z7022,Z2019,Z2019⟩,⟨(R Z3232 u61 61),(R (R Z7482 u61 61) u125 125),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u9 Z637 9),Z5551,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1500,Z6580,Z1500,Z1500⟩,⟨(R u48 Z2259 48),(R (R (R Z7172 u61 61) u123 123) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3500,(R (R (R Z7642 u61 61) u89 89) u125 125),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z7804,(R u65 Z126 65)⟩,⟨(R (R Z985 u81 81) u115 115),Z5816,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6802,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2645,(R Z7301 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z292,Z5001,Z292,Z292⟩,⟨Z1134,(R Z6095 u123 123),Z1134,Z1134⟩,⟨Z1941,(R Z6920 u75 75),Z1941,Z1941⟩,⟨Z2864,(R Z7372 u75 75),Z2864,Z2864⟩⟩,⟨⟨(R u9 Z469 9),Z5405,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1312,(R (R Z6398 u61 61) u125 125),Z1312,Z1312⟩,⟨(R u48 Z2048 48),(R Z7055 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3320,(R Z7518 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z680,Z5608,Z680,Z680⟩,⟨(R u96 Z1546 96),(R (R Z6672 u61 61) u125 125),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2328 105),(R Z7191 u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3555,Z7678,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z175,Z3852,Z175,Z175⟩,⟨Z1019,Z5862,Z1019,Z1019⟩,⟨Z1828,(R Z6833 u89 89),Z1828,Z1828⟩,⟨(R u49 Z2687 49),(R (R Z7318 u75 75) u123 123),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z328,Z5191,Z328,Z328⟩,⟨Z1175,(R Z6160 u122 122),Z1175,Z1175⟩,⟨Z1967,(R (R Z6945 u61 61) u125 125),Z1967,Z1967⟩,⟨Z2962,(R (R (R (R Z7396 u61 61) u75 75) u122 122) u125 125),Z2962,Z2962⟩⟩,⟨⟨(R Z507 u73 73),Z5470,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1360,Z6460,Z1360,Z1360⟩,⟨Z2136,(R Z7084 u89 89),Z2136,Z2136⟩,⟨Z3380,Z7573,Z3380,Z3380⟩⟩,⟨⟨Z738,Z5684,Z738,Z738⟩,⟨(R u32 Z1578 32),Z6726,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z7233,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3635,(R Z7699 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,Z5964,Z1042,Z1042⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,⟨(R Z2759 u50 50),(R Z7335 u75 75),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z348,Z5288,Z348,Z348⟩,⟨Z1195,(R Z6245 u75 75),Z1195,Z1195⟩,⟨Z1991,(R Z6983 u89 89),Z1991,Z1991⟩,⟨Z3067,(R Z7439 u89 89),Z3067,Z3067⟩⟩,⟨⟨Z590,Z5513,Z590,Z590⟩,⟨(R u32 Z1426 32),(R Z6520 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R (R Z7126 u89 89) u123 123),Z2189,Z2189⟩,⟨Z3437,(R (R Z7596 u61 61) u125 125),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5728,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z6758,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),Z7252,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3665,(R (R (R Z7722 u61 61) u89 89) u125 125),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3763,(R (R Z7765 u61 61) u125 125),(R u65 Z64 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5785,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1751,(R Z6782 u89 89),Z1751,Z1751⟩,⟨(R u112 Z2473 112),(R (R Z7286 u61 61) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z277,Z4888,Z277,Z277⟩,⟨Z1114,Z6048,Z1114,Z1114⟩,⟨(R Z1919 u97 97),Z6905,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2813 u51 51),(R Z7358 u75 75),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z405,Z5362,Z405,Z405⟩,⟨(R u96 Z1238 96),(R Z6340 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2024,(R Z7037 u75 75),Z2024,Z2024⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R (R Z7488 u61 61) u123 123) u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z652,Z5563,Z652,Z652⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z6596 u123 123),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2273 112),(R (R Z7177 u75 75) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3506,Z7648,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3820,(R Z7812 u122 122),Z141⟩,⟨Z990,Z5833,Z990,Z990⟩,⟨Z1800,Z6808,Z1800,Z1800⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7305 u75 75) u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z296,Z5051,Z296,Z296⟩,⟨Z1142,(R Z6108 u75 75),Z1142,Z1142⟩,⟨Z1951,(R Z6926 u75 75),Z1951,Z1951⟩,⟨Z2869,(R (R (R Z7376 u61 61) u75 75) u125 125),Z2869,Z2869⟩⟩,⟨⟨Z478,Z5422,Z478,Z478⟩,⟨Z1325,(R Z6408 u89 89),Z1325,Z1325⟩,⟨(R u112 Z2064 112),(R Z7059 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3333,(R Z7536 u122 122),Z3333,Z3333⟩⟩,⟨⟨Z697,Z5629,Z697,Z697⟩,⟨(R u96 Z1556 96),(R (R Z6688 u61 61) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R Z7199 u122 122),Z2336,Z2336⟩,⟨Z3566,(R (R Z7684 u61 61) u125 125),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z180,Z3859,Z180,Z180⟩,⟨Z1025,Z5870,Z1025,Z1025⟩,⟨Z1844,(R (R Z6837 u89 89) u123 123),Z1844,Z1844⟩,⟨(R u49 Z2700 49),(R Z7322 u75 75),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z332,Z5202,Z332,Z332⟩,⟨Z1181,Z6182,Z1181,Z1181⟩,⟨Z1971,(R Z6956 u122 122),Z1971,Z1971⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7422 u61 61) u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u9 Z513 9),Z5478,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1380,Z6476,Z1380,Z1380⟩,⟨Z2156,Z7109,Z2156,Z2156⟩,⟨Z3388,(R (R Z7577 u61 61) u125 125),Z3388,Z3388⟩⟩,⟨⟨Z743,Z5694,Z743,Z743⟩,⟨(R u96 Z1599 96),Z6736,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R Z7238 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3642,(R (R Z7703 u89 89) u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5980,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1866,(R (R Z6862 u61 61) u125 125),Z1866,Z1866⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7340 u75 75) u122 122),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z352,Z5312,Z352,Z352⟩,⟨Z1199,(R Z6260 u75 75),Z1199,Z1199⟩,⟨Z1996,(R Z6988 u89 89),Z1996,Z1996⟩,⟨(R (R Z3101 u122 122) u123 123),(R (R (R Z7443 u61 61) u89 89) u125 125),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R Z612 u75 75),Z5526,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1444 96),(R (R (R Z6529 u61 61) u89 89) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,(R (R Z7136 u61 61) u125 125),Z2209,Z2209⟩,⟨Z3454,(R (R Z7622 u61 61) u125 125),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5750,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),(R (R Z6763 u61 61) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z7257,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3677,(R (R (R Z7726 u61 61) u89 89) u125 125),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3769,(R Z7773 u122 122),(R u65 Z68 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5792,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1760 u97 97),Z6788,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2478 112),(R (R (R Z7292 u61 61) u123 123) u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z284,Z4921,Z284,Z284⟩,⟨Z1124,(R Z6059 u89 89),Z1124,Z1124⟩,⟨Z1924,Z6909,Z1924,Z1924⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7362 u75 75),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5378,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1245 96),Z6364,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,Z7044,Z2028,Z2028⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7502,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z660,Z5574,Z660,Z660⟩,⟨(R u32 Z1522 32),Z6616,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R Z7182 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3515,(R (R Z7659 u61 61) u125 125),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3828,(R (R (R Z7817 u61 61) u123 123) u125 125),Z161⟩,⟨Z997,Z5842,Z997,Z997⟩,⟨(R (R Z1814 u97 97) u115 115),Z6819,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2673,(R (R Z7309 u75 75) u89 89),Z2673,Z2673⟩⟩,⟨⟨Z300,Z5056,Z300,Z300⟩,⟨Z1146,Z6124,Z1146,Z1146⟩,⟨Z1956,(R (R Z6930 u75 75) u123 123),Z1956,Z1956⟩,⟨Z2878,(R (R (R Z7387 u61 61) u75 75) u125 125),Z2878,Z2878⟩⟩,⟨⟨Z499,Z5430,Z499,Z499⟩,⟨Z1347,Z6428,Z1347,Z1347⟩,⟨(R u112 Z2071 112),(R (R Z7065 u75 75) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3341,(R (R Z7545 u61 61) u125 125),Z3341,Z3341⟩⟩,⟨⟨Z714,Z5651,Z714,Z714⟩,⟨(R u96 Z1560 96),(R (R (R Z6708 u61 61) u122 122) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z7204 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3615,(R Z7689 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z186,Z3863,Z186,Z186⟩,⟨Z1031,Z5882,Z1031,Z1031⟩,⟨Z1848,Z6843,Z1848,Z1848⟩,⟨Z2743,(R Z7327 u75 75),Z2743,Z2743⟩⟩,⟨⟨Z336,Z5231,Z336,Z336⟩,⟨Z1187,Z6212,Z1187,Z1187⟩,⟨Z1975,(R Z6971 u89 89),Z1975,Z1975⟩,⟨Z3018,Z7429,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z524 9),Z5486,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R Z6492 u61 61) u125 125),(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,⟨(R u105 Z2164 105),(R (R Z7117 u61 61) u125 125),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3394,(R Z7582 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z765,Z5702,Z765,Z765⟩,⟨(R u96 Z1603 96),Z6740,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z7243 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3649,(R Z7708 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4804,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1089 u81 81),Z5996,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1870,(R Z6878 u122 122),Z1870,Z1870⟩,⟨Z2787,(R (R Z7344 u75 75) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z374,Z5330,Z374,Z374⟩,⟨(R u32 Z1209 32),(R Z6276 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,(R (R Z7000 u61 61) u125 125),Z2007,Z2007⟩,⟨(R Z3179 u61 61),Z7449,(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨Z617,Z5534,Z617,Z617⟩,⟨(R u96 Z1451 96),Z6540,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2226 105),Z7148,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3460,(R Z7633 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5757,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),(R Z6767 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R (R Z7264 u61 61) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3712,(R (R (R Z7730 u89 89) u122 122) u123 123),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3793,(R (R Z7790 u61 61) u125 125),Z87⟩,⟨Z970,Z5811,Z970,Z970⟩,⟨Z1765,Z6793,Z1765,Z1765⟩,⟨(R u112 Z2484 112),(R (R Z7296 u75 75) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z288,Z4969,Z288,Z288⟩,⟨Z1128,Z6080,Z1128,Z1128⟩,⟨Z1931,(R (R Z6916 u61 61) u125 125),Z1931,Z1931⟩,⟨Z2841,(R (R Z7367 u75 75) u122 122),Z2841,Z2841⟩⟩,⟨⟨(R u9 Z460 9),Z5391,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u9 Z1260 9),Z6384,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2039 48),(R Z7050 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7512 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z669 u73 73),Z5583,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1532 32),Z6656,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R (R Z7186 u75 75) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3524,(R Z7664 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3832,(R (R (R Z7850 u61 61) u122 122) u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z1015,Z5852,Z1015,Z1015⟩,⟨Z1819,(R (R Z6828 u61 61) u125 125),Z1819,Z1819⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7314 u75 75),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z320,Z5154,Z320,Z320⟩,⟨Z1160,Z6140,Z1160,Z1160⟩,⟨Z1960,Z6936,Z1960,Z1960⟩,⟨Z2891,(R (R Z7392 u75 75) u122 122),Z2891,Z2891⟩⟩,⟨⟨Z503,Z5453,Z503,Z503⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z6444 u123 123),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u121 (R u105 Z2112 105) 121),(R Z7071 u89 89),(R u121 (R u105 Z2112 105) 121),(R u121 (R u105 Z2112 105) 121)⟩,⟨Z3359,Z7568,Z3359,Z3359⟩⟩,⟨⟨Z721,Z5671,Z721,Z721⟩,⟨(R u32 Z1574 32),(R Z6715 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z7221,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3619,(R (R Z7694 u89 89) u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z191,Z3874,Z191,Z191⟩,⟨Z1038,Z5938,Z1038,Z1038⟩,⟨Z1854,Z6848,Z1854,Z1854⟩,⟨Z2750,(R (R (R Z7331 u61 61) u75 75) u125 125),Z2750,Z2750⟩⟩,⟨⟨Z344,Z5257,Z344,Z344⟩,⟨Z1191,(R Z6228 u123 123),Z1191,Z1191⟩,⟨Z1984,Z6978,Z1984,Z1984⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7434 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z5505,Z565,Z565⟩,⟨(R u32 Z1418 32),(R Z6503 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2171 105),(R Z7122 u89 89),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3432,(R (R Z7586 u89 89) u123 123),Z3432,Z3432⟩⟩,⟨⟨Z774,Z5708,Z774,Z774⟩,⟨(R u96 Z1607 96),Z6750,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7247 u61 61) u89 89) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3658,(R Z7718 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z262,Z4841,Z262,Z262⟩,⟨(R (R Z1094 u81 81) u117 117),Z6016,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6889,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2795,(R (R Z7349 u75 75) u89 89),Z2795,Z2795⟩⟩,⟨⟨Z379,Z5336,Z379,Z379⟩,⟨(R u32 Z1216 32),(R (R (R Z6290 u61 61) u75 75) u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,Z7012,Z2015,Z2015⟩,⟨Z3184,Z7474,Z3184,Z3184⟩⟩,⟨⟨(R u9 Z624 9),Z5543,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1458 96),(R Z6560 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R (R Z7162 u61 61) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3493,(R Z7638 u89 89),Z3493,Z3493⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5764,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),(R Z6771 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R Z7269 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3726,(R (R Z7740 u61 61) u125 125),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3760,(R Z7760 u122 122),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z931 u81 81) u114 114),Z5776,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6777 u75 75) u123 123),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2469 48),(R (R Z7282 u61 61) u125 125),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4867,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1102,Z6036,Z1102,Z1102⟩,⟨Z1901,Z6897,Z1901,Z1901⟩,⟨Z2807,(R Z7354 u75 75),Z2807,Z2807⟩⟩,⟨⟨Z400,Z5357,Z400,Z400⟩,⟨(R u96 Z1232 96),Z6328,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,(R (R Z7026 u61 61) u125 125),Z2020,Z2020⟩,⟨(R Z3235 u61 61),(R (R Z7485 u61 61) u125 125),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z646,Z5553,Z646,Z646⟩,⟨Z1506,Z6584,Z1506,Z1506⟩,⟨(R u48 Z2261 48),(R Z7174 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3501,Z7644,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R (R Z7807 u61 61) u125 125),(R u65 Z127 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5825,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6803 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z7302 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z293,Z5020,Z293,Z293⟩,⟨Z1138,(R Z6096 u123 123),Z1138,Z1138⟩,⟨Z1943,(R (R Z6921 u75 75) u89 89),Z1943,Z1943⟩,⟨Z2865,(R Z7373 u75 75),Z2865,Z2865⟩⟩,⟨⟨Z471,Z5414,Z471,Z471⟩,⟨Z1315,(R (R Z6400 u61 61) u125 125),Z1315,Z1315⟩,⟨(R u48 Z2050 48),(R Z7056 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3326,(R (R Z7520 u89 89) u123 123),Z3326,Z3326⟩⟩,⟨⟨Z690,Z5616,Z690,Z690⟩,⟨(R u96 Z1547 96),Z6676,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,Z7192,Z2330,Z2330⟩,⟨Z3559,(R Z7680 u123 123),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1022,Z5865,Z1022,Z1022⟩,⟨Z1834,(R Z6834 u89 89),Z1834,Z1834⟩,⟨(R u49 Z2688 49),(R (R (R Z7319 u61 61) u75 75) u125 125),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z329,Z5192,Z329,Z329⟩,⟨Z1177,(R Z6164 u123 123),Z1177,Z1177⟩,⟨Z1968,Z6947,Z1968,Z1968⟩,⟨Z2965,(R (R (R (R Z7397 u61 61) u75 75) u123 123) u125 125),Z2965,Z2965⟩⟩,⟨⟨(R Z509 u73 73),Z5473,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1374,Z6463,Z1374,Z1374⟩,⟨Z2150,(R Z7096 u89 89),Z2150,Z2150⟩,⟨Z3382,Z7574,Z3382,Z3382⟩⟩,⟨⟨Z739,Z5686,Z739,Z739⟩,⟨(R u32 Z1580 32),Z6731,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),Z7234,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3637,(R Z7700 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1044,(R Z5968 u75 75),Z1044,Z1044⟩,⟨Z1860,Z6859,Z1860,Z1860⟩,⟨Z2774,(R Z7337 u75 75),Z2774,Z2774⟩⟩,⟨⟨Z349,Z5291,Z349,Z349⟩,⟨Z1196,(R Z6247 u75 75),Z1196,Z1196⟩,⟨Z1993,(R Z6984 u89 89),Z1993,Z1993⟩,⟨Z3077,(R Z7440 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z591,Z5521,Z591,Z591⟩,⟨(R u32 Z1431 32),(R (R Z6521 u89 89) u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2197,(R (R (R Z7127 u61 61) u89 89) u125 125),Z2197,Z2197⟩,⟨Z3439,Z7601,Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5731,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z6759,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z7253,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3668,(R Z7723 u89 89),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3764,(R (R (R Z7767 u61 61) u122 122) u125 125),(R u65 Z65 65)⟩,⟨Z936,Z5786,Z936,Z936⟩,⟨Z1753,Z6783,Z1753,Z1753⟩,⟨(R u112 Z2474 112),(R Z7288 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z281,Z4900,Z281,Z281⟩,⟨Z1116,Z6052,Z1116,Z1116⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6906 u89 89),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2823,(R (R Z7359 u75 75) u122 122),Z2823,Z2823⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5373,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1241 96),(R (R Z6348 u61 61) u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z7038,Z2025,Z2025⟩,⟨(R Z3261 u125 125),(R Z7490 u89 89),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z653,Z5564,Z653,Z653⟩,⟨(R Z1516 u125 125),(R (R Z6600 u61 61) u125 125),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2274 112),(R Z7178 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3510,(R Z7650 u123 123),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z158,Z3821,(R Z7813 u123 123),Z158⟩,⟨Z991,Z5834,Z991,Z991⟩,⟨Z1809,(R Z6815 u122 122),Z1809,Z1809⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7306 u61 61) u75 75) u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z297,Z5053,Z297,Z297⟩,⟨Z1143,Z6112,Z1143,Z1143⟩,⟨Z1953,(R Z6927 u75 75),Z1953,Z1953⟩,⟨Z2870,(R Z7383 u75 75),Z2870,Z2870⟩⟩,⟨⟨Z496,Z5423,Z496,Z496⟩,⟨Z1327,Z6412,Z1327,Z1327⟩,⟨(R u112 Z2065 112),(R Z7062 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3335,(R (R Z7538 u61 61) u125 125),Z3335,Z3335⟩⟩,⟨⟨Z702,Z5637,Z702,Z702⟩,⟨(R u96 Z1557 96),(R Z6692 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2339 105),(R (R Z7201 u61 61) u125 125),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3568,(R (R (R Z7686 u61 61) u122 122) u125 125),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z183,Z3860,Z183,Z183⟩,⟨Z1028,Z5871,Z1028,Z1028⟩,⟨Z1845,(R (R (R Z6838 u61 61) u89 89) u125 125),Z1845,Z1845⟩,⟨Z2734,(R Z7323 u75 75),Z2734,Z2734⟩⟩,⟨⟨Z333,Z5213,Z333,Z333⟩,⟨Z1184,Z6184,Z1184,Z1184⟩,⟨Z1972,Z6959,Z1972,Z1972⟩,⟨Z3005,(R Z7423 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z518,Z5479,Z518,Z518⟩,⟨(R (R Z1407 u75 75) u89 89),Z6480,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2158 u41 41),Z7110,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3390,(R Z7578 u89 89),Z3390,Z3390⟩⟩,⟨⟨Z748,Z5695,Z748,Z748⟩,⟨(R u96 Z1600 96),(R Z6737 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R Z7239 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3644,(R (R (R Z7704 u61 61) u89 89) u125 125),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4772,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5984,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1867,Z6870,Z1867,Z1867⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7341 u75 75) u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z353,Z5313,Z353,Z353⟩,⟨Z1200,(R Z6264 u75 75),Z1200,Z1200⟩,⟨Z2001,(R (R Z6989 u89 89) u122 122),Z2001,Z2001⟩,⟨Z3158,Z7444,Z3158,Z3158⟩⟩,⟨⟨(R Z613 u75 75),Z5529,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1445 96),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2212 u41 41),Z7139,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3455,(R (R Z7626 u61 61) u125 125),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5751,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6764 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z7259,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3684,(R (R Z7727 u89 89) u122 122),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3771,(R (R Z7775 u61 61) u125 125),(R u65 Z69 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5794,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6789,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z7293 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z285,Z4937,Z285,Z285⟩,⟨Z1125,Z6062,Z1125,Z1125⟩,⟨Z1927,Z6911,Z1927,Z1927⟩,⟨(R Z2838 u115 115),(R Z7364 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5381,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1247 96),Z6368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2029,Z7045,Z2029,Z2029⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7503,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z5576,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1523 32),(R Z6620 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R Z7183 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3517,Z7661,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3829,(R (R Z7839 u61 61) u125 125),(R (R Z162 u2 2) u3 3)⟩,⟨Z999,Z5846,Z999,Z999⟩,⟨(R (R Z1815 u97 97) u115 115),Z6821,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7310 u75 75),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z308,Z5101,Z308,Z308⟩,⟨Z1147,Z6130,Z1147,Z1147⟩,⟨Z1957,(R (R (R Z6931 u61 61) u75 75) u125 125),Z1957,Z1957⟩,⟨Z2887,(R Z7388 u75 75),Z2887,Z2887⟩⟩,⟨⟨Z500,Z5436,Z500,Z500⟩,⟨Z1350,Z6432,Z1350,Z1350⟩,⟨(R u112 Z2073 112),(R (R Z7066 u75 75) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3351,(R (R Z7560 u61 61) u125 125),Z3351,Z3351⟩⟩,⟨⟨Z715,Z5652,Z715,Z715⟩,⟨(R u96 Z1561 96),(R (R (R Z6712 u61 61) u123 123) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z7206,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3616,(R Z7691 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,⟨Z1035,Z5906,Z1035,Z1035⟩,⟨Z1850,Z6844,Z1850,Z1850⟩,⟨Z2744,(R Z7328 u75 75),Z2744,Z2744⟩⟩,⟨⟨Z341,Z5252,Z341,Z341⟩,⟨Z1188,Z6216,Z1188,Z1188⟩,⟨Z1976,Z6972,Z1976,Z1976⟩,⟨(R (R Z3020 u51 51) u57 57),Z7430,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u9 Z525 9),Z5487,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R (R Z1411 u75 75) u123 123),(R Z6496 u89 89),(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u105 Z2166 105),(R Z7118 u89 89),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3395,(R Z7583 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z766,Z5704,Z766,Z766⟩,⟨(R u96 Z1604 96),Z6742,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R Z7244 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3651,(R (R Z7709 u89 89) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z244,Z4812,Z244,Z244⟩,⟨(R (R Z1090 u81 81) u117 117),Z6000,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1871,(R (R Z6880 u61 61) u125 125),Z1871,Z1871⟩,⟨Z2789,(R (R Z7345 u75 75) u89 89),Z2789,Z2789⟩⟩,⟨⟨Z375,Z5331,Z375,Z375⟩,⟨(R u32 Z1210 32),(R Z6280 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,(R (R Z7008 u61 61) u125 125),Z2009,Z2009⟩,⟨(R Z3180 u61 61),(R Z7451 u123 123),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z618,Z5538,Z618,Z618⟩,⟨(R u96 Z1452 96),Z6548,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2240 u75 75) u123 123),(R (R Z7151 u61 61) u125 125),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3488,(R Z7634 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5758,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),(R (R Z6768 u75 75) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),Z7266,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3715,(R (R (R (R Z7731 u61 61) u89 89) u122 122) u125 125),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7793 u61 61) u125 125),(R u65 Z115 65)⟩,⟨Z979,Z5813,Z979,Z979⟩,⟨Z1770,(R Z6795 u89 89),Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z7297 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z289,Z4971,Z289,Z289⟩,⟨Z1130,Z6084,Z1130,Z1130⟩,⟨Z1932,(R Z6917 u75 75),Z1932,Z1932⟩,⟨Z2847,(R (R Z7368 u75 75) u123 123),Z2847,Z2847⟩⟩,⟨⟨(R u9 Z463 9),Z5393,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u9 Z1266 9),Z6388,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2044 48),(R (R Z7052 u61 61) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7513 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z670 u73 73),Z5585,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1533 32),Z6660,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R (R (R Z7187 u61 61) u75 75) u125 125),Z2295,Z2295⟩,⟨Z3525,(R Z7665 u123 123),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z172,Z3842,(R (R (R Z7851 u61 61) u123 123) u125 125),Z172⟩,⟨Z1016,Z5857,Z1016,Z1016⟩,⟨Z1820,(R Z6829 u89 89),Z1820,Z1820⟩,⟨(R Z2679 u115 115),(R Z7315 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5156,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1161,Z6148,Z1161,Z1161⟩,⟨Z1962,Z6937,Z1962,Z1962⟩,⟨Z2892,(R (R Z7393 u75 75) u123 123),Z2892,Z2892⟩⟩,⟨⟨Z504,Z5455,Z504,Z504⟩,⟨(R (R Z1357 u89 89) u122 122),(R (R Z6448 u61 61) u125 125),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u121 (R u105 Z2115 105) 121),Z7072,(R u121 (R u105 Z2115 105) 121),(R u121 (R u105 Z2115 105) 121)⟩,⟨Z3372,Z7569,Z3372,Z3372⟩⟩,⟨⟨Z723,Z5679,Z723,Z723⟩,⟨(R u32 Z1575 32),Z6719,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R (R Z7226 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3620,(R (R Z7695 u89 89) u123 123),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z192,Z3875,Z192,Z192⟩,⟨Z1039,(R Z5942 u122 122),Z1039,Z1039⟩,⟨Z1856,Z6850,Z1856,Z1856⟩,⟨Z2754,(R (R Z7332 u75 75) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z345,Z5274,Z345,Z345⟩,⟨Z1192,(R (R Z6232 u61 61) u125 125),Z1192,Z1192⟩,⟨Z1988,(R Z6980 u123 123),Z1988,Z1988⟩,⟨Z3052,(R Z7435 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z567,Z5506,Z567,Z567⟩,⟨(R u32 Z1420 32),(R Z6504 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2177,(R Z7123 u89 89),Z2177,Z2177⟩,⟨Z3433,(R (R (R Z7587 u61 61) u89 89) u125 125),Z3433,Z3433⟩⟩,⟨⟨(R Z775 u75 75),Z5713,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1608 96),Z6751,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z7248,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3660,(R Z7719 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z263,Z4843,Z263,Z263⟩,⟨Z1095,(R Z6020 u122 122),Z1095,Z1095⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6890 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2796,(R (R (R Z7350 u75 75) u89 89) u122 122),Z2796,Z2796⟩⟩,⟨⟨Z380,Z5337,Z380,Z380⟩,⟨(R u32 Z1218 32),(R (R (R Z6292 u61 61) u75 75) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,(R Z7013 u122 122),Z2016,Z2016⟩,⟨(R (R Z3205 u122 122) u125 125),(R (R Z7478 u61 61) u125 125),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u9 Z630 9),Z5547,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1466,(R Z6564 u123 123),Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R (R Z7166 u61 61) u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3495,(R Z7639 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z920,Z5765,Z920,Z920⟩,⟨(R u96 Z1658 96),(R Z6773 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R Z7270 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3741,Z7742,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39374 ok39374)
