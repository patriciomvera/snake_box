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
private def s20726 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 141302814277682) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034123400) (lf 111061680668708) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 52232104501263) (lf 3195187)) (node (node (lf 95117487743115) (lf 129751499292680) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702673) (lf 15973842994) (lf 11879702673) (lf 11879702673)) (lf 8120901719) (lf 9371846788543219826704)) (node (node (lf 1946361877) (lf 8560027921910960783380) (lf 1946361877) (lf 1946361877)) (lf 104466155389082) (lf 1810641) (lf 9372062981116543303732)) (node (node (lf 17044242358287) (lf 127550328553494) (lf 17044242358287) (lf 17044242358287)) (lf 113812943986823) (lf 8523849787) (lf 141296640360460))) (node (node (node (lf 11208302727) (lf 17248632948) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 1044926379994791974) (lf 97318390292621) (lf 97318390292621)) (lf 8781650092566125297862) (lf 3260743)) (node (node (lf 7527046286980976582794) (lf 882782497342144524) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593337364) (lf 15973564534) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1794139) (lf 9371864807339775852568)) (node (node (lf 954862087250813060) (lf 81371645493268) (lf 954862087250813060) (lf 954862087250813060)) (lf 4228341791) (lf 136355549880488) (lf 9371864826031473524794)) (node (node (lf 1319071) (lf 127556905664534) (lf 1319071) (lf 1319071)) (lf 110514274869385) (lf 1056881) (lf 11408777238))) (node (node (node (lf 92919001325703) (lf 666607519426314248) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524510375) (lf 107763548979268) (lf 97318524510375) (lf 97318524510375)) (lf 14027432137) (lf 3514795)) (node (node (lf 113810124955787) (lf 93468017999886) (lf 113810124955787) (lf 113810124955787)) (lf 104465954168998) (lf 14832853197) (lf 7896026205547059920926)) (node (node (lf 828750302635262088) (lf 891797393312530454) (lf 828750302635262088) (lf 828750302635262088)) (lf 499761) (lf 139654017433774) (lf 9372062994310682837068)) (node (node (lf 161631833489447) (lf 882798995788300314) (lf 161631833489447) (lf 161631833489447)) (lf 8560262142083443753096) (lf 3293449) (lf 1157533966220705818))) (node (node (node (lf 10403029131) (lf 738665113464373256) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 129755525972018) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564368581) (lf 3375481)) (node (node (lf 82209907356971112272592904) (lf 93468420653076) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12416622761) (lf 14967070879) (lf 9298275998224501112872)) (node (node (lf 981886983952621706) (lf 91262820859926) (lf 981886983952621706) (lf 981886983952621706)) (lf 178126521434181) (lf 68727597867061) (lf 141302814277665)) (node (node (lf 97318121824421) (lf 1062977065743876122) (lf 97318121824421) (lf 97318121824421)) (lf 114912724082829) (lf 3522845) (lf 1157552658723962918)))) (node (node (node (node (lf 9463472261) (lf 17247944754) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431499) (lf 90167738515492) (lf 102815948431499) (lf 102815948431499)) (lf 131405666967751) (lf 3408193)) (node (node (lf 112711552835723) (lf 8560181037701221892104) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686381) (lf 1071965576119238724) (lf 16174686381) (lf 16174686381)) (lf 5973385241) (lf 9372062961325334003728)) (node (node (lf 46731190542357) (lf 882798995385647124) (lf 46731190542357) (lf 46731190542357)) (lf 8389107757) (lf 2105553) (lf 9371846809433940754486)) (node (node (lf 86441664369572614550765582) (lf 891820483057057814) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 963883583378350214) (lf 1040475) (lf 1157516373229092878))) (node (node (node (lf 13356032135) (lf 141302814392424) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 107763548586034) (lf 130303739125925) (lf 130303739125925)) (lf 5436465225) (lf 3490125)) (node (node (lf 25840603766799) (lf 8560027917512914272268) (lf 25840603766799) (lf 25840603766799)) (lf 846777897163456660) (lf 121510733373595) (lf 7895918118056491204636)) (node (node (lf 30238650343447) (lf 130855440908308) (lf 30238650343447) (lf 30238650343447)) (lf 12819325111) (lf 139104396091597) (lf 9372026955618059157562)) (node (node (lf 1351717) (lf 13556957206) (lf 1351717) (lf 1351717)) (lf 128106595147913) (lf 2105585) (lf 17247387670))) (node (node (node (lf 110510650499205) (lf 74770146312200) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403519221927) (lf 127556906205288) (lf 131403519221927) (lf 131403519221927)) (lf 14027399313) (lf 3309929)) (node (node (lf 113811198697607) (lf 747675606824828942) (lf 113811198697607) (lf 113811198697607)) (lf 12752183462) (lf 16980353237) (lf 9372026940224896368670)) (node (node (lf 1269787) (lf 130852218683414) (lf 1269787) (lf 1269787)) (lf 1564849) (lf 13577380161131920359472) (lf 9371909876321398472788)) (node (node (lf 819750800968704134) (lf 130853293473818) (lf 819750800968704134) (lf 819750800968704134)) (lf 119860593524939) (lf 3244303) (lf 141297579900954))) (node (node (node (lf 11476787339) (lf 882798994580340744) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1044943972181000242) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14295802005) (lf 3473785)) (node (node (lf 114908697059465) (lf 1044916484389912596) (lf 114908697059465) (lf 114908697059465)) (lf 16711622825) (lf 17114587343) (lf 9372026947921477763116)) (node (node (lf 85837127663781805736280084) (lf 129753512460310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 117111478853765) (lf 66528440148023) (lf 1157503178686709768)) (node (node (lf 128105521160359) (lf 129752707809306) (lf 128105521160359) (lf 128105521160359)) (lf 130306960629963) (lf 3309861) (lf 11408916513)))) (node (node (node (node (lf 10000375941) (lf 141303083466820) (lf 10000375941) (lf 10000375941)) (node (lf 102266125508746) (lf 130855441039396) (lf 102266125508746) (lf 102266125508746)) (lf 113813078204559) (lf 3522881)) (node (node (lf 95118293082253) (lf 891787500929466376) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 1071984267951407174) (lf 3691421747) (lf 3691421747)) (lf 16711885015) (lf 6198817661073102192664)) (node (node (lf 117108525703317) (lf 129753781796884) (lf 117108525703317) (lf 117108525703317)) (lf 12685107357) (lf 66528037642281) (lf 9371909859828724056118)) (node (node (lf 999887088878043278) (lf 130855037599766) (lf 999887088878043278) (lf 999887088878043278)) (lf 1646665) (lf 140754468700348) (lf 141303217242126))) (node (node (node (lf 40133852274697) (lf 17248927860) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884133) (lf 15839084594) (lf 130304812884133) (lf 130304812884133)) (lf 5436448785) (lf 3424599)) (node (node (lf 87420906365067) (lf 93467884011532) (lf 87420906365067) (lf 87420906365067)) (lf 103366241058964) (lf 14698504347) (lf 9371846795140289593372)) (node (node (lf 47832447049751) (lf 130857722609684) (lf 47832447049751) (lf 47832447049751)) (lf 12819292335) (lf 131957301805228) (lf 9371900862525073948744)) (node (node (lf 99517413531813) (lf 15972859926) (lf 99517413531813) (lf 99517413531813)) (lf 119310502109321) (lf 3416479) (lf 141302814277654))) (node (node (node (lf 110512261177481) (lf 1044909887320145928) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384971431) (lf 13557383286) (lf 131403384971431) (lf 131403384971431)) (lf 1794261) (lf 3441009)) (node (node (lf 7600842263877932630150) (lf 891790796242960398) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825639449) (lf 6376087639) (lf 9371765736944066543656)) (node (node (lf 120407194837147) (lf 90163309215766) (lf 120407194837147) (lf 120407194837147)) (lf 2105533) (lf 132507192074449) (lf 9372026971011221946454)) (node (node (lf 100067236438150) (lf 891797393312727066) (lf 100067236438150) (lf 100067236438150)) (lf 119860593516682) (lf 3375385) (lf 1157533966891794468))) (node (node (node (lf 13624500363) (lf 129753781698568) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 127556905664562) (lf 3288703017) (lf 3288703017)) (lf 1761367) (lf 3391869)) (node (node (lf 7674638256168252833928) (lf 6051225691885624573972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840795) (lf 761937) (lf 9371864819434403758126)) (node (node (lf 121506572230805) (lf 108863060230166) (lf 121506572230805) (lf 121506572230805)) (lf 112163609419908) (lf 66528440393833) (lf 1157533965012746248)) (node (node (lf 101716168319113) (lf 891806195714146340) (lf 101716168319113) (lf 101716168319113)) (lf 130305886822541) (lf 3227943) (lf 141302814818408)))) (node (node (node (node (lf 13221666949) (lf 141303083483206) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672459788) (lf 93469628842022) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 131406606491847) (lf 3342661)) (node (node (lf 112711552966797) (lf 111059802161160) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 15973843146) (lf 64324987412517) (lf 64324987412517)) (lf 14564368537) (lf 6715425574329711493144)) (node (node (lf 117110136348821) (lf 111060606926868) (lf 117110136348821) (lf 117110136348821)) (lf 16980091061) (lf 1621357445551554600) (lf 9298276005921082507318)) (node (node (lf 270367) (lf 1044943972181000214) (lf 270367) (lf 270367)) (lf 57729259970569) (lf 140754602934462) (lf 141303083073556))) (node (node (node (lf 1188989886728962057) (lf 765693309640409096) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8707709976289488486540) (lf 111063829135428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027448525) (lf 3408225)) (node (node (lf 96216999387271) (lf 111060070055948) (lf 96216999387271) (lf 96216999387271)) (lf 65424633258023) (lf 8389369941) (lf 6715371534432717832222)) (node (node (lf 84628054252200188107210760) (lf 747682203089190934) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 17114325167) (lf 139654084813006) (lf 9372062992111659581512)) (node (node (lf 98967322140804) (lf 738675009069023258) (lf 98967322140804) (lf 98967322140804)) (lf 7969930299079227113608) (lf 3547567) (lf 17247944726))) (node (node (node (lf 7379454317793297612932) (lf 1062934183581794312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458746023) (lf 15973302390) (lf 131404458746023) (lf 131404458746023)) (lf 64327135043605) (lf 3211639)) (node (node (lf 1187857) (lf 891790799464349710) (lf 1187857) (lf 1187857)) (lf 12416639157) (lf 6375989279) (lf 9371846801737359360040)) (node (node (lf 120407194820747) (lf 1044925280483049494) (lf 120407194820747) (lf 120407194820747)) (lf 2105505) (lf 9445818464107209818288) (lf 9372081016405773746266)) (node (node (lf 57727112241161) (lf 130852218880026) (lf 57727112241161) (lf 57727112241161)) (lf 1495245659191222284) (lf 3490073) (lf 141298250989604))) (node (node (node (lf 42333143965709) (lf 882780298319118344) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703081) (lf 13556957234) (lf 7583703081) (lf 7583703081)) (lf 14564384967) (lf 3383707)) (node (node (lf 221207) (lf 1071941383641841684) (lf 221207) (lf 221207)) (lf 104466222637226) (lf 1827033) (lf 9371846808334429126708)) (node (node (lf 8117288054694580748428) (lf 15973302294) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 179225630408775) (lf 140754200363224) (lf 141296371941384)) (node (node (lf 6789194545579406164104) (lf 130853293555748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8707854109071898132620) (lf 3424553) (lf 141300532297778))))) (node (node (node (node (node (lf 1138821) (lf 17248911410) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034107016) (lf 1044925280483164196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 114912858300615) (lf 3391797)) (node (node (lf 112709673787531) (lf 130851010920456) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686383) (lf 15838642226) (lf 16174686383) (lf 16174686383)) (lf 5973401625) (lf 9371864802941729341456)) (node (node (lf 3556974613) (lf 747678905359712276) (lf 3556974613) (lf 3556974613)) (lf 8389107771) (lf 2105565) (lf 7896044233139708969014)) (node (node (lf 34636696838159) (lf 15838101526) (lf 34636696838159) (lf 34636696838159)) (lf 118210990497927) (lf 1024091) (lf 1157506477624295438))) (node (node (node (lf 13355786375) (lf 17248632950) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 129753512558630) (lf 130304007577771) (lf 130304007577771)) (lf 8191291231262545068174) (lf 3293511)) (node (node (lf 7527046286980775231620) (lf 891789696731103244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 93091568025198314593222676) (lf 1558297154291458074) (lf 9372026936926361485336)) (node (node (lf 954862087519248516) (lf 81371779710996) (lf 954862087519248516) (lf 954862087519248516)) (lf 4228309039) (lf 131957033337000) (lf 9298140900131284402234)) (node (node (lf 1319069) (lf 15839346710) (lf 1319069) (lf 1319069)) (lf 128107132035271) (lf 2105599) (lf 11409563670))) (node (node (node (lf 110511187370119) (lf 693629111150755848) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524510351) (lf 107763548995652) (lf 97318524510351) (lf 97318524510351)) (lf 16174948557) (lf 3539297)) (node (node (lf 113811198697611) (lf 882783596853772302) (lf 113811198697611) (lf 113811198697611)) (lf 12752191671) (lf 16980353243) (lf 9371765731446508404766)) (node (node (lf 972878685320454292) (lf 111061009383446) (lf 972878685320454292) (lf 972878685320454292)) (lf 96718788214909369626001440) (lf 1974385) (lf 9372081008709192351820)) (node (node (lf 161631833538599) (lf 891806195043057690) (lf 161631833538599) (lf 161631833538599)) (lf 120410416455883) (lf 3326217) (lf 1157552657918656538))) (node (node (node (lf 11476770955) (lf 738665113598590984) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 130855037599794) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564368533) (lf 3408249)) (node (node (lf 82209907429036952849072140) (lf 81367216078868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416622745) (lf 14967038159) (lf 9372062974519473537064)) (node (node (lf 1286173) (lf 882796790993436694) (lf 1286173) (lf 1286173)) (lf 178126521466949) (lf 66528305913909) (lf 17248911393)) (node (node (lf 101716168335525) (lf 1044919783730774042) (lf 101716168335525) (lf 101716168335525)) (lf 121509793849541) (lf 3359007) (lf 141303083221030)))) (node (node (node (node (lf 10000343173) (lf 1157533969039278148) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654346) (lf 90167872733220) (lf 837765199746654346) (lf 837765199746654346)) (lf 114912858267791) (lf 3440961)) (node (node (lf 86321394720901) (lf 1062958372837965832) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879653521) (lf 129755526365252) (lf 11879653521) (lf 11879653521)) (lf 8120901657) (lf 5829873772398985314328)) (node (node (lf 46732801155093) (lf 891806194640404500) (lf 46732801155093) (lf 46732801155093)) (lf 8389107741) (lf 9445732885817342951584) (lf 9371864823832450269238)) (node (node (lf 105014032031887) (lf 111063828299798) (lf 105014032031887) (lf 105014032031887)) (lf 113263121064070) (lf 1040443) (lf 1157533965415399438))) (node (node (node (lf 891803995215036551) (lf 17248927980) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 130304812884139) (lf 108863060230194) (lf 130304812884139) (lf 130304812884139)) (lf 7583965263) (lf 3391829)) (node (node (lf 43432789811215) (lf 738667312487628812) (lf 43432789811215) (lf 43432789811215)) (lf 103366442524836) (lf 14967070923) (lf 7896026204447548293148)) (node (node (lf 47830836387863) (lf 111060607467540) (lf 47830836387863) (lf 47830836387863)) (lf 12819325103) (lf 132507057627309) (lf 9372062984415078187066)) (node (node (lf 160531650773029) (lf 130857453813782) (lf 160531650773029) (lf 160531650773029)) (lf 128107132035269) (lf 3187075) (lf 141300532297750))) (node (node (node (lf 110512261111941) (lf 882780298318888968) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403519221903) (lf 15839346858) (lf 131403519221903) (lf 131403519221903)) (lf 16174948497) (lf 3342697)) (node (node (lf 113811198828687) (lf 93468018229262) (lf 113811198828687) (lf 113811198828687)) (lf 3825655861) (lf 14832803997) (lf 9372062969021915398174)) (node (node (lf 32437673631771) (lf 84670314397718) (lf 32437673631771) (lf 32437673631771)) (lf 2105535) (lf 132507192107241) (lf 9371927890719907987540)) (node (node (lf 100067236446375) (lf 93468824076314) (lf 100067236446375) (lf 100067236446375)) (lf 981897982156300426) (lf 3408145) (lf 1157516374705487908))) (node (node (node (lf 13624270987) (lf 891806193835098120) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 129755660206130) (lf 3288719405) (lf 3288719405)) (lf 119311307415701) (lf 3506553)) (node (node (lf 6493974569610265067656) (lf 129752304369684) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711622809) (lf 14966972575) (lf 9372062976718496792620)) (node (node (lf 85837127663781805736280076) (lf 130853024088086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 117111747289221) (lf 1684415537923154006) (lf 1157506477221642248)) (node (node (lf 128104447402121) (lf 747687701452734500) (lf 128104447402121) (lf 128104447402121)) (lf 130305886871693) (lf 3326245) (lf 141300398899268)))) (node (node (node (node (lf 11074117765) (lf 141303217684548) (lf 11074117765) (lf 11074117765)) (node (lf 102266259726474) (lf 111061681225764) (lf 102266259726474) (lf 102266259726474)) (lf 131406606491851) (lf 3178821)) (node (node (lf 112710479126669) (lf 1044946173352017928) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378133375436881971) (lf 129755660582982) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 14564384921) (lf 6641539518842936737816)) (node (node (lf 99516071190661) (lf 130853293424660) (lf 99516071190661) (lf 99516071190661)) (lf 16980091067) (lf 62129453998121) (lf 9150566945342316298294)) (node (node (lf 999903581619609754) (lf 107759924707350) (lf 999903581619609754) (lf 999903581619609754)) (lf 57729259987013) (lf 2089087) (lf 141296774578190))) (node (node (node (lf 40134926082057) (lf 639585917232857096) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 15973302322) (lf 130303739076749) (lf 130303739076749)) (lf 7583965257) (lf 3539291)) (node (node (lf 96216999387275) (lf 111062084059148) (lf 96216999387275) (lf 96216999387275)) (lf 846777897163456660) (lf 999920078253801626) (lf 9371864809538799108124)) (node (node (lf 1253401) (lf 129752305139732) (lf 1253401) (lf 1253401)) (lf 12819292319) (lf 138554371571884) (lf 9298239987019668127816)) (node (node (lf 99517145063557) (lf 15972876310) (lf 99517145063557) (lf 99517145063557)) (lf 128106595131529) (lf 3449251) (lf 17248911382))) (node (node (node (lf 110512261243017) (lf 130851010691080) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458746027) (lf 130857454354536) (lf 131404458746027) (lf 131404458746027)) (lf 1794263) (lf 3457393)) (node (node (lf 7600842271574581174410) (lf 111060204273678) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8120639541) (lf 6376087631) (lf 7379535391378320605224)) (node (node (lf 102814874558603) (lf 882795691481792534) (lf 102814874558603) (lf 102814874558603)) (lf 1515697) (lf 132507057856721) (lf 9372062999808240975958)) (node (node (lf 1384489) (lf 111061009580058) (lf 1384489) (lf 1384489)) (lf 1679437) (lf 3408153) (lf 141303083204644))) (node (node (node (lf 7453250302387237781643) (lf 130853293326344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 15839346738) (lf 3288702993) (lf 3288702993)) (lf 65426780905495) (lf 3416479)) (node (node (lf 188437) (lf 765696608980647956) (lf 188437) (lf 188437)) (lf 103916399583387) (lf 663585) (lf 9372026949020989390894)) (node (node (lf 121506572230797) (lf 13557383190) (lf 121506572230797) (lf 121506572230797)) (lf 116561655931012) (lf 113643749955258445145505848) (lf 1157552656710696968)) (node (node (lf 128105521160357) (lf 111062084255780) (lf 128105521160357) (lf 128105521160357)) (lf 130306960629901) (lf 3260711) (lf 17248911530)))) (node (node (node (node (lf 13221798021) (lf 141300532674630) (lf 13221798021) (lf 13221798021)) (node (lf 1351112876781576204) (lf 882796790993535014) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 122609439662223) (lf 3162439)) (node (node (lf 6346382602072256233604) (lf 111059802177544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 15839346804) (lf 64324987412501) (lf 64324987412501)) (lf 16711885001) (lf 7896017195049270280216)) (node (node (lf 117110136283269) (lf 1044916484390141972) (lf 117110136283269) (lf 117110136283269)) (lf 12684992669) (lf 1621361843598065704) (lf 9372062982216054931510)) (node (node (lf 270365) (lf 129755660206102) (lf 270365) (lf 270365)) (lf 114912455614661) (lf 2105473) (lf 141297177231380))) (node (node (node (lf 84122371432583) (lf 666607514997129224) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488437388) (lf 1044942877098836036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448521) (lf 3440993)) (node (node (lf 113809185431687) (lf 129751767728140) (lf 113809185431687) (lf 113809185431687)) (lf 65424633258007) (lf 8389369933) (lf 7895963155152276619294)) (node (node (lf 84628054252200188107194376) (lf 93468823339030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 17114325151) (lf 139654084812974) (lf 9371900864724097204300)) (node (node (lf 98967590576260) (lf 738675009203240986) (lf 98967590576260) (lf 98967590576260)) (lf 8560226109437932765320) (lf 3383707) (lf 1157516374034399258))) (node (node (node (lf 7379454317793767399558) (lf 765702105733562376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 891820483057057842) (lf 131403384938639) (lf 131403384938639)) (lf 12544200349672429617172) (lf 3252619)) (node (node (lf 9346855575561) (lf 693635708220522516) (lf 9346855575561) (lf 9346855575561)) (lf 12416639145) (lf 14967070935) (lf 9371864816135868874792)) (node (node (lf 120409073901723) (lf 129753378226198) (lf 120409073901723) (lf 120409073901723)) (lf 9445588753034933305504) (lf 9445818464106941382832) (lf 9298276037806919712880)) (node (node (lf 57727112224777) (lf 84670180376602) (lf 57727112224777) (lf 57727112224777)) (lf 12249052440094493409292) (lf 3391773) (lf 141298384650278))) (node (node (node (lf 42334217707533) (lf 891787497708077064) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 129757942186034) (lf 7583703057) (lf 7583703057)) (lf 14967038151) (lf 7379454313390888255504)) (node (node (lf 417815) (lf 6125057704176870785044) (lf 417815) (lf 417815)) (lf 104466222637210) (lf 1827025) (lf 9371864822732938641460)) (node (node (lf 8117414157133615939732) (lf 107756703334422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 179226167279687) (lf 140754200232120) (lf 1157506477490077708)) (node (node (lf 8560118009301034123428) (lf 93469495181348) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8707854109071898083468) (lf 3457321) (lf 13556400161))))) (node (node (node (node (node (lf 1138823) (lf 17248927794) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 129753378340900) (lf 102816082665643) (lf 102816082665643)) (lf 131405666967755) (lf 3473717)) (node (node (lf 95118293049483) (lf 74774575726600) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686313) (lf 15838658610) (lf 11879686313) (lf 11879686313)) (lf 5973385289) (lf 9371900831738748370960)) (node (node (lf 5704687637) (lf 8560036929110215540756) (lf 5704687637) (lf 5704687637)) (lf 4094074925) (lf 1777873) (lf 9150422830154240180278)) (node (node (lf 52231030431767) (lf 15972319254) (lf 52231030431767) (lf 52231030431767)) (lf 118211393151111) (lf 1024059) (lf 141296773808142))) (node (node (node (lf 11208351879) (lf 141303083761768) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059301) (lf 130853024186406) (lf 103915460059301) (lf 103915460059301)) (lf 8781650092566125297806) (lf 3342663)) (node (node (lf 7527046286980976582788) (lf 765696608443777036) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 101716973625493) (lf 14832853195) (lf 9372062965723380514840)) (node (node (lf 7822230220957885309060) (lf 1062957274131628052) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228309023) (lf 136355079848104) (lf 9371927876426256826426)) (node (node (lf 1319065) (lf 15973564438) (lf 1319065) (lf 1319065)) (lf 128107668906183) (lf 2105597) (lf 17248370710))) (node (node (node (lf 110512261111943) (lf 747672307484508168) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221931) (lf 111063963353158) (lf 131403519221931) (lf 131403519221931)) (lf 14027432081) (lf 3178857)) (node (node (lf 96217938911367) (lf 891790796242731022) (lf 96217938911367) (lf 96217938911367)) (lf 12349530278) (lf 14832853149) (lf 9371846796239801221150)) (node (node (lf 972878685320454280) (lf 1044919782924828694) (lf 972878685320454280) (lf 972878685320454280)) (lf 1564861) (lf 1657395039200673840) (lf 9372026966613175435342)) (node (node (lf 100617059377319) (lf 1044928582373933082) (lf 100617059377319) (lf 100617059377319)) (lf 113813212455051) (lf 3195149) (lf 141303083122714))) (node (node (node (lf 13624254603) (lf 747672308289945608) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 107760058925106) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14832804037) (lf 3424633)) (node (node (lf 82209907429036952849055752) (lf 891794094777614356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711622837) (lf 17114587351) (lf 9371765739143089799212)) (node (node (lf 15944730714125) (lf 891803990382395414) (lf 15944730714125) (lf 15944730714125)) (lf 117111747322053) (lf 68727329169461) (lf 17247928353)) (node (node (lf 92919941079177) (lf 130857722658842) (lf 92919941079177) (lf 92919941079177)) (lf 130305886871749) (lf 3178789) (lf 141298385190950)))) (node (node (node (node (lf 11074084997) (lf 141300801765444) (lf 11074084997) (lf 11074084997)) (node (lf 102266259734699) (lf 8560172045895129923620) (lf 102266259734699) (lf 102266259734699)) (lf 122609439695047) (lf 3473729)) (node (node (lf 95117487743109) (lf 1071965572092706824) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686377) (lf 129755526381636) (lf 16174686377) (lf 16174686377)) (lf 14564384981) (lf 6715317487938654404632)) (node (node (lf 86321931657349) (lf 111062084124692) (lf 86321931657349) (lf 86321931657349)) (lf 12685107381) (lf 1908841) (lf 9371873831031705026614)) (node (node (lf 122606218076303) (lf 1044942872669356054) (lf 122606218076303) (lf 122606218076303)) (lf 117661167575174) (lf 745531) (lf 1157552657113350158))) (node (node (node (lf 1122313) (lf 17248911476) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 13557383218) (lf 130303739125901) (lf 130303739125901)) (lf 5436465169) (lf 3424597)) (node (node (lf 43433863553039) (lf 738667312621846540) (lf 43433863553039) (lf 43433863553039)) (lf 103366442524820) (lf 14967070875) (lf 9371765730346996776988)) (node (node (lf 47832447000599) (lf 1062977065341222932) (lf 47832447000599) (lf 47832447000599)) (lf 12819325087) (lf 138554573168844) (lf 9372080998813587701818)) (node (node (lf 160532187643941) (lf 127551268519958) (lf 160532187643941) (lf 160532187643941)) (lf 114912455598217) (lf 3318163) (lf 13557309462))) (node (node (node (lf 92919001391241) (lf 891787497707847688) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105904807) (lf 15973564586) (lf 105015105904807) (lf 105015105904807)) (lf 14698602709) (lf 3285391)) (node (node (lf 6420178585566483398790) (lf 111062084075534) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3825655833) (lf 16980353229) (lf 7379472340983537303592)) (node (node (lf 50029859676187) (lf 747687700647411734) (lf 50029859676187) (lf 50029859676187)) (lf 1548473) (lf 132507192107217) (lf 9372026969911710318676)) (node (node (lf 95668787273862) (lf 93468824092698) (lf 95668787273862) (lf 95668787273862)) (lf 113263389532298) (lf 3440913) (lf 141298654019620))) (node (node (node (lf 11476885643) (lf 111062084026376) (lf 11476885643) (lf 11476885643)) (node (lf 3288719377) (lf 130855171833906) (lf 3288719377) (lf 3288719377)) (lf 121510330671253) (lf 3187075)) (node (node (lf 7674638256168252850316) (lf 130851815997460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1531963) (lf 17114587295) (lf 9371765740242601426990)) (node (node (lf 85837127663781805736230924) (lf 11408916502) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 116561924391109) (lf 1684412239320891446) (lf 1157509775756574728)) (node (node (lf 97318121808009) (lf 7231871364596804927524) (lf 97318121808009) (lf 97318121808009)) (lf 130306155323589) (lf 3162407) (lf 141300533116998)))) (node (node (node (node (lf 13221601413) (lf 141300398456900) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1044925281423130660) (lf 1417261) (lf 1417261)) (lf 122609439694991) (lf 3195205)) (node (node (lf 112711552868493) (lf 129755929182216) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 129755660599366) (lf 1482805) (lf 1482805)) (lf 14564368585) (lf 6715371531134182948888)) (node (node (lf 117110136316053) (lf 882786895388885012) (lf 117110136316053) (lf 117110136316053)) (lf 12685058221) (lf 66527500509225) (lf 9371927874227233570870)) (node (node (lf 8191210140627843104910) (lf 107760058925078) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 40136939708425) (lf 140203773386943) (lf 141297176461332))) (node (node (node (lf 1188972293469110281) (lf 6051198663690790535176) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 6936768500368374268044) (lf 11409457202) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5436416017) (lf 3318163)) (node (node (lf 113809185431691) (lf 882782497342373900) (lf 113809185431691) (lf 113809185431691)) (lf 34638307680295) (lf 8389369947) (lf 9372026939125384740892)) (node (node (lf 13745439023113) (lf 129752305156116) (lf 13745439023113) (lf 13745439023113)) (lf 17114325175) (lf 1135039063399170220) (lf 9372026963314640552008)) (node (node (lf 98967590600869) (lf 738675004639838234) (lf 98967590600869) (lf 98967590600869)) (lf 128107668906121) (lf 3482023) (lf 17248927766))) (node (node (node (lf 6198790635083801870468) (lf 765696608175341576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384971407) (lf 15973843114) (lf 131403384971407) (lf 131403384971407)) (lf 14631485652) (lf 3482023)) (node (node (lf 7600842271574581174406) (lf 129751901945870) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8120639529) (lf 6376087583) (lf 8855274917277769089064)) (node (node (lf 120407060603019) (lf 891802890870751254) (lf 120407060603019) (lf 120407060603019)) (lf 2105529) (lf 9445818464107210014928) (lf 9372026973210245202010)) (node (node (lf 22542605918217) (lf 1044919782925025306) (lf 22542605918217) (lf 22542605918217)) (lf 44535388872717) (lf 3424537) (lf 141303217422372))) (node (node (node (lf 1155085) (lf 93467616116744) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 15973564466) (lf 7583703085) (lf 7583703085)) (lf 12617996333166656798742) (lf 3441021)) (node (node (lf 221205) (lf 693635709831168020) (lf 221205) (lf 221205)) (lf 105015911211163) (lf 106390194915959185433296928) (lf 7896026217641687826484)) (node (node (lf 121506572181645) (lf 127554758180886) (lf 121506572181645) (lf 121506572181645)) (lf 116561924366468) (lf 113643749955257345633878072) (lf 141303082975240)) (node (node (lf 128104447385737) (lf 1044928583045021732) (lf 128104447385737) (lf 128104447385737)) (lf 8707854109071898132676) (lf 3309863) (lf 17248370804)))) (node (node (node (node (lf 7231862348606289805445) (lf 141300532691014) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068316686594672459788) (lf 891803990382493734) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 131405532684431) (lf 3211591)) (node (node (lf 7526974222789667537028) (lf 130857722511368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 15839346806) (lf 64324987297813) (lf 64324987297813)) (lf 14564270233) (lf 9371765728147973521432)) (node (node (lf 810733705035423876) (lf 129752304599060) (lf 810733705035423876) (lf 810733705035423876)) (lf 16980091053) (lf 132506789159081) (lf 9372080996614564446262)) (node (node (lf 270361) (lf 130855171833878) (lf 270361) (lf 270361)) (lf 119310502125765) (lf 1056893) (lf 88521021014038))) (node (node (node (lf 92918464454791) (lf 8559955857719852957704) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 129755526807620) (lf 1433647) (lf 1433647)) (lf 16174948559) (lf 3473761)) (node (node (lf 96217938927759) (lf 891789699952721932) (lf 96217938927759) (lf 96217938927759)) (lf 65424633159703) (lf 8389369885) (lf 6715425577628246376478)) (node (node (lf 101715094446217) (lf 84665750994966) (lf 101715094446217) (lf 101715094446217)) (lf 9371806279240076607646) (lf 131957436039342) (lf 9371927886321861476428)) (node (node (lf 1368103) (lf 747682203894595610) (lf 1368103) (lf 1368103)) (lf 8560262138234951729288) (lf 3178761) (lf 88521021210650))) (node (node (node (lf 7379454317793767399556) (lf 738665109035188232) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458745999) (lf 111063828299826) (lf 131404458745999) (lf 131404458745999)) (lf 12544308438262711230484) (lf 3277175)) (node (node (lf 44531361882121) (lf 738671705165316116) (lf 44531361882121) (lf 44531361882121)) (lf 12416639129) (lf 14967070927) (lf 9298239969427482083368)) (node (node (lf 981871590655615114) (lf 130852889853974) (lf 981871590655615114) (lf 981871590655615114)) (lf 1613893) (lf 9445818463007429755056) (lf 9372063014101892137072)) (node (node (lf 89464347826477860678582280) (lf 1062957274534281242) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 114912724082885) (lf 3473693) (lf 1157532867514368038))) (node (node (node (lf 42334217805837) (lf 111059801620488) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 130857453813810) (lf 11879702701) (lf 11879702701)) (lf 122060287959238) (lf 7896026197850478526480)) (node (node (lf 417819) (lf 765702106538868756) (lf 417819) (lf 417819)) (lf 855787295844155546) (lf 2105567) (lf 9371900851529957670964)) (node (node (lf 8117414157133615939724) (lf 108856349179926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 179226167328839) (lf 1040509) (lf 141296639590412)) (node (node (lf 8560081976655523119240) (lf 882795691481907236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695823) (lf 3391789) (lf 13557309490))))) (node (node (node (node (node (lf 9262121092) (lf 17247928370) (lf 9262121092) (lf 9262121092)) (node (lf 96218878664843) (lf 130852889968676) (lf 96218878664843) (lf 96218878664843)) (lf 114912858300559) (lf 3350935)) (node (node (lf 112710479093899) (lf 1062957273326321672) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686289) (lf 15972876338) (lf 11879686289) (lf 11879686289)) (lf 8120901717) (lf 9372026932528314974224)) (node (node (lf 29139004497941) (lf 93468420882452) (lf 29139004497941) (lf 29139004497941)) (lf 8389107765) (lf 2105561) (lf 9371783759039157452854)) (node (node (lf 86441664369572614550798350) (lf 7785037846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 117661570236615) (lf 8389353531) (lf 1157509776159227918))) (node (node (node (lf 13355835527) (lf 141302814376040) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 130857722757158) (lf 95119232770189) (lf 95119232770189)) (lf 8781650092566125265038) (lf 3391821)) (node (node (lf 1171471) (lf 6125057699778824273932) (lf 1171471) (lf 1171471)) (lf 103915996881045) (lf 14832853147) (lf 6715326497336932417564)) (node (node (lf 2080579607) (lf 1062958373643272212) (lf 2080579607) (lf 2080579607)) (lf 4228243487) (lf 1117024664621220008) (lf 9150666026733141884986)) (node (node (lf 1319057) (lf 13556940822) (lf 1319057) (lf 1319057)) (lf 119310502125705) (lf 2105593) (lf 10804936726))) (node (node (node (lf 92918464454789) (lf 93467615346696) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318524477583) (lf 130855172653126) (lf 97318524477583) (lf 97318524477583)) (lf 16174948553) (lf 3211625)) (node (node (lf 113810124955783) (lf 765696608577994766) (lf 113810124955783) (lf 113810124955783)) (lf 104465954168998) (lf 14832804045) (lf 9371864810638310735902)) (node (node (lf 7969822190145161560200) (lf 129752707055638) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1564857) (lf 1657395039200477232) (lf 9372062995410194464846)) (node (node (lf 96218610196615) (lf 129753781846042) (lf 96218610196615) (lf 96218610196615)) (lf 120410282221707) (lf 3293453) (lf 141297579884570))) (node (node (node (lf 10403045515) (lf 93467615576072) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 111063962533938) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14832803989) (lf 3449251)) (node (node (lf 79724190736521) (lf 111060606697492) (lf 79724190736521) (lf 79724190736521)) (lf 12416524441) (lf 14967038111) (lf 9371864818334892130348)) (node (node (lf 85835946946058649289785356) (lf 111061814788118) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 112713432342661) (lf 69827109511255) (lf 1157502079175065608)) (node (node (lf 128104447402149) (lf 129752707792922) (lf 128104447402149) (lf 128104447402149)) (lf 112713566560397) (lf 3195173) (lf 141298385207334)))) (node (node (node (node (lf 13221568645) (lf 1157552660737228868) (lf 13221568645) (lf 13221568645)) (node (lf 95669055742090) (lf 129755929411620) (lf 95669055742090) (lf 95669055742090)) (lf 131405532717255) (lf 3506497)) (node (node (lf 112709673787525) (lf 891787500795248648) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686353) (lf 111063962910790) (lf 16174686353) (lf 16174686353)) (lf 14564384969) (lf 7895909108658213191704)) (node (node (lf 99516339658901) (lf 1044928581971279892) (lf 99516339658901) (lf 99516339658901)) (lf 12685107373) (lf 66528037642313) (lf 9371900852629469298742)) (node (node (lf 122608365592731) (lf 129755525971990) (lf 122608365592731) (lf 122608365592731)) (lf 117661570228358) (lf 14020102025498824769596) (lf 141303083024398))) (node (node (node (lf 22541666230281) (lf 17248911478) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577765) (lf 127554758180914) (lf 130304007577765) (lf 130304007577765)) (lf 7583965261) (lf 3359063)) (node (node (lf 1216014783430770703) (lf 747674507313201164) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 101167217803412) (lf 122610245001371) (lf 7822320292945868685340)) (node (node (lf 5838921751) (lf 1044916485195890708) (lf 5838921751) (lf 5838921751)) (lf 17114325179) (lf 138554573168812) (lf 9371864833728054919240)) (node (node (lf 160532187676709) (lf 15973842966) (lf 160532187676709) (lf 160532187676709)) (lf 128107668906181) (lf 3350935) (lf 13557047318))) (node (node (node (lf 110511187435657) (lf 111059801391112) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218744414351) (lf 13557383284) (lf 96218744414351) (lf 96218744414351)) (lf 1761493) (lf 3408241)) (node (node (lf 7600770206283894702214) (lf 882783596854001678) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8120639543) (lf 14832738461) (lf 7896026211044618059816)) (node (node (lf 102815008792731) (lf 93469494509590) (lf 102815008792731) (lf 102815008792731)) (lf 1548465) (lf 132507192107185) (lf 9372062998708729348180)) (node (node (lf 100066833784966) (lf 882790193923768346) (lf 100066833784966) (lf 100066833784966)) (lf 119860459298954) (lf 3457297) (lf 141298250432548))) (node (node (node (lf 13624369291) (lf 1044928581165973512) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 108859570569266) (lf 7583703087) (lf 7583703087)) (lf 990910679573102740) (lf 3219847)) (node (node (lf 7674638256168252850312) (lf 81371645263892) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228341811) (lf 778321) (lf 9371846805035894243374)) (node (node (lf 86322065875085) (lf 107763548586006) (lf 86322065875085) (lf 86322065875085)) (lf 954875284611965060) (lf 2039929) (lf 1157532865501102088)) (node (node (lf 128104984289445) (lf 93469494624292) (lf 128104984289445) (lf 128104984289445)) (lf 130306960629957) (lf 3211559) (lf 17248633002)))) (node (node (node (node (lf 11074183301) (lf 1157552660871446598) (lf 11074183301) (lf 11074183301)) (node (lf 33538124849165) (lf 130857722740772) (lf 33538124849165) (lf 33538124849165)) (lf 131405532717199) (lf 3293509)) (node (node (lf 95118293049477) (lf 130855440809992) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 130857454616680) (lf 29140480991253) (lf 29140480991253)) (lf 16711885013) (lf 7895963151853741735960)) (node (node (lf 117108525670533) (lf 891794094777843732) (lf 117108525670533) (lf 117108525670533)) (lf 12685058205) (lf 1621361844068098088) (lf 9372026953419035902006)) (node (node (lf 999903581619609742) (lf 111063962533910) (lf 999903581619609742) (lf 999903581619609742)) (lf 57729259986953) (lf 140754603065566) (lf 1157552657516003348))) (node (node (node (lf 1188989886728896521) (lf 6124985639985762959368) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8707709976289488486564) (lf 11409473586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7583965201) (lf 3375457)) (node (node (lf 87420906365063) (lf 891789696731332620) (lf 87420906365063) (lf 87420906365063)) (lf 30239992635415) (lf 6241820749) (lf 9372062967922403770396)) (node (node (lf 84628054252200188107210772) (lf 738675003700232214) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12819226783) (lf 132507191861423) (lf 9298276015816687157320)) (node (node (lf 94569275629700) (lf 1062939682347974682) (lf 94569275629700) (lf 94569275629700)) (lf 8560262142083443769540) (lf 3514795) (lf 17247928342))) (node (node (node (lf 7379454313395251101828) (lf 693629112761401352) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 15973302388) (lf 105015105872015) (lf 105015105872015)) (lf 1744981) (lf 3506545)) (node (node (lf 7600842271574514024582) (lf 130851413573646) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8120639513) (lf 6376054863) (lf 9150422822457658785832)) (node (node (lf 120409073885339) (lf 111061680554006) (lf 120409073885339) (lf 120409073885339)) (lf 2105521) (lf 9445818464107210014896) (lf 9372063002007264231514)) (node (node (lf 57727112241189) (lf 129752707252250) (lf 57727112241189) (lf 57727112241189)) (lf 12249052440094493409292) (lf 3473689) (lf 141298250973220))) (node (node (node (lf 24740957921293) (lf 93467616133128) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670225) (lf 13556940850) (lf 3288670225) (lf 3288670225)) (lf 12618104422856315822102) (lf 3506557)) (node (node (lf 417813) (lf 1062934184387100692) (lf 417813) (lf 417813)) (lf 855787295844155546) (lf 1827037) (lf 9371765743541136310324)) (node (node (lf 6936696433977169445004) (lf 15839084566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1630279) (lf 136904835801273) (lf 141296371925000)) (node (node (lf 128105521160329) (lf 129753781927972) (lf 128105521160329) (lf 128105521160329)) (lf 8117504253868195217548) (lf 3326247) (lf 17248370806)))) (node (node (node (node (lf 9597689991) (lf 141302815080552) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 111061814886438) (lf 97318390292645) (lf 97318390292645)) (lf 131406606491791) (lf 3227975)) (node (node (lf 7527046280383705464964) (lf 93467883782156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337380) (lf 15973564532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16711884953) (lf 9371846792941266337816)) (node (node (lf 954848893111279748) (lf 130851816226836) (lf 954848893111279748) (lf 954848893111279748)) (lf 16980091037) (lf 136355549880520) (lf 8855337977568157040698)) (node (node (lf 270353) (lf 108859436351510) (lf 270353) (lf 270353)) (lf 128106595147973) (lf 1056889) (lf 141298384551958))) (node (node (node (lf 110510650499207) (lf 1062930885046861832) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189316623) (lf 130855038435396) (lf 26941189316623) (lf 26941189316623)) (lf 14027448465) (lf 3490145)) (node (node (lf 113811198713999) (lf 765693310043062286) (lf 113811198713999) (lf 113811198713999)) (lf 104465954168998) (lf 14832853205) (lf 7896017198347805163550)) (node (node (lf 119307280490633) (lf 882790193923571734) (lf 119307280490633) (lf 119307280490633)) (lf 516145) (lf 1144046262788145326) (lf 9372026965513663807564)) (node (node (lf 161631296618535) (lf 93468823535642) (lf 161631296618535) (lf 161631296618535)) (lf 8560262142083443769480) (lf 3211529) (lf 1157532866709061658))) (node (node (node (lf 9597722763) (lf 7231862342004387381256) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1044942872669356082) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 102762974726248130400518164) (lf 3342711)) (node (node (lf 82208726765350394861289480) (lf 747678904554274836) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16711622839) (lf 17114587355) (lf 9372026945722454507560)) (node (node (lf 981886983818403978) (lf 93469628743702) (lf 981886983818403978) (lf 981886983818403978)) (lf 178125984563269) (lf 68727597867093) (lf 9372081028500401651824)) (node (node (lf 89464347826477860678565896) (lf 1071965573300666394) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 130306155323595) (lf 3490077) (lf 1157533967026012198))) (node (node (node (lf 1207006484530069517) (lf 1044909887320375304) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879702697) (lf 127551134302258) (lf 11879702697) (lf 11879702697)) (lf 5973401685) (lf 9371765723749927010320)) (node (node (lf 1220629) (lf 738671706104954900) (lf 1220629) (lf 1220629)) (lf 103366643761306) (lf 1810649) (lf 9372026952319524274228)) (node (node (lf 8117414157133615890572) (lf 13556400150) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 118211393167559) (lf 8523849819) (lf 141303083008012)) (node (node (lf 8560118005452542083208) (lf 891802890870865956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535523106831) (lf 3506477) (lf 13557047346))))))
set_option maxRecDepth 524288 in
private def p20726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c38e859b0a060d641a886ed0da20b5413c81df01fe113c27985750cc619942d885b30ce219442a484f1086e163c33f830b012a2aca279c1df01fe168c2d3871b0a0e0d641aa848b02861a72227c1df01fe16942d185a70e361c741aa83510ac20ab437b41df8b46169c38d86ed0da20b542d485a50a5a14bc396871d0b36141c1ac83550c7e1c3c5858669089e15d42b086f703be13cc2eb867f005e1a7408a81468baf14241ac8357162113ce2d485a70a421dca0efc5a30b521c5c13c85a70e360b54396859b005a077c2fc85fb0b6616d432885d70a9213cc219843702761c2433f804f0d39113e2cd85a50b461c742d3871b0e5a1bb436882d50c7e1c3c240844f0e2119a62d185a90e2e09e42d3871b05aa1694296852f0e5a166c284835906ae199433485b30b6a19442fd854903be10dc016867f16230254078463f8abe121c25c857508ba18fc3314b0b8dda16a42d2852d07a614bc10a872d0b46169c38d871d0e1e2c3c3cb8469104e203c2b08b0b06c52c3e2d38b0d8b521482585c6190bd606ba582cad103812c0e2f48ae18c6a185a376c5a30dda16a42d2852f06aa2b842d185a70e3616a42d2872d0e3a2bfe2b0851f104d1bb62d485a50a5e168c2d3871b0e3a0d5439186f70ac21fd42d485a50a5e0d5c1aa8abd045a1bb43c08045160600940fc4ae18e461bda396c5a30b521c5c2d3871b0a221b4428685a50e3a0d5c1aa852f0e461bdc2b0872d15c2080a396c5a30b4e1c6c2d2871d0b521c5c28886d106aa14bc39186f70ac2201c2878709008a012c029872d15c32af43fa472d8b46169c38d85a50e3a1bdc2b087d7052e1e6c08e8007010a1bb43fa41018b4a168c38e85a70e361c3c2af85a90e2e143c38485110da2011402986ed0e5a04840804ab382fe1ab2386c70d09b21b0a38ac5a90b4a14ba080c79b0b460d44281835902fe1ab438381010d391c1e283835906aa050a376c5a30a060d641aa83510dda1c1c03680070e2a1e6c0bf8ab30d591c5640d85a30a12141c00580190eee20541dc83950e111c1e3e387810b46140c1a8835902fa1ab40b2879b0f8e168c27e835906ae0d541a8834b0f6e064c36181810f2601a4003800b15c21c9434e46ed8f02168c284850306b20d5c1a887150f8e05f43568aff000e01a43c98aef01da1b0c33f814b00ee02a438386e5040a1bb257fc7150f8e1e042d1850306a20d640be86ad02ca1e6c28483570006002c00c80f1160619fc03c870b07ee1044068824f15fd1c562d1850306b20d541a887150f3605fc3568b05000e2ace55987d705661bdc14b88069567168c283835906aa2acc006870f028e042434e47158292168c2d2871d0eca166c07f87150d5a12f41858b0982d2177c2db86770b1d2c1e03680068e2b168c0b78781160e1c540868ae10d391c562d285a30e3a001c0a981550e0e161c38a4ae18f02168c284835906ae0d5400580170eee03c4581867f005e1b440fc8ae1049e1fd2583c023004e2c0a582c06d0fe92c0e3c985a30a120d641ab877701de036c33f4b0186a20d2c17d4aff8b46141c281835906aa0d4457f800d002e2acc00981470f3605fc387869d02121ab257fc7e5100e168c1ab835506a21f5c15586f7052e1e6c005877703f207543684afd80ce058257dc5a90b4614e257cc5090a0e005400483c0959b00dc2f685bd8cda16f22fbc5f7159a0dea57bc067000d2bd62d485a50a592bce2d184e90a151316262815502f92bc614281b103f12b5e240859f059e0c8c2b483430ae62b5c3054ae788822b9a307c60f02d92b6e27e85a315b52bbe1a584fd0329054e0a9800695cf0d941dc4add887613745738add0a160f0c576c49506e915762d484470ab92bae1b284c707ed2ba62d4855c95cf12fc260837495cb0f0c2114add88762b742854ae389661152570c1d103f12b7e0d8820295bb0e7421143818702001a56dc53b084d2b66030809a8c8716e43214ad78b661992307c4f50bb619cc31c41678c1e059a320c1a3099e02640be445b88b618e431fc6730c5518a62db863f09e917fe25d821d07b617fc32086288eb3080401483be8e5b0a1418a81b104691c960d285c90a0e0d6a391c1b1062a0aaa0a0c1a502811b5e1b283c08c1f177c1a185b70c1d1b5619482f68cb70a940f181b88c3f12642e44145834a12740a245c9834a0512057c0af0b92187a2cec30b0b3917c605785f10b93196c2e4459d8b3a12f41a1816d0c1219cc2ed46558686194c32a860c8b1b19cc327458b873e0e1a2c2c005071d160e2d285a30b0616142c5858d0eb11b4e2d485a70dae1b4c28786d48b0716942d187230e4a160c39647238b1215f43914ad58c6a188a569c1bf035a2b462f285ec956b017c55a45af8b5e17da567c5f706fa2b362d786248f93202407e87c8959716a42d3851f0a420e440e98379037e188c31a85f49593003c1b84ac7801e001a562c017000d17ae2d785ea958716a42d28ab8958300541f38374957b16a42d28abc957f01ec3bf4abd845214ba55dc39f0a3d2ae61f2852c956f075c0d64ab5802a001a085c10b0f352ace2838503002e006c23746018bde1802558c2b70f71179633685e4955f00642348122955b017c555c027000d2aa63368612954f0af40e04aa5803e001a30ec66f0c3917be33785ee954716a42d182510a75) (ReplayFast.packedGroup 6 0x209428785110e5e1b6c388820300a2012c341869d0d6616343f98b0702f9163604f806300ca0184361429f8db6144438688008367169c2d187410b521cfc0d986db0a222bd441285a70b5214840d9c1b300ea06a42d185a70e8216943a185a90e7e166c14f872f0866143c2b986e703622bfc37d457384ea0c2410e854905df16342fe429f836601d40d485a30b4a1d0c2d4873f05de00b40288683033e09ec21b80e50b9616c42fe829f0df606c4373830904390a7e2d182ef00a61a8402886830b4e1d042d287430ac20a7a177c1b300262bd42d185a70e8216943a1850706b20d5438785610abe1bec39d81b10eea029408c82ee814b14241ac8357014a028c02f80ee85df051c3cc85730d410a7e2d385a30e820b4c2d28743060e16a439f827b033e06cc00981a90b36140c1ac835109161c6c07f81070d6605ec030873d0b62180c14f82ef0686182c2d986650e390bbe2d186f10d8e053c17787208de3168c1aa834b06420c9c19287210de2026c0a981c7057d1cf62d385a30e820b4c2cd86630e3b15d42868711000d1c6e2d385a30e82122c16985a50e860c1c2d4873f086e09ec0cf81b300ea06a42cd84fd06b20d2c15186030b62172c2e9860901c604dc1a180a70306065c36347118a12141c1ab8355008a1d620d9c1b30e1f2bd441641b38b46169c3a085a90e7e1c3c287872f0a221b6c388868315ea16943a1850306b20d442b0855f0df61cec0d881b30dce1a74359811902fd1c46284835906ae0144078470f95ea169c2d187410b4a1d0c281835906a21c4437d870f0e361acc0bf882d0232157c39d470f961e1c3a38dc5a30e221bec3878af50a120d641ab81b1036607d437380f10d3a1a0a38bc5a90b4e079c290471195ea169c2d187410b4a19a43a1470f95ea2092386c0f70f2d1c2e01280068e130d7c58181aa8def176c33985d28dcb16d432946d1804a03ba361c5a30b4a1d0c28184fd06a20d2c17e84b30e42161c39e46ad86ae0d4411d8063046d1a760b1821500ee02943bf467f8ee21dbc1c987728bf700f400343db86ae0d540fd8201001a2a921b4c5a90b4e06c429341df83ea06da0b5c1150e0d026e04d810103be168c2d4871701361c242d3871b0a1e2092080c5a90b4e147a04dc1df0b46169c38d85a50e3a026c38780bd8abe20b204dc5a30b521c5c04d870b085e169438e84bb020200b40ef85a70e36166c28485070a060d641a885fb06ba02f41df850d02d60da433f827b0a92193c2d8862707b601d403c86ad02fe046437b86698ac220b21b4c5a30b52040401681df0a120d641ab80ef017202ec29f882a82d71424080802d0a0e02f41df850d0bf60da41ae85a30b521c5c04d870b085e169438e84bb0b360d641ab816b00ea0f6c31385b10c9e152413d867f156a03ba1ecc1b1056502f62fd836906ba077c2d185a90e2e169438e809b0e161d8c21784bb020200b42d3871b0b360d5c1aa839f0cd2209428886d1040207440b580750d860f6c1ec86270b6218e432784f5017a19fc13d8546817b168c284835906ae03bc05f80bd0e1905ae2d1809b0e160404016850906b20d5c078816b0cfd17ee2d1809b0e16040401681df0a12141c1ac8357077219a42fd869d01e21dfc33f807902d6045c356469d8bf61b0c34e45fb820200b428385a303be0d641aa85fa8d87168c0ef835900c2017c57787c50f1e1b0c0c087b28d3b0044080802d0a0e14241dc80070cd3168c080802d03be13f41ac835706aa0d441a580270706065c39287b30e221b0c095869c8137040401685a90b4e1424283809b0cd20d9429083c08cd316942d1871d0b4e1c6c387855f03be20b204dc1df013620b22fdc799028e1a742b9c1350f65151600880068137040401681df0b46169c38d85a50e3a1424283850306b20d5c1aa855f0ac21c3c37b836515ce11bc08c83f507f600440328007004e00a40778af101350f662d185a70e3612043888383000d04060ef87750b4616a438b85a70e36151428886d10b4a1c743348053008a0144025869d0cfe067421b81010e1612ec0b5807501ca172c2d8862707b105ae2d181df0a060d641ab83510efe01e403d86ad0dca05f458382388203168c2d487170b4e1c6c2a285110da2014433f80530d3a012c02285fb0cd2077c284850306b20d440b583fb07f20d942b981010dca01dc3568ab382fa206603780068ae716942d1871d0b4e1c6c387855f0f0105ae2d185a90e2e10dc2d3871b0916067403a80e50b9617342e785b10b6616d42ed85d50c1a18f409c816b0d5a0616043800682d716942d1871d0b3613f41ac834b097a0c2c27a816b068606140a481930d8515160ef85a30b4e1c6c2d487170b4a1c742cd87750cd2151432885b30cca17ec2b9870f0abe121c2ba45738b46169c38d81df0eea17ec41283a90766204440c839108ae15cc240837b0e5b0d84376caa90c3517ee16a82d70da2014c34e457383be1dd441283b30b4616a438b86690a8a19442d986650baa1d8c2d3871b0b4a1c742cd85070a0615d42b985610bf611bc37b8139022a1a722a2c5a30b521c5c2cd85448cd309e413d86d100a219fa31fc50706aa17222fdc1df0b46141c27e88250752206423e84730e2113ce183858e889f0c2c25e85750b1e198c339867083bf16a42d2852d0a5e1cb42d185a70e36)) (q (ReplayFast.packedGroup 6 0x168c2cd850909fa0d6457784230d961d1c26c80ab09ea038c242863c8227061400285a70b46166c284850306b20d5c1a883f702fa0524019811301da0f443a3868902a2055c365872b09b202ac19084f5030e056431b41138b46169c2d4875d0b3613f41ac834b07861d5c089868904f6151c32985b50c7a13d426a81970d9500ce2d485a506aa007c012803315e214ba089c50906b20d5c08941858b46169c2d4875d0a120d641ab842b086e1c343a3868907d6044e05d80ec821f2bd4089800b021e115c284850307ee140c1ac83511566047a089c5a30b4e1a94284850706b20d5c1dc8739021e03c43448031056a19fa087caf50022061422b811e821b03042d385a3009e2bd425c80ff0a12140c1ac810d0d6e0c2c08785650e02044c2518007078a1b2c21985df07ee02240418ad900be2bba219c0ff0a12140c27e8359069600b42ee8193078f01bc1fb43c58b4e168c284850306b20d5c219802d0bba0fdc03783c7078a01ac3c3874701da02ac34445dd8b46169c2d4875d00ea0224041816d0dd61a242ee8275086e0394242c5b50b9d10ce2d185a70b521d742cd85090a0e140c27e83b90e72121421985df07ee01d402f860f084613643a345df8b4e168c283850907721ce403783c70f7e1f041ca876c89470d5c1aa835106961c942d185a70b721b2c00286b70a1213f400f86770e8e108c1e183eb02ba128a2dcc50709fa0d641aa834b0b92007c0cb44a38a12140c1fb85a70b46177c36586790e8e0f0c3ab814d09aa05a42f084a30b7218ca33cc35706aa0d441a587250cef168c2d385a90eba00ec00f804300821a2439c86e30a4e02ac289878c8bbf13f41ac834b0325043e2d385a315ea013c08686b70616030425c845701fe166c28485030b1e19dc2db85df02da05a403a83f7021e044c1e38679000d0f1e0a485a70b460d641e3806b0eae2bbc0a686ca821f169c2d185090a0e205440d812300160ee43bb83950e7104362d385a30a12140c1ac8351021a043c38085650cf2001c04383f700de05f233cc81b102a1424283867900860ee233cc5a90b4e168c39c839507261ddc41380410a4d03062d385a30336067435b86a5021e1d942b28700809f2bd422b85a70b4614241ac835700320fc41b986fb018206740cf86a50d12013c078445b8bc6061a060c5a30df6169c060847f0ea6141c27e847c82b319e42f140c18b4e168c37d85a90eba2bd41f2801906ba12e42cd850909fa116c060871b09e9030657a801907ca1bec22b83730e3a169c2d185a90a1213f4060875702b21b2c26c87470842108c0338007019214ea0acc50706aa05640a88007023e010c2e440c18b4e168c28484fd09a613543a386cb0846031c06080068e3b169c2d1850309fa1c7425987568e3b169c2d184fd06b20d2c26a81930d951c6e21584370e1a1d1c3448423016a001a22dc4b901fe116a386c5a30b4e16a43ae850909fa10ac21b87470d1202ec21146fb95ea0f942af88208dcf01c4003467580320dd2316c3090b1e19d42d9862d08b9196633786588db7018457746d18102001a331c67f0732198a359c0130d651b0e00886b380ca001a356cb0306c11a8607886868d3f145436f469d8a221b62341c5090a0e0f042d485a70b461a8c352869f0cd3143c33f880f0cc70e5440b40338b52169c28385090772149c2d187390d4a1b8c019867e8ae716a42d385270b461d7435186df0e6a1454019877285e3202455887e6856b16a42d385090a0e0ee428f410b8ac2042a154c5750c0619cc33141b395ea06cc2d385a30e8216943a182a90cd21bea154c35506a20aaa14fc3b306e1082e1b18b030359025e2d485a703d61482025c04b03662bd42d1850306b20d5c1a8823b0dce1fcc04b86830d3a1acc0be806d000e082c02581b315ea168c1a8835704761b9c3f9850306b2025c341869d0d6605f403680070efe1f4c1aa877501b61e3c01281f90fc6075436d420b90060d541a580210fc60afc3d98167856e026a04bcaf506ae1fcc025850906b203c4076808b80d22a92025c04b03662bd42d185a90b4e140c1ac835706a2022c04b823b0dce1dfc3ba800b02fe1acc03b8683008e0124293409781162bd40048774811706cc57a85a30a0e0d641aa8351005a082c00881470d42025c341808b0d661e6408382b30df5025e2d385a30e820d641aa802d0a0e082c00881470d420b5c245801500ea012c0b3850d15ea16943a185a90e7e09ec21b8031053e1b9c04b86b305521bec2b081070f350aa61a881b306aa0aa214fc59b0ae61524408865106be16cc30b86650b5a15d42f485610359082e016835506ae06cc2d181670db607e4001800115ea1424281835906a208ec07886e70d061fcc3bf807701b61acc3c7817d049e082c0a780cc82cf169c0e98b0d00970a7c0d98af500961ab42d1835106ae08ec008800701fe169c3a085a90e7e1b0c36d85110ec209e416a80750b4a1d0c2cd850906b20bc40a4816f0d6602741858167056a008436842b590020d541a587e1056a1bc615f809a85e3169c2d187410b521cfc36186db0a2220043e18b0105e21c82363c02f0ee50a7e2d385a30e8216a439f829f0d8706cc57a804b0d5a0d441ab823b06aa080c0fd80210b1b0024003404b83662bd42d185a70e8216a439f850306b20d5c1aa83510dce) (q (ReplayFast.packedGroup 6 0x6cc3a287350702060c36f802f0ed600840a74183800216a42d180050702142428384fd008a01341dc80c907ce14ec21040938122168c2d4803b0d4609b413b82730de61b7c37481c701261dac011814f83321e5205ec5a30b521a1c04880050002169c3ae803b0d460b5c24580750b4a1d7c283850304f200c439a8093013e1e6c2af874d06ca11ba049c02d06aa0d5c2d185a9005e1b7c05e81f9035200c439a87110a1a169c3ae82d7091616943af859b01262bc437f856105520a8a05ec5a90b4613f41ac834b004a071c3c181970de602a436440938b4a168c2d4875f0a060d641aa835106160c1c18186b50dfe1ca40bd8af1029e00940e386c90f0602a437940918b46169c2d4875d00761a8c16b848b00ea16943af835506a203fc049834106160c1c18486b50dfe1ba40b781190c8202440d98687086209e40168031005e1cd436f871115e219d401482b4812703fc2d185a70b521d7401d86a305ae122c03a85a50ebe166c1ac80bd09e212f425c84bb0d6a1d340d9816f0232026404986ff0dd21a1c2b08273046e2bbc36481830aea143413c8031005e1cd438886de84f3067409d80e50baa199c2e64183833a199433585b30b6e173430585d901c60d0c0c18136846f141c013801f004a2b9c0808236817b168c2d4803b0d4602f4013802503320202138c74d02321bfa11bc5090a0e0d5c1aa8201077e15ca0ccc5a90b46141c27e8355069611f41638751025a026a05ec5a30b5213f41a58359032e1b2401d86a3017a1d440958080817b13f428385a30b5200ec351834b06b2065c364847d011316a42d1850906b20d5c1c2802307061d1407787350d0e00c40558768810303fc2d185a70b521d7401d86a305ae122c0ce80750b4a1d7c3db81370abe15842e9874d0dfe16c408c85db030a1ad2026c5a30b5214241ab835901de1a1c28384fd085a10d421887450e6a06cc21183e7077101062d285a30b521d7c2d3875d0abe15843a681150dfd00ee1ab835506a20d2c392800900ea16a42d185a50ebe169c3ae850706b20d540a180ff009a001c02080430b7200ec00f86df0a4e044c364868705aa1d843d8878d04ee060c0c0859d0f8605bc35a404d86b20d54283814301fe16942d185a90ebe169c3ae84fd0696017c0cb86c9009a1ad40888087010a1d3429a80bc809b0664030806300ea16942d185a90ebe169c3ae859b06a212f418581850bb616c430480810dd2013436f82d504e20d0c192832101361b54394404d8b4616a4029804d0e6a1a1c13980e0810316942d185a90ebe12f40cc8075030a176c2d885cb00be018c016835706a20d2c04080890d0e06cc21880e504da09dc37986df04be079457a823681c316a42d184350336172c283835501ca00b401880c18b921a8a05bc7eb0fda0e4c3f840338b52169c284850701820ee428f85070a1203041dc803301fe16a42d385a306b20d5c02787350e721cc415f8761104e158437c8119022a046c358868305ae0f1436c827901c21a0407880ef00ea017c2ce8007016e02e436283270ddd0f16060804f0a0e14241dc85a30b4e1ce415f88270ac21be42d485a5021a14ba15fc5030182141c2d185090772013c2d387390b5216941ab83550226080c1008017057e14b429785d7021a08cc34086f907ee15843c080db0f260da6035870a857f169c2d187390eee15c43bc40c18a12141c00c80c1077e061e23483728187030c0648006818316a42d3851f006616a42d385a50b46141c060874f15ce14b20c2c30b02d90306019850d0b52169c2d285a30b36141c290852d0a5e2b9c2eb874d0d0a10dc13d85490c9e19442d885b30ce219940c280c10e9106162d1859b06aa114c3a58723096a1bf40b3c56109e503062d1859b06aa120439186fd0ac20b4c2ba404f8cc619fc4058397101d00ce22b8af5009e00cc2af80c1030a141c28483b90b52168c1ab83550eee205440d83950e6a059c0c386d9056a080a0c3c5a90b4e074c2888527104d059e2d485a5002e001c15f852f03620da40b34185818200cc243855f009e2bd41e984570b5216942848507001606141db8827102a206c0898393000e061c3eb82bf036214ba15fc5090a060d4409181bb01320f1c320418783a612e407f859b06be185c2d685e90c5a06aa0c2c3d3102a206c04b87e50eca14342d485a70a3e14841c881d303ea1f5c1af86130c2e16ac2d685ed0c3617a40e081bf06f606b40d5826b060e2b5a060c0330abe056406041678226209a0acc021021f0d541a587b70fca201c15f816681831c54284835706b20304077804f0a0e00cc22b83550b92043a089c5a90b46044c287869e822716a42d1869d0e69043e0008121056a141c28483b90b461a0c08685730cd21a0407086d8821b0d5c1aa8ade81c3144436340c1800200cc0278af508ae03fc2d485a70b461424283835906ae0d541a8834b014e007c01283b90e4a047c09080c101e21c5457885730a4e19a434086d90a221dcc017868281830d5c1a5835106aa1c9428385090772168c03a809302021a0c10085730cd21a0421b819f090e157c2d485a301820384071803104f61cd2060c4b90b9616c4315845c8067013c57a84b908ae16a42d385a30eba030408686a50912043c000811f02420614089807507d60264049816f0dd61a2413a80330b4e) (ReplayFast.packedGroup 6 0xec2d3875d0a120d641ab80f10d0e02943a680ad0ac21bfc02f818500ee1ba40d8804b0e6a15cc08a80aa809700ec2d185a90a120d5c1ac80f10d0e16943af84bd033600f42d885db00be061403c804b014a1d34283804f0dad017e2d485a3014a1d34284835706b200ec07886870c4e176c2d2875f097a141c28180ff0122017c23740ad8b52168c01e85b10ce216943af830b097a166c2c740918b4616a41ac83550a0e03fc0a386a3020e1bfc2848357007603c434387350ae602440d880770dd102ae2d185a90a120d5c1ac803b01e21a1c2838355028e1dac01886a2814b168c2d486710b4a1d7c18584bd0b4e1d742cd80938abe163a042c5a90b46141c1ac835501fe042404240918b4616a4284835706b200ec07886870b4a1d7c18584bd0336141c1aa816d0ece03fc0188085828e1a8a02fc35d06ca06cc03c843107ad013e2d185a90a120d5c1ac803b01e21a1c01e85b10ce216943af84bd0b4e1d742cd85210efa01dc37481b102ce1bfa01ec5a50b4616a43af830b033600ec2d3875d0a12141c281835906ae174c01e86ff009e1a8c24582d7027204dc01680ff021203c43a68687005e00c436f873500be06a40d886e900ee11bc139835d06ca06cc21885fe80bf0d541a882b2809f141c1ac8355028601043db403d8b4a168c2d4875f0b4e1d742b087b6807716942d185a90ebe169c3ae807500761a8c0ce848b05ae013c37f805f0156024c01e808480bf168c2d4805f0d9200ec3518355069604a4161809a810b001c2d285a30b521d7c2d3875d009e1bfc2b08085010e14d4416408182961ca2027c5a90b4e013c29085a30b52017c364803b0d46169c064875c809f168c2d483550e461ba404883510556079438b81a9018a017c364803b0d4616943af804f014a1d3425c8081017202b2052c5a50b4616a43af86e9061203fc049803d00761a8c0ce80750232001c35a80a5010612f40b683650d0e176c39a82730ce60382064c35506960b0c04d81290f6e1ec42b887b8818b0d541a882ac817316942d185a90ebe0c2402f86c90122169c3ae803b0d460b5c0ce80750b360312027c5a50b4616a43af86e90612017c3648091007a169c3ae803b0d460b5c0ce80750b36142428383c10e6a013c1c580b9018b0714379832704d60d0c30485b10bfa087205cc5a50b4616a43af830900be1b24048803d0b4e1d7401d86a305ae122c0ce859b01360744094832501721a1c1398031068604e430580bd8cce175205cc50906b20d5c05f80ee8127168c2d4803b0d46004c00880150b4a168c2d4809280bf00f402f80070022017c01e85a30b52001c00a801300761a8c2d280938ebe169c3ae85070a060d541a8809281571ad425e8107030a1bdc09b405f86b2017c36d4091807a02ac0488006815b04a404d40ab8b5200ec2d3835706aa004c00481f90ae6148457c409388de0acc3a6810b0dfd02462d285a30b521d7c28184fd06a20d2c031806100ca0bf4044c4b3009b1ca42c38754808b16a42d1853a807b168c2d4803b0d46011401e80b9017614fc3da85a30b52011401d86a3007a009c0128198807b168c2d385a90eba14241ac835701de008c010803f007a044c29381990f6101162d485a7009a0224022851f0b52168c044802106ae0d2c00f8687005a01340228735086a0d540fd809104be008c28480aa812306a42d185a900761a8c0ce80750b4a1d7c11386e9061209cc10c80e50bfa19cc2e54089809a168c2d4868700761a8c284835706aa02240488093020208040e380ab95b602aa049c0050b52169c012851f07b5024602680930b4616a434380910b4e1d7401d86a305ae122c0ce85a50ebe166c281835906aa0d44388850d015a029c01280c90e8a10b406f86f3018a1b2426c80bd067e09cc3748af10dfe158408385750d6a19840bd85bb0292116a05ec5a30b5200ec351819d00ea0d541a580e3017a0c9437840df8b4616a401d86a3033a01d41aa834b04da038c05e83230de103260568025014e0134388850d0b4616a401d86a30d0e022404985a70eba0b5c245819d00ea16943af859b0a0e031c06486c90de60c9c13680bd01c6037c2778431026a06cc0c48ae70bc61d342dd855f0cc215d205ec5a30b4e16a43ae82d7091606742d2875f0b360d542e685cf0b6616d4332860d0aea0d0c2b083090dfe2bc437440ad8b4616a401d86a30d0e013404485070a120ee4002800109fa0d5c1aa834b0156108c56d83e7038e097c04f822703f102ae02685a30b521a1c3a280ab0de614fc0568790815716a42d183570696071c29c82668113001400085a90b46169c27e835906ae0d541a580270052065c10086c90112147c3a8838102561d140558784809b168c2d48687000a000401d86a3033a01d436f802f04ee02f42b9814f0b66173407280df085a029c3a283810099053e13b802f0b46169c2d4875d05ae122c0ce85090a0e17542fc8139029e0efc28681dd037a06620a7c005000216a42d184fd06b20d2c1c080270e8a1da40cb80ab0d9102f62d185a90d0e1b7c13b803b0d4600bc00085a70eba0b5c245819d00ea007c011802100ba02f407285cd0b6617540cc8138817b168c2d485a70a12141c27e8431085a06cc3a2842307ce14841db40938b4616a43438091000a000401d86a3012602f4218842d086a)))) (q (q (ReplayFast.packedGroup 6 0x12c41e8411b86fa04662b686210227193432e410f8042001a054c67d01521b02086c2050a5d042e2f7861481cb03943cf82f105761f6a070c02f0b52169c06c85810da61c9c28a871e81b316a42d385a501b100be2d385a3005e044c07085130e7104261e1852c820f18d41c9861706bd039617882b9057a1ea2071c7ab01f61fe2070c5a70b46044c37140df8f6a03ec40240dd959e070a06cc75b0dba145439940c98fc620bc15c880280bb0e4c1af405b80ba000402d40c7850e03b2062c44b051e03ba060c3bb0a0a0ef205cc43915c902c622084c10a1502b622480ec815709bc2a340a589921642049c1a302fd0226007829e810b13dc27d83f880fb123c271843b0a1501e600b81b880ef17dc0e0405f849e084a027c5a90b4e2aea026c01100c6001a025c0610b1901060058006807b01842a2403b8032001a019c41107a100c63f0882905722002017c02f008205641a8803b0a060d642d185a900661ad40bf802f001605f42d2875f000e054c262804c805f010401d8781005e168c2d4850906ae0d6401d80f10d0e0104281835100661ad40be817f0a0e1ddc06d879300ce18fc35180310e6a00f4000801907ee0ee420883d102a2033a01ec5a30b520d6401d80410a060d4401986b502fa019c0038025021d00be2d185a90a120d5c1ac803b01e21a1c020850706aa1ddc01e86df005e0302020c3510076140c1ac85a30b5200cc35a817f0b4a1d7c2d3875d0abe1584138403f80ce2aaa01ec5a30b5214241ab8359007603c4343803f0b4a1d7c2d3875d007a1bfc2b0870e807f06cc01d85a90b4a168c3748535157d00ce01d85a50b4616a43af85a70eba14241ac835706aa0d441a5804101e21c9434386a3006606cc03c8767005e1b7c3c085610dfe00f429a877e807b0d5c1a881b115ea08ea019c5a30b4e16a43ae835706960d441aa80410e4a1a8c16b848b0a120d6401d80f10d0e00cc2d2875f061612f401e855f0ac21d3437f803f15d61cd42b980310ece013c03b80ff07b21ba201ec509007600cc28183f70096168c2d385a90eba0d5c1a5835106aa00f402087250d460b5c245835901e21a1c0b185a50ebe166c3bb844f0f0204d4018802f0a1a01dc3cd87350dbe1ba4575810d024901062d185a9005a010435185a50ebe12f4185803f0b4e1d7424582d7009e041c37f80ff0189013e0cd804e808300fc2d285a30b521d7c18584bd0336166c283835906aa050c02080ff1611013e09d86f702d100ce2d485a3009e00cc25887548067168c2d4850709fa0d641a5803309a6135426887450d921d440cb841108f900ce250804f00de058c0af84a1009e01bc0a48163007616a42d185a50ebe13f41ac835706a20d2c17c83d100fa017c0ae81970196031c208820f000e005c00580330475017e01d85a90b46141c1ac835502861dec02f86a280fb16a42d1850706b20d541a880ff02861a8c08382ad0dfd017e2d185a70b521d7416b848b0b4a1d7c18584bd033600ec2cd850906b20d5c0b485db0b62174c31c813b09ea00b406e86a0809f168c2d4850706b20d5401f804f0d46050c02087c6809f00f42d185a9069613f41ac8193024e1b22025c5a90b460064007836706d61cd43a68085015500fe07c803d8b4a168c2d4875f061612f40cd803b0b4e1d742cd835706aa0d4401e85b10bb619c4025804f0f66059c2c786ff0abe0acc3a680ff0082046c0b486a30292122c16b81370ba217542dd85b30c5e18ec02f86e9046a01f4003808901260f0c22687450ea2135c27a8475085a10a41bb86870e6a00fc0194093809e16942d185a90ebe0c2c01e85b10ce212f42cd83550096169c3ae81670dfe0d442c782b30abe1d340cd85db01fe05a4044811b0292017c3748357007608d403e800706b21d541e8814d0d92031c577408980761424281846907ed01f62d285a30b521d7c28184fd00e20824044405f8b4a168c2d4875f097a066c01e85b10bb60d54025859b0b4e1d7433881670dfe0d44185858f056603fc0c2855f0e9a046c027803b0a120d641ab821500ee1a1c07680f1003e017a027c04b007616a42d1835706a206cc57a823b0dd201f43bf404b80962af43d2404b809e00f42d8862b0b4a168c2d4875f097a00ec2d3875d0a12141c281835906aa012c1fd835d06ca1d342af848708be03fc08481430d45012e025804f0366003401d877d007616a42d1850906b20d5c1a8807900fa1a1c37480ed007e08e4040c069000d013e01e85b10ce216942d185a90ebe0c2c25e85a70eba166c02780930e99013e2d185a9009e03fc05280810dfe041c38386a2814b16a42d185a70eba044c29387b08103013c07f804b001a06a401e85b10bfa168c2d481b103ca07d437480a50101017e02f8006814b141c281846f06e2017c1ed40818b4a168c2d4875f061600ec284835906ae03b4343807704e6086202fc5a50b5200ec284850300d614bc1fc404f809600340d4803d0b62180c2ed85a50b4616a43af830b097a066c01d85a70eba14241ac835706a20d2c0c281690292017c37f804f0d0e03b400f80a503ca07d41ed806901620bdc04086c8814b16a42d380590226149c08a8796812301ac003404f8b52168c06c8077009e1ba202fc56105a60a8a027c00d036205ac02e404b807a16c42ed85a50b4616a43af84bd0336) (ReplayFast.packedGroup 6 0x1c410940b780ca0f9c1e640af84b613ba04dc0290719025e1138013036d013e010804e80b300641b8404f801a079402c4045801a1172018c027071500be017880301f61eca017c5a90b4a14242818045013600c41c8804f103e02dc296852f045a08141fb81c7005e025c0708581015d030e0eb81be812f0e442d385a501b2144c28786e0809f00c41c88100806301142d485a70b4a0d5c1a8834b012e0434027851f006214bc29683f106ce08d438b826104be030c57d41fb853a06b2086c09b021a207a04bc10d03f61fc40fd8045047a16a42d385a50a12141c1ab834b0a42147c0e9833f012e0ee413081f515f62bd429783fd07a608541aa87090f962b2c3e84355812e202c56587dc867f2bd41e981fb067e1c5c2d485a70a42074c04d85a50a5e085440687090f9907ee04d85a90b4a142428187150a5a08b41fb41c7957a00c404d80450a1213f41ab835503f6080c551824f038e0e84212838a89b3075c0d584c595a206fa1c0c5af0c950cfe02285a90b460d5c1a5826104be107429c410d867e026c02285a90b4a142428180b7006204340848715040e0e0426c836715e90e061c0800715f61452086c0450b521694086433f898a026c2d385a50b460cfc411452786e600041c644c58136208205bc7ef0137169c2d285a30a12141c5618527013600c426283b7016e1fc43fb833f8ae21cdc2be873881372b0c29a809b102509961c7845302cd026e2d485a50a5e085429683eb07a6149c02285350a2a0d5c1a88265046a1f541028805053206bc2f48ae106be026c19f4265808a14d428a835706962af4132806b08220e3c22983d08a6b16a42d1840f0a71149e2938535081e20c229ac0310fe9149e57d88308a2b0d5c1a580270052099a288c02307191436011804087af08b4031820e81bf0f5c28d4045808a037a27acb05035513ce033819289e3009455a44ef83ca134226cc3f70a5913561c9870889a701941f583cc89a300840e644c5958600c42d485a70b4a1424283835706a2147c297852d0a420ee41f581f5046903261c980c8897b1bb41bc40c981920de20bcc17902fa0c5c09044bb80360dc225cc02903a112d624a848d070d12ce1c8852289470a0407844a18ade15b2243c4f708f9121607c8984890303ec4b544758326035a22fc31504fa0d6a22ec1e5036d116e2b8851a889f110c5744435822617ca219c8cf072a20ca216c43d071510a60f381cc88470b841004421803615741468289036d0f6e22280c687b307d41d4852287af0e44238838c85fb0ecc17e43c781ee29b21e2c2df03110b2620483a307150b16164834705890ef611e81c287770e7c1b8435985d206221a1c48f08f90d0600a8370867f0e441c54327887a0662192c34906a60b0a190c1890a410c2e01482d686130e6c1c54307873e0e2a181c1d503550bf6007837285ef003c1ba42f1857a070a16bc39f07190b56248818885a705c400e42c7872e0dea160c2db05850afe15381ba849309240f081cc856b036c03f42b3887a0a3457442a983b606aa151c25b03990a7e11e85430a7909e600d837484ef006c0dd42198b2615aa0cec2710dca086209dc06f027502de01880b6824b01bc09240ab8b4202aa09bc19d026d09c62d0854684df181c2e1426d8c6a171a134c6350b81098e3338630847319bc32342378cde16fa10ec66d0c89086631e84f4841318ec27a40b989ba02e2052c5a50149031e0d380c6815b069c05641dd80360dca0e2c44115d506ce17087228363005c32d40f1834e03c2075c1a701d503be0d380ee82f7068c0bd40ed834e03b20bcc1a302f105de0d1817682fb068c0be41978342065a0c9c1a10325066e2d4855a833316a42ac41958b52155a0c8c5a90aa9051e0d28146828706940a141898b4e15ea0c2c5a70af1060e0d08190830306840ca417f8b4616620b6c5a30b2d05ae2d285908213018c08440c5834e03120b4c31b0c81059e03883d082c70d0c27a86430c21056620e8027071d05460eb81c0829f098c1a48268812f025c15a414d86f2052e30e85e680bf01a402f413b87a2056c06b4109845a0842072c24f004a0742071c72d06f10326376835e815f144c369409b8b5216942c18109105500c606f85a30b5214ec12a8aa3006202bc284853909fa108c258809b040a160a04dc5a90b4a14bc3f140318b4616a429c853b047a0ff40188acb01c500c628485a30b5214e427e853b04aa108c0578aa306960d5416085a70062207440b87f90572026c258881b0ae216243894031806214242d185a90a7213f429d8255084601c405784b1040a0d641a5819702c100c628485a30b5214e427e853b04aa108c05784b10b5216942978aa3006220bc1a583550582169c2d280c90136159c389857f0e3100c62d185a90a7608f429c83fd154603741be803101ca168c2d4853b047a2a8c31186350bea06fc0eb80c9157a1f62057c5a30b5214e429d8255154608f41fe80ae81cb168c2d4853b047a14e41fe8aa301ba0df415c80310c4618d42fa81bf03ae032455e87ce815f0394057834b06aa0b04072809b1602169c2d287c90276159c2c08718815f052c3c487df0f3e1eec1be8181015d052e06e878b0f821eac0c085f1038504ee1a583550582169c28384fd01ca11f404d87030ace1c1209cc5710ad9049e0ec81c0824b)) (q (ReplayFast.packedGroup 6 0xc5418680e08cbb0ca417f465b872a0dea329c1d105820732328c345069e0d341618203039d14561e886090a2911be27b84f908dd193e280850508dd193601081ce89c31bd435e812b0d31060e27081828097008402546478c8e1afc094869a8c8f04c409686928a9b10242a6853c8c8b0a04077430f84a20c3a321c4dd0a12028421f84268c8309440e645b3881e0f442d983cc8c7f0e541b0463d897e131c1e7463b83ae10d615e81c1086a04e231cc39306f509be137864a87c3019420283e1079916b610a85ac8c67008c1d4838c8c3f06b42b1851a8217042c1b045678ac20f42139c493070d088608e861f0245067e1108245041d06760cf819c843709cc10d404f83ca013a218c19f086100be0d2802e8143018c05040978656025a25cc39b0acd05ee0bd84b882eb00440ba45b58b6a0f322eec4390c6510de1f285dc84f709340e6424f886e09ea0ffc025049d07f60ff835303f9177e1d785de8b5308a42d4409f80ca027a2b2c5650b11156603485588c2709442a0460f8636184a276c0690c1d069e03581a686770cec276450f8896143a0a1c2eb0285171619785c48c6f01c41e746358a961482319c43b06e118c6239837a8c5f130c0b5462d862605aa315c013046606da10dc07b0435189e114820c8c4701941e746178a9614ea26ac41707a109ee13d8270833b09ec21b819c88ef01941f583ce84c7075c26a42098412098c23b449984620c020a3c2e3022a12640a3424f849e0732309c0990b490a1e14380f08c230f941e7460f84aa084a306c38d08760e3a305c31d046b09f411a4609879e10e41e8460787be0402301c00f06dd17fe26083f88bfb08e42f345f9887a066a294c2330ba60fc429885290a6517c623486748a230e8428845e3801a022a2f0c39d06e5177e23083728bbb144c26e83ce8bb70e7c29145d984a214f22ebc39103a614920d3c1a70342009c20880ce898b0754262830285bb0b740e745d585c20b640e745b1873215c41b085b10a35174e0098233037503561ca807681a7034c00280d48ba30ea4011838a886310c425b820889db13b40cb4231892a12341c6422f846208bc17f45b195c219222bfc06b08220f322aec58f085a066a151c55d085a2ba212cc0250545092620b83cc805f008400681e5008a13bc12481b904b2013c0174449889203ba056c43f09ba109a04fc01307d608cc04f4055839e0cc416c802e809f0084006804f05c606e2027c055015a013a2bec21f0b6108162be8241040a15fa2e5c2110426089410f824d05fd15f60f38003000a06dc103842885bf079c17282df0afa06e22d8c22503ce081421481cb00020ca40dc82d905fd15fe0f3820f042215fc0da824d05b216c2113c2270b95173e21e8549041e087c1148ae88b9b08a429845cb841e084428380968b8f089c11483fa8b8b137c0bf45c386720cbc06c45c186620ca406c45ab803601c42ce81bb036e084418685aa866b13a419a45bf89d20cbc0bf45bb80e216d42bc42838a7215041418ae88b73136c180848f091a07722dbc07d09c6077424683008b6b006c1ba83cf0976125426e84bf08760c022d9c38b071e158626d85608b4f08a429940978026089c04b85990b4e06ea2d8c30d05fd16b611e820e8b5300140008211041e06dc0dd859d061a16a22d3c30d0b4d16ae070820f0b530cac2d3c27f05fd169626780928b4718541af459d83760b840db41f1801a07c40dc459b87320d7a2ccc2270026025c17081ba8b2f00a41c5459381b600da2c8c06b079a14bc1ef819a8b1f111c0cd4581801a07942c04589804a096c0e8458794d20e5452f4583898e0c022c0c1b7062a06e22bfc1e7036e15f600081ce8af700a41c74545844a0d3c1a2820d0422000c03481bb036e099c18c81e70a8915e603883cc8aeb09bc30c4573872a0d7a09ac13500711596034824f004a159402f430f84260c3c107456d839a0014107456b84a2083a2b0c48f016105ee01481cd0ac2084a050c22d0212028419f831102ae00440bd456787c60e741804565839a1586107832905b6157a0c0c2510ac20604196c32d032d060612885610a6a084c19981808ac313ac2768540830301b40c0455f850a0c3c17f455b88b20d820d2c1a7034a008400681e500a915660d381a1049e0332294c01b063214a405283748aaf14bc29883190aab13340b54549887a14dc141819a8a8f0e4c28c837915aa19222a2c5330a8714bc29fc443033514d61288213000a074228ac4e306010ace29d85410566073203fc07f006e08dc2e2415b865a13840ad819284eb09d413844f389ca0cd2273c0d501a2139c19984f2866b0cd40bf451387ca0f32287c28f01e10e060ec851b070207020a1c49f0285142e00580090125142612883d686830fc41a0450780c6083c19582108147152c29e409d8146027414380ee82eb13fc0ba850388ce13f6091811f05c617221f9c3f308bf152c298402f805e117a058c02f016101f6017807c86b700bc56e4301805e142a17fc02f06b50ac617f834506010abe158834d055d06460cd81910506088e111820e88bb0f4c1fe83cc87731aa4094868e86af1a9c095868c86ab07640df4351803606da1a5c39106f101de23982bd00ed0cfe031809e84c300a40e741c795c20d82086c01f15ed040603784b1079d0386038821081b3) (q (ReplayFast.packedGroup 6 0xa6e19c817e852f0a5c14d89b88c1711941b6845509fe13dc1bf847c8a5b14b430585308287103c246846508c2050c180800508f61a1216ac69f1576176c00082e905aa0b5a2afc3290abd1a5e18982fe8d2b0ba417f428d851a14742c7449f875e0dca175c2eb093e1722348c4c708820c02167c445059d04ae24f82eb031104a634881290d2e04c434a4129825204ac36746918d761a4409686b88de30c3419582fe8ddf01b40bd46eb8a9614e2323c2950c8d1ba6289861106b61a82372c4610601172e12082ff05ea172a371c00108c212741b946e1887e112a36fc0fd01ea23fa36ec49b08760c0236dc9a712ae0a644bf46678cce07540ed8a208db323ec0ec89008daf03dc41b46d590f20e4c43d46d383ae20da2c3c5870da30e5c1cc8a5a8d9711ac1b9440988120c02364c47b06011ab635681ae8d8f1b1c14b829d14fd1b1e497829912350c6e363829706351b1e48e829912651b161a783530559050617181408c03288c07d896885f3057418882f885270ae40e1860105251b0635f885d10c20a6c41a46bf8d7e221414e883a8d7f0a6414b88408d7b10e41d583708013008c00481df03ea1b441d4c3a90046015a35bc34d05c20472344c1d90b6106860d086888b0706842c1446b834211aa28ac1a10a29172e0d085ca8cbb068432e45618342158224cc1a1093102c60d080b080ab068402a417b834205ea198c1a10661089e0d08226878706841e1440b8342102a2d9c1a10b6508be0d0822e8b5306842d4457d834215f2102c1a10409157e0d0855e8b7306842dc40978342025a2dbc1a10b6d16ae0d085aa8b7706842dd44b9834212e22dac1a10b6901f60d0807c86b706841ad46ab83422bca180c1a106010bfe0d082fe891b0f7435580030799050e0d081430d560f341e88365091a0e1a34ec1a102861aac183858b000a1a72355c39b07ba0dc234ec48d07a10dae0d083e506ea0db40018001073e0e741cd84370b66184418084c30a5a14cc144858e8287000c1b583cc8223016c29281110285135603584d4859f025414340c781da031c16743b987721aaa302c3e50a26000c1b84249801e02420efc00d03bd068e0358248834318140d181a10d391ad6005810e8c0b068c30280fb0345189629b853083471eb40d086250f3906860d081a3096201bc0ae46b1845206da354c1d50d4f2b340e046a583aa06b2351c00106e517de2fb81c28c43188408981388d430f941b8469f873e0dca1c0c57107011a7607d87fc8c4b03f43d3460581f21ef2235c46b08da0c02048c01f0121158e24d83c48a8f01ac06b43b783960744010820285ef0edc17b83be88970a2c0784319863205aa217c155000d0b3e140820e851f112c14741ed843e07b40db42a18fd203ec3d041058ae20e641c040ab83ae0e4c064854706f2038c217861b0c4a179410e85af035a146c0e081bf060a0b3c2b18291020a0a8430286e501551a6e0ec839700ed197616c865c8d33153c2ab464788ae048208ec11d0242132c0be44e18c8e1382349c1d515a51a2612986888933126421345cb80e2172a2d6c003041d1686038820e8adb13fc23e424183c209020e4c02503910a3e14780ec8483087c120856c897f152c052c5310a5a0c74052448d897e123426d83008ac315841f1807d07a1160e1b98371091a160a216c3a3085a147a2b2ca1901f6257a2acc1d5060616b40df41a580420692198c06f066106762d0819c839f00840e7404f86a6013a13ec01704f9067e031819e85e701b417942c18aca00942ac427387d6028423b41ff893a09ca058c3a50161039607281ff00be0ca4160468f8a821a362e7853a8d13091417f40518052106c12c805105470a3415142b389e60aca343c39903b6164a27ac1d709e91a16207838e8c9b07ac326422780c6089a341c00b01151a060fa800d037119fe0388229042214c429783e90c59069e0358411004e069a33ec54b0a3d19e61168532896718742f78379096606fa337c3930b2e2b54570866e834b16040d281e5008a087c13d82fe8333149414681988cef105c05141c78726071c2cb467384b6028a26ec4dd08ed165e2f485f50b2d15362d7859685e708ac1798210878310fc14580ee80a310740ac825b00a20e2c247854d0781148e2a585228cdb0c4c29744b383a612ca318c22d07d614c22b3c3a7071112a6114856a87e708b41f94429898614b2198c403081a0c041f484a9079d0afe1f484a90c6d069e1c581a7071d09f611282be839f06940e7417b84a205ea0d3c1a70822159c2bf41cf8b0213bc0f28045039e06e413e83310baa0bfa02ac42903ce06e402a81b68837107412d853c8817106c20583008b3f10641c7459783ae19b2273c299152501460ac841d04b6162412c84e700a20e2a1e1c3d1079a0f0c2cb85610af5145e2d0859f0a2d046608c863086370a74541417782ee0c4418d8210827713b412a8417027519c62b884730576046a2b9c3950ae518661c986250c3219be1bc845d00b919b60d585ad018519ae0e882db039915ce25e85728cd307340e882db0405199e50181d913d5187e0ed861e8ccb0e541bc46038732076c384455b8762180a19bc3950ab5064e19b81928cc709440e8466185560c5c08f44dd87d61374269449385c6124c2e4464381f6231226ec4dd0a12190c2808426862b) (ReplayFast.packedGroup 6 0x188409c830107920fa44a3812781fa260a058c2d9081e049435185b307860f441e68023095612941e9836b0a0a07fc09883910162110c14184d30dda11341af86150bde0e9c49c88431296049c49e444d89b623a2221c29b02fe171429e80d906922ba426986ed12760e9e07a80fd11c50dae20783d109560f3422181388287103c0a182d9074e12341b584e485b3103c25a8691000a0f44255844d05b10e9e20783a709f618841c5800508860f32310c4fb081e1b1a1d3c1310c420e9c09c83a5131918862078455079211ec23c863d131d04e625581388263103c1c58387000a11e41e8813107990e9e1c8840f09561294180899508f20e9c2bd884b12c625ec245899282871884207814307161a14247847b0c7a0f2425286c7060118f61f4870e828718f40a1840f024a1a5426986a308760014014802307a20f3425584a503060f7c180847903fe1bb416287350a8214e42a7852b0e66097c2d481fd055e1c32399c345068e1cca39ac2c5053605fc29e8345068e0d242958733855a08040dd870d89c204a435f870c8c7b103c25a8691000a0f441e6863d09561c3e1ef83008d23103c1c5868508f6113434883c88287050c1b54621881e188424684e589ca00141e883cd0956129425c830108f20e1a272c1430d46103c1c5868509ca0dd2363c4470de5113e22782828887110c3794621881e049407c89dc89cb188425c84e50e1d113e14d817f0a7a0d2422746bf8d8e1afa398c1d90a311cbe07e89c08d47000c00085b28d2b103c05186eb0a961a5414d469d874a0c0234ac40f0da6137c342800507a11886207839f0c421a8c1834621881e1a720f0c1e103c60bfa03fc0db00fd0a1614286948c3f13a40bf45b1857a11cc3108638858f08742f2839903b6187c2d8414b82960b1a111c22305fd1cb60eb82bd0de913ce2798335071d15662f485f50ab11a5e195869687b70f440e24095812a0f6a395c06701ad0b3e03884d50346105c276825502b6083c16780d28b270e642c9464580520e2c322838c8e5318241e783e906011c1620a83008dab0e7423c838c8cd7104c18042dd85ce0b72161c1d10cd619a41a482c28a9b17ac2a646d185720ce20a3c24d05fd050600d814702820a940a283728333066428f465d86a60d3411d85dd8d72084209cc4a50601037e2b880df02710ce60ea86f4830f00640c340838a220e8419c808307150ce62ee830885b3103c32e422585b20ce2076c22501d902be36886d48103009c040402f815e00ba241c4b10e090b3624182cc839f003c0e747278b521b9a0f6c00d03d9157e00681ce85b70b6c2af4031883a00c2348c4950d211c96261862c83030b040c04723959a06fa283c44509450a060a782810a0e099a389c0f913051b6627184e50a811b4e27184e50a71109621e84248cab03f446342718caa09c2345c0fb11d9151e00f854689b703d44a243b98da61c4c36c42898512066a1abc4cf02bd04c626084db060104b61dc8357026204b43454681895a0c0208ac3b305fa1a040fa811500b516e62dd83dd07c616e42db816688cf129c23384548e43002c086471f87ca2bb435045fb87ca144c21b8058887701ac01385b280b319d402c843b08d5042603280130c5617ec04f40978212025c1eb471d892e127a387c4fb0e1d07ee19b8b0303f51c5e38b871b81fa1c6607d89488e2f261407c89d88e2b0ae40e042d5873e147c24b82d4887f0e7c21f4193819e064c068471383aa076c48246c783b61b1a388c0fb11b51c3e20982828e1b217c50681d913d91b4e41e86d310691b160db81b5002e1b12385c0fb14b9015600d80548923123c248867c8e130f74180470783ae1bd2382c01907062062246c40309191c0e23d8465060119763428005070e1a441e645838baa0bfa268c0f510a910fe1c6838b0d7a020a204c4430b050aee20c8408854f131c18040bf887e02fa119c2a705fd04662b8847305760462062c4d307d608cc04f8417018a14c219cc2c3068a0ab202bc1eb00ad00ce0358032859b0b340968136861b0c3432e416d82da137c272845481db087c17f832f0672084a059c49b0311020e271858280af134401083b3001e022402b8445021e02cc04180ec8e030d141a7825e8c630f5c318854909a5191627186fc870700040028469079e0e0c1b9456189620f9c1ee83e300de11a42308301062214562758124862305840ae83110b490e0e1b2856108a90d9e03784b106ce206428a83650706115228ac3dd07c60dcc230830108f610341c3436787c600041b3838d08f2145205fc0bf0c891bc6036827f84521ac4108820f0376167413f86f0824f0ae409345cb836209f42e546ff8b3a0684107414d872e053415446fd80320dc41b9843908d51bee0b484cf158a09dc04386fa833b0e4c0ce46fb862e05f237cc1d30de9198633081208def075c15c86f5960a06b202ec3d300b90cb61cc848a82bf0574196815e8de714f414d853889170ae41c042ab869e0d4c155445d87fa0f4c064436195aa2b841bc845d06bd06762fa85ed15aa09a4570821d06f20dec01b803906be0d8428d851909ae122c25b819c8d9f03f407d893e80bb0e4c367805c8ddb05e408f42b384a20acc33146cf8dda0dea35dc00101720dd2224c28108910ca6186832905f503b614080ec8d730bec158832b041d))))) (q (q (q (ReplayFast.packedGroup 6 0x10f40b9401d80da00721f4c4ff09f211e40a1436b85aa1a7c08b855106d5045e16a8551022d0eee38989d6875324741d2c0f313050e8e2ed88f4873725ec07c89ce85b3005c01480830daa0b62119c23303750e3e399891485b306c423485f10b921bec08f42b180521b540418645003211a42f8839b050e0ac2159c08308d217c414385e105b20ac636482b082f70acc120802902f608a42ae852f0a621334316854502d505ee014822902f6094433186ef07510dfe00d843e8013008c0068009000d06261908188850f13fc14342e78a0a0dfa052c3e5014909e61f2827883d30b9c35b418583d206121b5c4610e0506562c7819486ab12c41aa436781ea14e2193c3e50a650b5e1f183e885a70d9c08040c582120312157c06d00750186169806083130b5423d8189000210941834189873e10241dd417385aa0abc19383530311045e16b858b06d6000420c828b0d3d01262298048811b0e8c1d2808c809311e423d815f02e20aec18085510de50076003801d08f612b41c784eb08aa0e9c08b815c803b05cc180804900390fd639d8a28878b03e44b5426181f625320b9c03d0602129c143800302e507a60c483c503d2098219dc4a7087e182c001835685a703ec07b88de850f05c42814173800e0b4c0af409d82de057404e833b0dd60fd2046c301094e1154265815e810303cc48f406192c203cc481404980c213dc0b984a702bd00c6040841d006201a412a80270a7a0344107844700920234143474581fa13923a1c0f312351d0607c84e48e7f213c28689968e7b03ec425473b81f625ba39cc0fb13111cde07d884c8e6b03dc07d88e48e6703cc4bd4731922e1c76079897c8e1f1c14386c0fb0e1303dc47347058d3225fa372c0fb01ee2382363c0fd081d1b0600f8ac68d7f17b40df46a381f6239a34ec90701e625b234cc0f312311a5605985228d2311cc31d468581f625ca2bac391006d0a1629182850cf9086634385750b35044e08982188d0303e44a8466b83b21c8a32cc01f059d18be4e880b113b118864ff80fb12a918362f586188c0b02c44ae459383b2164a2fec39506c1112e15e84730895154e2a9842686e303e4424435b802a0f9c05b862306b60dc22fcc00f0dd1111622281928083007c02045db81fa03d407c88e28baf03f421d45d181f225f22e2ca2b0b7f03ec4b845b388ca0f222c6c06904aa083a29ac251066a028c30b85bf0a69161634b85718a9614ba20dc57103b6146a0a5c14b055104b60148031083604b412c42b380520acc320866304a2026c09684f30a75018e031858c8ac70fc433a455b81f6251229cc0f301ee24f2293c71913b104d60ea839502690d6615c82990de90b562ed8abb05aa0d62041c00f0046020a28ec2990da10dee32c837a894326fc1c6c0fb12750dee250837a8717009c1c5838c8a1f0e4c20543d985321c1a1d4c62700060ca40dd43358c2e0cd40514277845e155c13b401180222ab2147c5230ac618d205ac1790d6208a428e8556801300340fa85d100120f641d480b5051d08861a6822087ef13341fb440b88b617f40d6437b8c3a17bc1bd85d703810e2e205838a89cb274c07d894283e30a940f842198cfa1bac2b7821889c30ff409442a387620a8a21cc8f101e624da085c1c10726042a153c439054d136e267808702f9131e22a84b10d71130607d8978897703ec42944b585720adc4d444a391de03ec490449581f6241a23ac0f711f90be607d8a7882c30be40b0446f81f626b2227c87f01f62142226c86501f62112205c4790815112e56781c0888726fc21dc0f912d9108e4e9840f81f225fa1b5c36b0775101e1a7826687930f2418ec4050cd50c2621e84470c0909e655c8611061214c20e7c4070e09015625d8279039e015424a83be86130c74317425f8612097a0cac5f90c0a06521f4c4a50c160f221cec4610ab50d961e683cf080a04e2184c461073a0db212fc48d061204e4206825e8563149c086844106ca0e7434084548517131c372410d8982131c22a408f801e0432023c28b088a023c02380f082b70ac40ad81668713008c1c443c388c204e21dcc46908a90e9e2378454821f003c087437f85ae0abc000871c86d7000416b435587ce01bc2418310864311e423d8297061211ec23c829708060dfc381836c8613123409c83c885b30e6c1b9836d000210e418442af873e0662151c3ad06010a7e0c980f109460d2423a429787c61c22141c0f10896143c1a9832084bf182c18041ff87da0eb456441838afe13040194179845209da0a1c60d0d3a0e32098c699084502c60588142825b1474151412986aa0a7c39840b18d46103c21d812505b202c414184ab094a060c1d385b307860f341b580230a0a11e40ff813107220e94162844f09a61bb40bc812d052e1bcc269854f0a560abc12f8345068e0ab410084e1037604a436083b90d7e199c0b288ab115a22a424588a684bf05fc12f8540855f16a40fe812901ea0ee214bc2c50046110c2a085390a9e14ac1f4825f0b5207f41578129052e13821f4c345068e0fa2221c29b02fe14f41a28347069214ac1f4c2ad040213840dd8129052f1b041dc82970ccd0e9e20780050b0a0e2c23c862102710a0e05882d9081e049422a83c908f611e431e828301f6275a141c0f90163103c09280b1000a16141c5847b08f2) (ReplayFast.packedGroup 6 0x144c21b822384f20c24213421b8af2059c2578296813b02744f741cf82860aaa0d3c0fb0879066636f8438832703f44dd418580de1ad20c1c3fd07a615ca0bdc3e50a26184421b8279061204e421383c3004a0db41d7828d0a9207320bcc469158105a60b48a0682e70f94080416981f6257202cc41500b105664ff8a0113d628144f7815913fa28245058a030b6225420acc07107ca17ec08086df136905460d0822282830fac33c41318c7a0d92096c07104f20c240c84105847a17da046c397011903a6234801900760e0c16b86bb095602dc2bc86ed0dc60a5a04dc39d06c90236270837881071a044da403f80d6073c31e83cc8067076c1cc82a90b3600dc28c821b05de093a018c5d3037608a40394027840206d200ecac500c1004600e801100d2009c01f808d006229d2013c08d003a0044018809b010629d400e8069004e10442bf803309560494222829e810700740188a75003a01a40418027082215fc0198183095604941fd80e90325026e046801d0022009c026809b0e09023607d801d002200c40d389a4807f00740138411024a00fa041c6c100390046008801d0262056420e847b00a2026c525405181460a6c3754011810202c4041897f003a009c0468af7010602040ac8471002228645178a3700a210d451a408d8886020e04080b10d0902062608a3280a307640eb8867001a27ba01fc3cd0066134c1ef84ab02720a7c23c85668023014401f808d002100fe00e8027083a162412d84f30a8100460288011098200a604089848023007401386d50106041400c8179002200fc0144051803a0144098841d0ce604b2098ca3301360e1a028c01d034e00740288a75003a0144260411d8a5a1554297409b834e0072046c01d004e1b540c2839f06160c1c216838b0332114c1f7860a80530b0c328824704ae160c08e401d805202c404d82d30a4e00a404d808d003a006c09885ab0282176a04dc029013602c438b802900e200742588101024a1824113840d02be133c1fd85c7060216a417980e108f208c4263411780e21684070832b080e1ae204dc09b026200a40588117129104c604d80fd12d9026e014809b022f00a4058801d096204040378117024a043422a8403081a0a9c24c815f08c60004307859d03760c5c1564117805201bc08084b106ad041616e85c881bf03d427240298052007406f8117020a054409889a282a300a44d241058052007406f810502f6269208bc9730053037c00e801b05b20dac014817b0262045a082c01d00360dfc2d4817281bf037c1788151003a05a408289a282d325cc0a8c01d01be0bc40148105022f03ec5394105844e152c2d482290b9a0b241fb852e81bf041406f89a8820b0be406fc0df12fe041406f8709003a005c4d186f10e8904164b980df81be007415e80290e1603ec5388a77020a21f40068a730de21d0206fc2f10092037c00e817b12e5037e00e817b005303ec516401d803a00a406f80b104be0f9450b40df881200a600e802901620b4c04d84191309026e1bb80fb01f218ba046c25f0642123400783a107120dcc206828a8053023400e8029073e061c17882d506d6045c2a8800108f211ec18083070676176c27240298052007404d897f13421b6c37b409b857a026c28880fb14e229dc43e838106720e4414e81871231026e23880fb14e218ec53b408d94f203ec4d44029803a00a4058832104be02342408a24811b026c2bd840d097100a60118169009201b400e802900761c3a024ca1f01f6259a011c6851459007613280b1066229e41988265016228b4198826501620e1450f897f057a280452e842500da037c5388a77003a008c43e8339053a29cc48c80490119007613280b1066229745008385143e25fc212806d01be29c41f482c9003a143415840df857a075c2a681510c96197c2f68a77058e037c011887c884b02c4211438584ca02c419883850dde28b21c2c26501620cc427280b1081d0cc613280b101f6255c13280fb06620e14058896701ee239c4d480b106ee25cc036873f0db61b421c2c33101f6099437780b112e50cc613280b10e89099621f8985087e0e141bb8a7501f218bc5198a75020212c4001800104ca1824206815f1502133c212833086af11e423d860906ae0c0221fc38501f62694001800112f203f413289490806103421f44258932109221fc4b10202057c26784990602109623c8454870b0bc4212898506ee03e431784b100de20640928a8114660e14206833105e60afc23b845502be118c049442585e2109407d8604884b109417884810e36206401180fb1366214c368829913611096178842500520ddc40c84850c5d10f607e8936884b03ec17880291032106607e8948881328041edc0fb12ad0e1e07d89a486a301b43a242f1934a0b6607d8a74856703ec50f42b181f61a620b4c6c709c9050623485f1056605a45578141023d05ce1b5817282f30ac416c4131845216a40bc808306fe04c41a842eb84520bc4553823d03a616b43584079854a01e2173c9fd057703ec4a942ab92a203cc47f41898e8626020a1c0fb01ee237204ec0fb129d02363198467013a050c0028001011a148c33e838705d207e417582bb0556118c090409d88ce18cc2a582d509f612b42cf841908aa00140008387013a0f6c25f4173873e062417382d5070e)) (q (ReplayFast.packedGroup 6 0x23c010814b0266060407e80fb01ee076c0c2893a83b70734010813311e6243c0cac12508ba04020c0c08f0042052c099805701fa03dc48481851381052e047802101f603dc476800b10321c5a031c14b1462015c0a580cd011e0ddc539802100c601c414786b501ae275a087c6b5021d052e0478181149600840a58a988303023c0c0802101fa03dc488800b1032271a0c0c0cd011e00841bb80710266097c03886b50431052e1188744826701c414f40a583b60292087c3670745015e0a5808f001e060402b8133021e28b202bc14b00ae29ca0c0c14b0846015e0a5808f00ae003c0668377030206540ff81da832b052c0478021001e1b9c5184181801e0ddc54081ff0149052e066808f00ae003c0108377030206540ff814b0d0a076e350871f07ca0bdc09c85b2832b0604047819503b6065452541db801e008440c81c981fa271a0cac00f0042052e118814a83030334047805706ee003c0c081ff014a076c52640a58d421c7c1f281c905ee13240b580a5069e06520edc08f021e060412c87448303023c0c0800f0042076c40c8a4a83b703f44f24181811e043c047800f0042052e3738744826701bc374408f819a023c0a588330266234c09283fd030210cc10188ce83030604465414b84de052c066808f02660aac15682b1030629dc1ca8a2d14f2142445c81db0a6a29c2158ca5d0202053451442ad90fa04040a68866855704cc0a580cd011e220c531818314e909be0a5808f026603344408a73024a0ff45308395040712f4101423180da0a7a0a6c06d0ad6094429582130a76176417a861e829704cc066808f06ee08c4137814d145a01b453a856b042a14d453c897f14e211cc0a5426f811e04cc1378a2d12da03cc241890684df04cc0c08a72846304cc066837710fa053444042218a96117c29785570aaa0c7c110414d80de062a068c3af0df9023e04780fb12e60334099808f01f6034414c884f00da26942b58215135206bc2f3823904de268c29a89a0811f04cc066808f06ee03ec0a680990461053607d814d046325bc0c1884684070e54145835e829b12c41bb828f0c6e059c1e983fd029a03242b988510a6a214a0a6c84b0962059c1fe806f06ee0a3c4c88251041e14d410a814d1319060e258806f07a2060c080408f82660604066837700de062c241808e830312c4241812d0c6e06041aa418b840608c20bdc53108be154a0bac3e50be104ce066813302f6215c4df84e502ea273c03889d904a215ac18780d9042a0bec0c585c313aa185c4eb417582660334272837702ea275a0bdc17b0266103a137c3970835076e0ed8687047709bc22d417b82f6175a101c6e90a2609e4000854f0a9614dc334417b80e204cc066837102f603e41cd820304a215ac1878213042a0bec1dd818b0b86185c4c0420381f204cc4c2417b86ee03a42ed417580e21ba40bd8001053d04ce07e838d04320aac0008005019a0ab407e84e50e2e09442b5830f0426085417d83470692170c2e086130396101420981d30406185c11d81ab02ea179c180823708c6198409980fb108624fc1ca8038855b0864066837701fa03a427242ab81fa1394038829f0e2d086607b80fd0e2103360088621002203345158011019a299c0668011055a086404c8256843301c435a887b11a222dc12b84830202296c14783d304320aac53442ad819a004439842ab8a6a29b2066c011019a190a154c0fb132d033606680fb054f00444cb429f84a21904331856b05b6084a066c0cd002203f407d8941096211dc4cd429782ba14540af428987ce040204cc4dd00ca097c08084b1030215ac04c815c819b00442df8011019a03f407d87350512267429a8941051f01c425886090202097c1fd8181099e0572066c0110b7e0044066807100221cd435a80710e6a0a2407d80fd051e15ac10a8989109a26644a0828b0c050a3e14480fd15222a2444689df04320a2e1e98100851303ec07e84831281096e24e83be84b301c42fc42578ba227420f5c06f0a1907360f5828f0c9903962b78634819b03ec451408f81ee2442012c0cd004a023c07282c114590396066802514ea023e06680250022039412d82c10b12096419a81d313e6023c5228a4f0532294451c850f1491023e066802501ca023c3a240e581ca03340128a4c81a303ec4d340cf92de290c3388a3a804b03940128047146500960728025008e032e07e89c8804b01ac258812508ee034402080cf01960092066c1cd019a0b0452541d181fa22920e6c047019b039452a408f89e2023c06641c9864e0a2455c418b8c1a0aa2078c3fd0cc9035e07a891c808f011c1b440cd84b6009601281d10ca60ccc06640cf80ce009406781610c12095c07840cd80ce009439580cd0dc20732068c06b004a035c06883d0808f01ac20b825b008e068a068c18b0196194a023c02501a2011c0e640f1804a033437080f1064a072206bc311079d033e03580d7019e141c1e5428181960c42096c06d00220a04096825e8503097c258847684cb03ec4ad412d80e20bcc09284b10202181c2d2815d0a2a109a074c07101d100fe0388611086e0f9409684a5007e11841d7836c84bf12c409281010c12109c27b851509c60d540ae83fb02de0e9a127c477045a0fac1eb82810141043e036810e848f00541f88341045a0f5c224833e8463) (q (ReplayFast.packedGroup 6 0x291452682b90209019e35886f100a61bb202cc01102720342025c03b012a11a40ee85f102ea06140cb80b708421b4c52a403b80e600ec234804b00b2158c525404b80e600ec02c89f3021e01cc01d805908d2004400c8067009617c41f6837304b6048414a8a2d14a21b44436404b821e019c039803b08d2004400c80d106e6123c02583be81a3061c2f884410231019e087807300b200640c385df0756048c0c083010286019c57b818d095a05841a380d0828711a400c80838dda020c0a24123830e0eac23486750032177c039803b0022021423e8118807711a400c82d700d6120c124803b01a205e4041c34d0dda05f4171812280e70164041810f003211a41b985f107ca0fb42b18011037a00ac01d8073028603a41df811f091e05541dc41438be20f9405c8a4c821f020c00c846906e6060415182fd0be20f9402c8011145a043c522404388d2006403980430dd9020e02c8083149504e6042856d07f104662f885ff0771010e021803a81d3004412d81868107120c02c8082816f006423480b7030e0ee41d88138816f0eb41ee836e810f061c1d5846905fa19d400c85df002200ac01d80b709fa133c04383f8816f061c1d5846905fa19d400c85df05ae0d6c24181390dda11542e48493069a136c5574083810625da02cc4690022006402c80b7011e022c07481810be20fb41f28373077e13e4247849d07722b8c08f815709da2842074c019016e023c5078199142d034623480190cc21b8c2e440b780220164234801901a2022c05b81810be20fb41f28373077e13e4247849d05e20ee4571811f02ae13b205bc0d100b2080c00c808b0022066424180b714d6220453e89850d362a1205bc0b701fa08d2068c01908d203441b985f107da060400880e900b206f40d38119021e0a8c180802b091e0abc571411994ee29e4538869112fd043e00c846906e60e4408789a5152e2a7c08c8aa0821f12d400c846906e60e4408282790771041623881050db1034600880e9040501662348187040e0164087816901a2283a087c46905fa09bc06882f080b319d402c810e8173061c1d5818101ca11a433a80110a961b4c1dc80b90285081e144818707560604072801101d211a417e8019037a0bc4015822103e6081c01d4289802203a42348675030e0eac17e80190bbe06f40264279895a1d12137ca731536225428e8a9c809b0044015804d010a0fe4132c47d0219098610f81ef0d89086e01586e6821f00641f180710bf60ecc087821b0cba09660a286ec843713e420a821a816f03ec4cd405987ce016405b423593c2251c4f4869113cd0866292812b00b5080e53981ff81f6268a0f9c0a309d2185a0efc06702c1047638082350239039600c80e483b728c40e6c0fb12ed070e12e85950a75034612a81810032028c30b841f0d7a034435541a78552299a0ccc08b059d065e00c83e307ba0a8c365419390ce28ac0468a2e831728b40588a32822b068403686ff0426087c17a82fe812b02240ef80950229024e144809280c700440314031800600c2027c04f00290096012801480f307cc03c4185802203a20c0c3ef08da19d20a5c14b029b104c2a586350a46126c36e863d08521ca20a5c16700a2050e26f86ea821f00641ee83e301cb11ac24f8300811f03940878409011e050c241818081d3120c07441438286039208dc41302cd043e204808f07ca04042f8819881cb05a4204808f002200540ac8a0507ca152c25f827900060dd2064c3970915023e04780110c41027623186ec811f0b9c047809984ca2812047c08f13f6282c5098099032605a406682530a9601c415f82f3024a04040b583fd08260f4c29781310ae60a141da8862813328540ca8192811f023c0b4809d01320ae4064854b07b601c4066823d04a6070c2fa8361072219f429182e902a208ac3368210819302641ed80fb01fa24dc092810107fa0f4c06489588133023c00a801102b2280404c8950819b028c30b8413014b170c0bf409982d211cc15e80f9136a04941fe844b0236074c072408f802a27ac00a8260810703e44e3404b89f611f200ac04b002a280400a804b019a023c0b4835d06ee27bc04c8082811f012c00a8a01009600544fe8a05019a012c0b48377021e07fc0e6800f01490056025814b13e6012c047814b002a061423a40158096023c0808125002a052c15d80cd00960ff41e9857310b5052e02583db019a012c0b48251002a0ddc03880d9061e026417d85c30296185c1324099820202640a6828e82970d1c1a485c1076d005600a804b07b50056066804b02d20ddc0a5801507ce01941f080b70c46001c1e186ba830303f44db414b809605a4049808e821f0334025816906ee0f940c580030e3e0dd423280cf88a20f22049c06f0962120c092810108260d541f1815f032e0d14049408f8096069a031c1ff0149015e0678a408097015c0478021019a018c0a5810f009606041188a2c83030334047805700c6052c0878a750097012c010837700de12c409281010c0e06141fe83d3062214542138231039a28a4099c0c9145d043e0a584230296043c0478021026626fc0a5810f011e0084099843a821f043c0a58a74821f052c0478a3300e2043a0a5c14b01fa03ec2728181011e008411889728303052c07e84e5011e03dc526806d0d6a24a20a5c063019a) (ReplayFast.packedGroup 6 0xcac0518267047a01c401d8007015a116405785dd062a0c4c0da85a703a60f4c1b18aa90d7d02be258810105020492056c0f70e65028e2a5867e813f196409d409d81ee0e92004c0090116027c04e80f714d2007c038827f001a06f443f8183004e29f204fc01f011601c404e803b01ee297a04ec0f714f5012e0b382290b42038408b872504861642004c04b011600241e384590726038c1fe812501ee03d44ec40098116007c04e80f708b229ac038827f00120034344887a813b116400f808b00e2001c0de839301c60ff4092857902ce05dc252802701ee0272013c071045209fc2d085dd001a09141a68315004d027622c835d07f6193c22086af117605944eb409388020822046c4ab0235012e00f808b009603dc0388a5b007629aa025c08b009603dc00f807114c600ec540404b81ee012a03fc4b10ac21152025c01f0116001c07980f5009600341c78091012624f2025c071059e01fc01d8229116a21e446785a101b608f4025407f859e22ec53085bb0b560f4c10a88d5110207641cb807e811703dc53b808b14e6297406f801114ce007c378800d10fa0cdc30a85ef14f20bac4bf408b803e006c53986f101bd010e3518918802704240098043013e18ac2698aad0781021e5218a3b12de1a6c434408585ca18d200fc007003e1a7203cc0f513b5019e20b84d50cee1bac26f829a8097297c2c3866a80770f942da401f8dca001e01d80110032001c52d801900221ce2003c0190076007c52e8019003e00ec00381f1002e0244025827d00f20e6a025c019007628a400fc0070076012c13e8017011607c400c801f0d9d012e01d804b00af006451c404b800e07c401d801700320244025827d00f21b3a025c0070076006451e8a3f03e2019c3978019024a0ff402b403b8076012c11380868097021401d804b08450216046827d000e005c04581f100760272025c017000e00ec0f8808d011609f404e804d00961c9c2e1808515010276378807914e5023601d80878022021c12b803b000e07c45198a3100ce28bc4b68a350b6228da043c03b145a00ec0088a2b000e07c401d8a3314620494080806707fa0f4c099403b8076089c003803b04fa07c402580170116007c026874504fa005c39385c300e602160388011034215041b2841304ca0c72026c13f009901e639381150079013627f809c80771a1400885bf039a001c0f884c100ce03ec4ba80fd032a24ea003c007002e00640268079007628a203cc06904fe2a041678a72807701340038011003228b45198a310076068c51783d3015e0d7c30a861d0bde08e40c9404d800e005c026806904fe07fc167807381f626ba026c0190e76001c00885bf009a023402680fb00d625e420b897507260d842fa86490252211a026c1cd01f625cc01d89788013004453740078012001c043800700f2002413e81bd044e01cc00b8a75010a06841a48a730d62189c026832f0c2d021e2cc80ac80f3001c3a28073837a005c00480110435001e0de80090022001a01ec06d0022097a00fc01100da1bc4043811504bd002600480191452002400c873a8013002400f80110032219c4658a2f146a161c0ec8a2d1462010c4588a370476164a004c079003e0044515886711960e545168a311466002445880db00b2074c3918037047a16f4051861b01e1007e01e801f01fa21544e289cb065a273201ec01f007a03f44e3800909c900f600f801100e61954029803d03a1014e07e8854807b01e41ca80db0392032c02c81d30d4e03f415c89cc803f007c029803c811b293c4368a49065a2942029c1bd002200aa00fc1bd003e02cc0088a4d148a21b44598053149209a42de81d9033a192430d808c816700440de80b3005600f2059c1bd003e02cc5168011148a01e4466886d14960e5452882b900b2074c35380db116502ce0de8a4d003f004400b801e815b005c15281e9037102562ab819b0a7e140418c85a6800f005c036802b000d021e3788115153102160d082fb05fe087c1064083831628aa004c009008500ee01d86768087010c35984d30176027a039ca2b01fa270a033c54b03ea1a5429040598a4602cc31a4009801218ac269809f03de100c0774053949221b42c988cc809b07a4100404b84fa07b40f882fe80870314269809f015a11da01dc079002e0974125822f0465007e0158818803300ec2f8801907ce089c2948a4a803300ec23481dd0722010c026801f009600645278a2d14a221b425a80fb0702268200cc03b0be211a40ee84410086007c00c85df050601340298143021a0044243405388d207742f8844100320a1c072818d095a077c57e8455065616dc069401f8076010c026846903ba17c422080190e4207c4048801f00b21bec0c0811f0546014c0db852b045e070c526404d88d207742f88011003201a42f1827f009603440428342808700ec23481dd0be211040088019037a010c02683bf01d213fc247811f0dda0ee4015842e809b00ec02181bd009a021c00c85df00f211a40ee85f1088200440c080b901ca05b40a7806700e6063c01584fd058a054c19e407380320962033c277045e0a340db404d8032177c234803b03ba17c42208043009606f405a804c809711a400c82d70906020a021c03b08d207741c885f10882004400c804b00b206041518067008612b422a8a2d14a2)))) (q (q (ReplayFast.packedGroup 6 0x251a00fc00f000e007c03a8041075203ec03bc0f711d5007e0078051000e00a400f807381f603dc4758019131d007e45d807714c1003e02880070052002400280730102001c047800f003e297c0eb80b114b60e6c0928a6507fa112c4bd4081800a01c40038009011e021433780730052014400f8189000e0024002807100520144034800b011a04c40268505027e118c25880c70242115433082e1010102160398005000e00a4028801f001202c40478071011a04c4042813f08c6002c090829514d225f43968a6e810b02c43984073800e00a4002807100e6014400f800f01620024047808501f603f449f866f128102160468007011e0bcc09281010aaa021410a852b09b208f406c80a10a7502162d085490a5d01ce0028071000e00240148069011a04c428280c709fe01cc028801f01fa156c17984b1020215540af852f0a16183c09f8463024211540d98081891e016a039c005000e00a4028801f00e614ac08080fd0ab501ce00280070052014400f8009011e1684070823d0a920bb40b384b108de03f4149829913c5007e03880cd003e07dc0a5401f84a601c40a8822b003e0382037c31d0af101a6058863109a60fac116841302f501460038009011e01440028071005202c4034888b0cde221c00c806e80d3001c0148005011a0024047807100a2165c56a813100d219bc039873d10f101ce289807307fa0d2a039c3e508c20db2034c007005202c443d8007005202c439b4051800e002401480b1011e0014038806911162224046889100a2053443d888f03a60d62034c44f000e0024014800500d201cc00380290a96002404781bd000a01c404680cd00a208f412283fd029a12cc0e981f90bce06ac1a68215015901ce003804100df20fc07b888080d30f840cf80ef00d2220407b80fd107e019442c406987e609ca031c39103a60862020c019005200140388009011a018c0938041128d018e0048029000a01c400c808d008203ec02ec0f913ad010609284b1020210140af817107f500a601481490e2d00f601283c5005300940148481005200141788009011e00f403984bb0e32003c07d899100e2004409284b10c0e26744d983fd1362031c213866f05720a6428a84e313561bd40ae845503a6044422b839101c500f600282f10012009403c803d13c900a64418029000a0bc40388009004a235c54089d900f204b40f5898514da04943038a87058a0ff40638427057a11cc06e851509c602a2014c025144900260048029112e29d4002806901ee01044944029800a0954004802914e6163410a84ed004a280450f897f00ae29c427a82bd14f1015e02b8616805300240028069005203ec020884e80af0cbc05140298e1a002600280570012027c2768255082e056c04d4009801200a434580f7001100a602b86830009002602b80a70052002c0044057800a0b3c05b405580e21a3a01dc5d5036900561608014803703f451140138016198409081f70109001601180810bae004c0ed8005037a001c00d803b094201bc2588063026100ee00981db000a06f4003801b00a200ec43b885510ce21d403782b905321be40a6403b93f2023c03389f6802700440098005000e00ec4fc8a4714a629641c981d714ae102c14c8a328077004c1508005000e00ec02a8a2f01f625d202ac0110b8a011c03780538bae1282023c39303ae18641b085eb0b5e192455b81ab0186070428b8519059602ac182826b064610ac138403b8022023c4f889f513f6253c0d1847300b900be0eb87070c8e042a009c0050026015c07b8a2c80270014009887110d200641f2883902021342009c3f50032003c00989108037019c2a584ab03e611dc08e401381ee28c2002c565016a001452a8047002a157c43880058aca009405a8565017202c400983e500360dd401d871f000a015428080ce802702d405c80b10aca004c017886b0aca02d400980b9005e219c434808910de0654029408983ce022205cc5650abe21ca05bc4bb110502d62b2886d0abe0092044c63505be0162031c54b09220ed428f849708a9003e00783e50112018a059c1070b2d02b62b8855508bd028e0f9817f0c2d028617a817e80af015c486409d882601bc25783d08137105c2a3409184d201c42ac408b8022259201fc0710a2610dc01f822280f30f5c0a083eb08ee134c26180a1049e039c05f406580ca05bc258829680ef0f9c032809a809711cc5538077089617cc1c883fd0225009e00381ce803f09142c240098122235a003c011000e089c00f4007804e0024003808a804f009c00480070945009e04e8009003e001c013800d0e4e01e2013c1bd000e007c004809d016a009c04e80b3000e007c004804b0452028c2d080af01fa23e2025c925107e060c0564027837a001c00f8009016a001c004801f037a009c025883e816b247401380a3123d02ce00f85bb00e200ec2dc8009000e247403f80ad81fa23da04ec0070012010a045c735122d01e648e80fb11d5012e49680c91269002600f822700220024025801f0116001c04e82290146168405780f700f1012e00f808b000e06f40568027845203842d08071004e02bc02585dd0b9e19b2057c071015e04b2013c22900e20234098802709fe0494179816b0b9e14ba056c009013b03dc54140098012027400f8261011608a42d081bd01c2) (ReplayFast.packedGroup 6 0x84015402f8056000401381d500d617f42fa81c1056e0a840028067008e28ba015c011054200a4013801f000a25e44b888c111c201ac00c896f008e019c4ba40298022007c0de8001005a029c015802912e20a8447086c30002009c00f88e1003225bc1ca87a303aa227c06d86a90e4600dc191823f046e16f42f386150c360c0c352863f06be199432d8217059611fc25b83d50802058a014c01f092a008607d8083004e03ec00c80210002060c2214013804e084c108823d042a004a013c011000200b4003808f005205a4167802701f600a40028007011e05a40de806702b100a60038a01000e0f6a013c007129d007e00f80ff004d007e07b801e804300040ea8005005a021c4b78a3f0096290a00fc011000a1c7400f802114ea00fc519402180221c7400081d500420014000897f14f21a6c0258a7080430014008871d003e0f940808366803f00040ea873303f6261c53b8a35012204d200dc2510c4d005e07e8a7480271314000400f800a005c012400d800208540d585e70bde06fc11e80d905ea08dc002822d05e602c400788d1116e164c06d800d14d1003e05882150356179c2f785e9000a08b438a8013001e2362009c0b11179003e000826d042a0a2c15a400d8aea0a12005c63d00dd00261078255011e08f40128005000200b40fe866700120d74005800d00d202c406085870d9a003c2ac88c901b622ba007c00115c217f41af807b116d00360008a1f0d2615640df826915c217b42f2821d06060c140198a7080170d74000800b143e15641348037073229c2005c005000200b403480b101d603042c3867a80130004107823d001a1a4c2ac82690016003c01a80130162002452d401394ba00640818918801f083c12a8005000200b400788d301b6297412388b88017083c12a823d000a0004016800b0e46003c52e824711a6000406d88b8801f083c12a8005000201a400488cf01b622d2006ca1f0012286a005c3770002161c1cb8a71001300141f286250a2500160028203001200840ed4009801200140ed8203144e27940128a8101ee172c498400983b6002410180f9135e023400f400980360016006800b0002076c1018071000a156400485fd13ae298400c80d6801b00040ed820300e200142ac80090bfa01ca005c00103b6080c03880050ab200242fe8ad5024a04041fe837d08e201fc5308a8d0a3a2a2a004c011000a000454a8a6b09ce1b42002c00701310006000800d14e600340ff8001800a00040068048800b003c00580070012023c018800d000a004c107823d00221ffc3fd88d314ce29c406185f50bda2b542f2821d0052075c0e38393035602ac059863908fe12dc28c840107fe18a432b8274802700340038005045a0854007800b0012023c01880110ffe1fec4698a6714e222e4009802994ba006438240138a9a192c2cb8ad509ea075c1c981c704c618e428d837908fe12dc1ea8569025e024a007c007005200c4002800f002600bc11583130ae100be0d0803c80270844109822b0341003e00680070052003c0fb85230c6a00141a680ad045a00bc10a812b07660e440058009011e297453b801312320a7422c86ac8017001c014800f0062003400280fd09ca0bcc005803d034207dc2918635025602b411680fb005e03dc00988e6805f071425f400b801a03ec4d0800d000e0024047800b042a12d427a400b800e00240478031000a00340eb800f01f603dc020898b005203f427282f30022083c11e81a1018617b42f281ad05220a64495800b027a00bc547404181ee0064351403d80ae084a007c00d10fa03f4006887d001e001c004808f09ca226c15c803d11260f6444c403d801e003443e8897000a001c004808f11360ae41798899015a0a6410a86f5035e074c2f380590bde0d1c1de80a280630034002803100da108a018c00d06a20012007c44d000300340028025000216a41148045112e0b0412884a90cc608c43138329006100060028025001a2a6412884ef000201b427280fd11010006002800d15320944012829f0ad6000401e800f01d900f6012856b04a2084c2be868d0c25003e0f181b1039608940dc400d800a003400782270049003e007803d12d2003c01e80fb144500f60068005012e01e40048068802f090403884a9045216840708205002a1a5c0f180950369005611485430b4d00360028071002e00f400684a900290036007844d002e00140468071007a04c428284ff001e003400480c700c2002c09f8463009a048409284b10cc20b8422a807d00b500360068726807b003c002801700430234300801f80e200542b5825101b215f40528054802f003c002803d002e289c44e81e50042160400681a51032013c02f827b05f5005e007803d000a01c43938229001a005c2d080e1015e0cac17d8315062606d42d3852f07be06440f386d71449003e003801f001e01d4004898301e62474032805c803f001c014800f00ea0014038801f0012023c0588a6b0cde29ec0288041123a0c6c541845901ea275c092810107fa10141e980e3018e018c1054075803e03dc003800f00ea01041ae8009005202c4028808f000a01c4493866f126624b414c80fd11ee24d40928101057210141e983fb0dea031c08681d3043211c41c8837b0b4501d603a80fb001e01da03ac0fb000e0024007806501fa)) (q (ReplayFast.packedGroup 4 0x6a40128061000f007c00380090032010a004c009000e002c4b9806d09ca03f44bf400b800e03ec006806d0e8100260058009000e1c2c0038001004e075406a82f8801b001c516400b801203ec003801114cd00260038009054e00041ca8007004e075400f89730f5e156456a826915c2199432d8037007218fc1af84d7091210c405e8137059a0b4419c40099316001e000802703aa0014016802100e215640098269000e17f4004800b13220b3c03488c31142036c01b8391072e26344bd80050d9e0afc17982f50c5a0a142b8400b803e00040108071004e1564003800915aa001400c851307ca23b41fe837907220e5c1b684bf11d10026003802100e2000401381d5003e001407d80090032144c1fe844b12450026000802703aa0084038801301f6156400385fd04d20044002802d14c60b3c03488cf116a03e406d89cf006e0afc17982f5013a0e442c38151001615dc33e40078022001c00480050e6a03ec0ba898880131cc400c8a5a800f0084000802d00520b3c03880130022009c0ea8007000a00ac17982f5001a05442d08353047a1a4c01780fb015a0022017c97d0532267a015c0110056250407e897c8057004407d80f913a100a6008899d01f629b2010c0290022007c0028021117e242c489806b082e00bc28989088043) (q (ReplayFast.packedGroup 3 0xc2e28001000e03ec0c1896e800f28a40c18000800700240058003000e0122001c005004a08a4004800b001a000c03681bb0b3a139400782410036189c2a28146801f001401285a904820024005830d0cc6005a006c005004a08a42d482410952083c108824d040a0054189869703c200ea005c00f00e2002c003800500c203ec00985fb1435002e0388007000a25342d4801c8013001c002800103520094004896712c201c404580f711be17ec4b180fd030624e2004c0090016003407d81a9004a001c50d8013800e000407c89bd0306004450e400d8352009400382b2801706a40128007000a0acc03885fa8013) (ReplayFast.packedGroup 0 0x8800300a6000c011800502e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20726 : (runProg 6 (evenMask 217) (s20726,get4 s20726 0) p20726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h61 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u57 := (R u53 (R u49 Z2499 49) 53)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u54 := (R u61 (R u53 (R u49 Z2686 49) 53) 61)
  have u55 := (R u61 (R u53 (R u49 Z2692 49) 53) 61)
  have u37 := (R u61 (R u53 (R u49 Z2698 49) 53) 61)
  have u21 := (R u61 (R u53 (R u49 Z2699 49) 53) 61)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have good : Claims4 f s20726 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6512 u89 89),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1040,(R (R Z7514 u37 37) u89 89),Z1040,Z1040⟩,Z1995,Z3555⟩,⟨⟨Z276,(R (R Z6834 u54 54) u89 89),Z276,Z276⟩,⟨(R u96 Z1235 96),(R (R (R Z7723 u54 54) u55 55) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2248 48),Z4867⟩,⟨⟨(R u9 Z460 9),Z7209,(R u9 Z460 9),(R u9 Z460 9)⟩,(R (R Z1518 u89 89) u125 125),(R u112 Z2478 112),Z5651⟩,⟨⟨Z735,(R (R Z7347 u75 75) u89 89),Z735,Z735⟩,Z1798,(R u61 Z3109 61),(R Z6092 u122 122)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6620 u37 37) u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R Z7582 u89 89),Z1124,Z1124⟩,Z2024,Z3647⟩,⟨⟨Z297,(R Z6922 u75 75),Z297,Z297⟩,⟨Z1330,(R (R (R Z7813 u37 37) u55 55) u123 123),Z1330,Z1330⟩,Z2295,Z5028⟩,⟨⟨(R Z509 u73 73),(R (R Z7245 u89 89) u122 122),(R Z509 u73 73),(R Z509 u73 73)⟩,(R u32 Z1575 32),(R (R Z2676 u114 114) u115 115),Z5724⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7371 u37 37) u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1848,(R u48 (R u32 Z3284 32) 48),(R (R Z6245 u21 21) u75 75)⟩⟩,⟨⟨⟨Z175,(R Z6761 u122 122),Z175,Z175⟩,⟨Z1175,(R (R Z7649 u21 21) u122 122),Z1175,Z1175⟩,(R u112 Z2067 112),Z3763⟩,⟨⟨Z341,(R (R Z7056 u21 21) u75 75),Z341,Z341⟩,(R (R Z1408 u89 89) u123 123),(R u112 Z2376 112),Z5252⟩,⟨⟨(R Z612 u75 75),(R Z7298 u75 75),(R Z612 u75 75),(R Z612 u75 75)⟩,(R u32 Z1633 32),(R (R Z2839 u115 115) u117 117),Z5815⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7424 u21 21),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1870,Z3357,Z6316⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6803 u122 122),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1196,(R (R Z7692 u54 54) u89 89),Z1196,Z1196⟩,(R u105 Z2164 105),Z3858⟩,⟨⟨Z375,(R (R Z7176 u21 21) u75 75),Z375,Z375⟩,(R u96 Z1450 96),(R u112 Z2431 112),Z5415⟩,⟨⟨(R Z670 u73 73),(R (R Z7321 u75 75) u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2959,Z5930⟩,⟨⟨Z1016,(R Z7474 u54 54),Z1016,Z1016⟩,Z1954,Z3458,Z6428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6528 u89 89) u123 123),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z7519 u89 89) u122 122),Z1076,Z1076⟩,Z2009,Z3615⟩,⟨⟨Z283,Z6850,Z283,Z283⟩,⟨(R u96 Z1242 96),(R Z7737 u55 55),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2255 48),Z4902⟩,⟨⟨Z472,(R Z7228 u21 21),Z472,Z472⟩,(R u32 Z1534 32),(R u112 Z2484 112),Z5671⟩,⟨⟨Z749,(R Z7353 u75 75),Z749,Z749⟩,(R Z1813 u97 97),(R u61 (R u53 Z3119 53) 61),Z6120⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6668 u123 123),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R (R Z7633 u21 21) u89 89),Z1128,Z1128⟩,(R u48 Z2035 48),Z3677⟩,⟨⟨Z308,Z6953,Z308,Z308⟩,(R Z1354 u89 89),Z2330,Z5067⟩,⟨⟨Z518,(R (R Z7268 u37 37) u55 55),Z518,Z518⟩,(R u96 Z1599 96),Z2774,Z5749⟩,⟨⟨Z883,(R (R (R Z7375 u37 37) u75 75) u123 123),Z883,Z883⟩,Z1854,(R u112 (R u96 Z3310 96) 112),(R (R Z6252 u75 75) u89 89)⟩⟩,⟨⟨⟨Z180,(R (R Z6768 u75 75) u89 89),Z180,Z180⟩,⟨Z1181,(R (R Z7661 u21 21) u37 37),Z1181,Z1181⟩,(R u112 Z2074 112),Z3799⟩,⟨⟨Z345,(R Z7096 u89 89),Z345,Z345⟩,(R (R (R Z1412 u75 75) u89 89) u123 123),(R u112 Z2386 112),Z5309⟩,⟨⟨Z618,(R (R Z7303 u55 55) u75 75),Z618,Z618⟩,(R u96 Z1645 96),(R Z2866 u54 54),Z5842⟩,⟨⟨(R Z983 u81 81),(R (R Z7430 u21 21) u55 55),(R Z983 u81 81),(R Z983 u81 81)⟩,(R (R Z1918 u97 97) u117 117),Z3385,(R Z6344 u123 123)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6819 u21 21),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R Z7699 u89 89),Z1200,Z1200⟩,(R u105 Z2171 105),Z3862⟩,⟨⟨Z386,(R Z7182 u75 75),Z386,Z386⟩,(R u96 Z1457 96),(R u112 Z2435 112),Z5505⟩,⟨⟨Z694,(R (R Z7327 u54 54) u75 75),Z694,Z694⟩,Z1753,Z3009,Z5960⟩,⟨⟨Z1024,(R (R Z7481 u54 54) u123 123),Z1024,Z1024⟩,Z1958,Z3495,(R (R Z6449 u21 21) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6552 u54 54),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1093 u81 81) u117 117),(R (R Z7542 u37 37) u55 55),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,Z2016,Z3619⟩,⟨⟨Z287,(R Z6854 u123 123),Z287,Z287⟩,⟨(R u9 Z1257 9),(R Z7783 u55 55),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 Z2274 112),Z4921⟩,⟨⟨Z498,(R (R Z7233 u21 21) u54 54),Z498,Z498⟩,(R u96 Z1548 96),Z2646,Z5697⟩,⟨⟨(R Z772 u75 75),(R (R Z7358 u55 55) u75 75),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1818,(R (R Z3207 u122 122) u125 125),(R Z6156 u55 55)⟩⟩,⟨⟨⟨Z159,(R (R Z6692 u55 55) u122 122),Z159,Z159⟩,⟨Z1139,(R (R (R Z7638 u21 21) u54 54) u89 89),Z1139,Z1139⟩,(R u48 Z2045 48),Z3719⟩,⟨⟨Z328,(R (R Z6971 u21 21) u89 89),Z328,Z328⟩,(R (R Z1358 u89 89) u122 122),(R u105 Z2339 105),Z5156⟩,⟨⟨Z531,(R (R Z7283 u54 54) u55 55),Z531,Z531⟩,(R u96 Z1603 96),(R (R Z2783 u114 114) u117 117),Z5773⟩,⟨⟨Z920,(R (R (R Z7392 u55 55) u75 75) u122 122),Z920,Z920⟩,Z1859,Z3331,(R Z6272 u75 75)⟩⟩,⟨⟨⟨Z186,(R Z6773 u75 75),Z186,Z186⟩,⟨Z1187,(R (R (R Z7665 u21 21) u37 37) u123 123),Z1187,Z1187⟩,(R u121 (R u105 Z2115 105) 121),Z3828⟩,⟨⟨Z349,(R Z7119 u89 89),Z349,Z349⟩,(R u32 Z1425 32),(R u48 Z2402 48),Z5362⟩,⟨⟨Z648,(R (R Z7309 u75 75) u89 89),Z648,Z648⟩,(R u96 Z1651 96),Z2872,Z5859⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z7435 u89 89),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,(R (R Z1923 u97 97) u117 117),Z3432,Z6368⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6824 u21 21) u54 54),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1212 32),(R (R Z7706 u37 37) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2189,Z3874⟩,⟨⟨Z405,Z7188,Z405,Z405⟩,(R u61 Z1485 61),(R u48 Z2462 48),Z5558⟩,⟨⟨Z704,(R (R Z7334 u21 21) u75 75),Z704,Z704⟩,(R (R Z1761 u97 97) u114 114),Z3054,Z5996⟩,⟨⟨Z1029,(R Z7503 u21 21),Z1029,Z1029⟩,Z1969,Z3501,(R Z6472 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6584 u54 54),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1116 u21 21),(R (R Z7567 u21 21) u89 89),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2020,Z3641⟩,⟨⟨Z293,(R (R Z6860 u37 37) u122 122),Z293,Z293⟩,⟨Z1316,(R (R (R Z7808 u37 37) u54 54) u55 55),Z1316,Z1316⟩,(R u112 Z2281 112),Z4979⟩,⟨⟨Z504,(R (R Z7240 u37 37) u89 89),Z504,Z504⟩,(R u96 Z1558 96),(R (R Z2651 u50 50) u51 51),Z5705⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7364 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1834,(R (R Z3260 u123 123) u125 125),(R Z6216 u54 54)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6752 u21 21),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1145,(R (R Z7644 u21 21) u37 37),Z1145,Z1145⟩,(R u112 Z2058 112),Z3759⟩,⟨⟨Z332,(R (R Z6984 u37 37) u89 89),Z332,Z332⟩,Z1375,(R u48 Z2360 48),Z5196⟩,⟨⟨Z590,(R Z7294 u75 75),Z590,Z590⟩,(R u96 Z1607 96),(R (R Z2834 u115 115) u117 117),Z5787⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7408 u122 122),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1866,Z3339,(R (R Z6288 u75 75) u123 123)⟩⟩,⟨⟨⟨Z191,(R Z6788 u54 54),Z191,Z191⟩,⟨Z1192,(R (R (R Z7683 u21 21) u55 55) u123 123),Z1192,Z1192⟩,Z2156,Z3852⟩,⟨⟨Z353,(R Z7143 u123 123),Z353,Z353⟩,(R u96 Z1440 96),(R u48 Z2410 48),Z5381⟩,⟨⟨Z659,(R Z7314 u75 75),Z659,Z659⟩,(R u96 Z1657 96),Z2890,Z5868⟩,⟨⟨Z999,(R (R Z7440 u55 55) u89 89),Z999,Z999⟩,(R (R Z1948 u37 37) u54 54),Z3437,(R Z6396 u123 123)⟩⟩,⟨⟨⟨Z262,(R Z6829 u89 89),Z262,Z262⟩,⟨(R u32 Z1219 32),(R (R (R Z7710 u37 37) u89 89) u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u105 Z2217 105),Z3881⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z7198 u55 55),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R (R Z1514 u89 89) u125 125),(R u112 Z2473 112),Z5616⟩,⟨⟨Z719,(R (R (R Z7339 u21 21) u55 55) u75 75),Z719,Z719⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z3099 u122 122) u123 123),(R Z6024 u123 123)⟩,⟨⟨Z1036,(R (R Z7508 u21 21) u55 55),Z1036,Z1036⟩,Z1974,Z3510,(R Z6500 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6516 u54 54) u89 89),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R Z7516 u89 89),Z1041,Z1041⟩,Z2004,Z3564⟩,⟨⟨Z277,(R (R Z6835 u55 55) u89 89),Z277,Z277⟩,⟨(R u96 Z1236 96),(R (R (R Z7724 u54 54) u89 89) u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2249 48),Z4875⟩,⟨⟨(R u9 Z462 9),(R Z7216 u89 89),(R u9 Z462 9),(R u9 Z462 9)⟩,(R u32 Z1523 32),(R u112 Z2479 112),Z5657⟩,⟨⟨Z741,(R (R (R Z7348 u54 54) u75 75) u89 89),Z741,Z741⟩,Z1800,(R u61 (R u53 Z3113 53) 61),Z6104⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6624 u37 37) u123 123),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R (R Z7583 u54 54) u89 89),Z1125,Z1125⟩,Z2025,Z3649⟩,⟨⟨Z298,(R Z6923 u75 75),Z298,Z298⟩,Z1333,(R (R Z2317 u37 37) u41 41),Z5053⟩,⟨⟨(R Z510 u73 73),(R (R Z7246 u89 89) u123 123),(R Z510 u73 73),(R Z510 u73 73)⟩,(R u32 Z1577 32),(R (R Z2677 u114 114) u115 115),Z5745⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7372 u37 37) u54 54) u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1850,(R u112 (R u96 Z3300 96) 112),(R (R Z6247 u21 21) u75 75)⟩⟩,⟨⟨⟨Z176,(R Z6764 u75 75),Z176,Z176⟩,⟨Z1177,(R (R Z7650 u21 21) u123 123),Z1177,Z1177⟩,(R u112 Z2070 112),Z3764⟩,⟨⟨Z342,(R Z7058 u75 75),Z342,Z342⟩,(R (R (R Z1409 u75 75) u89 89) u123 123),(R u112 Z2377 112),Z5257⟩,⟨⟨(R Z614 u75 75),(R (R Z7299 u37 37) u75 75),(R Z614 u75 75),(R Z614 u75 75)⟩,(R u32 Z1642 32),Z2840,Z5816⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7425 u21 21),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1899,Z3359,Z6328⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6804 u123 123),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,(R (R Z7693 u55 55) u89 89),Z1197,Z1197⟩,(R u105 Z2166 105),Z3859⟩,⟨⟨Z377,(R (R Z7177 u75 75) u89 89),Z377,Z377⟩,(R u96 Z1451 96),(R u112 Z2432 112),Z5416⟩,⟨⟨Z671,(R Z7322 u75 75),Z671,Z671⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2962,(R Z5934 u54 54)⟩,⟨⟨Z1017,(R Z7476 u122 122),Z1017,Z1017⟩,Z1955,Z3460,(R Z6432 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1089 u81 81),(R (R Z7520 u89 89) u123 123),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2010,Z3616⟩,⟨⟨Z284,(R Z6851 u54 54),Z284,Z284⟩,⟨(R u96 Z1244 96),(R (R Z7760 u54 54) u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2261 48),Z4904⟩,⟨⟨Z475,(R Z7229 u21 21),Z475,Z475⟩,(R u32 Z1535 32),(R u112 Z2487 112),Z5679⟩,⟨⟨Z764,(R (R Z7354 u37 37) u75 75),Z764,Z764⟩,(R (R Z1814 u97 97) u115 115),(R u61 (R u53 Z3120 53) 61),Z6136⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z6676 u54 54) u55 55),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1130,(R (R Z7634 u21 21) u89 89),Z1130,Z1130⟩,(R u48 Z2038 48),Z3708⟩,⟨⟨Z309,(R Z6956 u122 122),Z309,Z309⟩,(R (R Z1355 u89 89) u122 122),(R u105 Z2332 105),Z5132⟩,⟨⟨Z519,(R (R Z7269 u37 37) u122 122),Z519,Z519⟩,(R u96 Z1600 96),Z2776,Z5751⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7384 u55 55) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1856,Z3318,(R Z6260 u75 75)⟩⟩,⟨⟨⟨Z183,(R Z6769 u75 75),Z183,Z183⟩,⟨Z1184,(R (R (R Z7662 u21 21) u37 37) u54 54),Z1184,Z1184⟩,(R u112 Z2076 112),Z3800⟩,⟨⟨Z346,(R (R Z7107 u21 21) u89 89),Z346,Z346⟩,(R u32 Z1414 32),(R u112 Z2387 112),Z5311⟩,⟨⟨Z621,(R (R Z7305 u75 75) u123 123),Z621,Z621⟩,(R u96 Z1647 96),Z2867,Z5846⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7431 u21 21) u122 122),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R Z1919 u97 97),Z3393,Z6352⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6820 u21 21),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),(R (R Z7700 u54 54) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2177,Z3863⟩,⟨⟨Z400,(R (R Z7183 u54 54) u75 75),Z400,Z400⟩,(R u96 Z1458 96),(R u112 Z2436 112),Z5507⟩,⟨⟨Z695,(R (R Z7328 u55 55) u75 75),Z695,Z695⟩,Z1756,(R (R Z3020 u51 51) u57 57),Z5964⟩,⟨⟨Z1025,(R Z7490 u89 89),Z1025,Z1025⟩,Z1960,Z3496,(R Z6456 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6556 u55 55),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1094 u81 81) u117 117),(R (R Z7544 u37 37) u123 123),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,Z2017,Z3632⟩,⟨⟨Z288,(R Z6857 u37 37),Z288,Z288⟩,⟨(R (R Z1276 u17 17) u57 57),(R (R Z7788 u54 54) u122 122),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u112 Z2275 112),Z4924⟩,⟨⟨Z499,(R (R Z7234 u21 21) u55 55),Z499,Z499⟩,(R u96 Z1549 96),Z2647,Z5699⟩,⟨⟨(R Z773 u75 75),(R (R Z7359 u75 75) u122 122),(R Z773 u75 75),(R Z773 u75 75)⟩,Z1821,Z3211,(R Z6160 u122 122)⟩⟩,⟨⟨⟨Z161,(R Z6737 u89 89),Z161,Z161⟩,⟨Z1140,(R (R (R Z7639 u21 21) u55 55) u89 89),Z1140,Z1140⟩,(R u48 Z2047 48),Z3741⟩,⟨⟨Z329,(R (R Z6974 u21 21) u37 37),Z329,Z329⟩,(R Z1359 u122 122),(R Z2345 u125 125),Z5164⟩,⟨⟨Z565,(R (R Z7284 u54 54) u122 122),Z565,Z565⟩,(R u96 Z1604 96),(R (R Z2785 u114 114) u117 117),Z5784⟩,⟨⟨Z923,(R (R (R Z7393 u55 55) u75 75) u123 123),Z923,Z923⟩,Z1860,Z3333,(R (R Z6276 u54 54) u75 75)⟩⟩,⟨⟨⟨Z187,(R (R Z6775 u55 55) u75 75),Z187,Z187⟩,⟨Z1189,(R (R Z7674 u21 21) u55 55),Z1189,Z1189⟩,(R u121 (R u105 Z2121 105) 121),Z3829⟩,⟨⟨Z350,(R (R Z7120 u37 37) u89 89),Z350,Z350⟩,(R u32 Z1426 32),(R u48 Z2403 48),Z5363⟩,⟨⟨Z652,(R Z7310 u75 75),Z652,Z652⟩,(R u96 Z1652 96),Z2878,Z5861⟩,⟨⟨Z989,(R (R Z7436 u37 37) u89 89),Z989,Z989⟩,Z1924,Z3433,(R Z6384 u54 54)⟩⟩,⟨⟨⟨Z244,(R (R Z6825 u21 21) u55 55),Z244,Z244⟩,⟨(R u32 Z1215 32),(R (R (R Z7707 u37 37) u54 54) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2209,Z3875⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z7190 u21 21),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,Z1500,(R u48 Z2469 48),Z5583⟩,⟨⟨Z706,(R (R (R Z7335 u21 21) u37 37) u75 75),Z706,Z706⟩,(R (R Z1762 u97 97) u114 114),Z3077,Z6008⟩,⟨⟨Z1030,(R (R Z7504 u21 21) u37 37),Z1030,Z1030⟩,Z1970,Z3503,(R (R Z6476 u21 21) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6592 u122 122),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1119 u21 21) u54 54),(R Z7578 u89 89),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,Z2021,Z3642⟩,⟨⟨Z294,(R (R Z6861 u37 37) u123 123),Z294,Z294⟩,⟨Z1317,(R (R (R Z7809 u37 37) u54 54) u122 122),Z1317,Z1317⟩,(R u112 Z2285 112),Z4985⟩,⟨⟨Z505,(R Z7242 u89 89),Z505,Z505⟩,(R u96 Z1559 96),(R (R Z2652 u50 50) u51 51),Z5706⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7365 u54 54) u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1845,Z3264,(R Z6224 u122 122)⟩⟩,⟨⟨⟨Z172,(R Z6753 u89 89),Z172,Z172⟩,⟨Z1147,(R Z7646 u21 21),Z1147,Z1147⟩,(R u112 Z2061 112),Z3760⟩,⟨⟨Z333,(R (R Z6987 u54 54) u89 89),Z333,Z333⟩,Z1376,(R u48 Z2362 48),Z5202⟩,⟨⟨Z591,(R (R Z7295 u21 21) u75 75),Z591,Z591⟩,(R u96 Z1608 96),(R (R Z2835 u115 115) u117 117),Z5801⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7409 u123 123),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1867,Z3341,Z6300⟩⟩,⟨⟨⟨Z192,(R Z6794 u21 21),Z192,Z192⟩,⟨Z1193,(R Z7688 u89 89),Z1193,Z1193⟩,(R Z2158 u41 41),Z3854⟩,⟨⟨Z354,(R Z7173 u75 75),Z354,Z354⟩,(R u96 Z1444 96),(R u112 Z2428 112),Z5389⟩,⟨⟨Z660,(R (R Z7315 u54 54) u75 75),Z660,Z660⟩,(R u96 Z1658 96),Z2891,Z5869⟩,⟨⟨Z1005,(R (R Z7441 u89 89) u122 122),Z1005,Z1005⟩,(R Z1950 u54 54),Z3452,(R Z6408 u89 89)⟩⟩,⟨⟨⟨Z263,(R Z6830 u89 89),Z263,Z263⟩,⟨(R u32 Z1221 32),(R (R Z7718 u54 54) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u105 Z2226 105),Z4789⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z7202,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,(R (R Z1515 u89 89) u125 125),(R u112 Z2474 112),Z5624⟩,⟨⟨Z720,(R (R Z7343 u75 75) u89 89),Z720,Z720⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3101 u122 122) u123 123),Z6036⟩,⟨⟨Z1037,(R (R Z7510 u21 21) u123 123),Z1037,Z1037⟩,Z1976,Z3512,(R (R Z6501 u37 37) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6520 u55 55) u89 89),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,(R (R Z7517 u54 54) u89 89),Z1070,Z1070⟩,Z2006,Z3568⟩,⟨⟨Z281,(R (R Z6836 u89 89) u122 122),Z281,Z281⟩,⟨(R u96 Z1238 96),(R (R (R Z7725 u54 54) u89 89) u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2253 48),Z4888⟩,⟨⟨(R u9 Z469 9),Z7221,(R u9 Z469 9),(R u9 Z469 9)⟩,(R u32 Z1530 32),(R u112 Z2481 112),Z5660⟩,⟨⟨Z743,(R (R (R Z7349 u55 55) u75 75) u89 89),Z743,Z743⟩,Z1809,(R u61 (R u53 Z3114 53) 61),(R Z6108 u75 75)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6656 u54 54),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1126,(R (R Z7584 u55 55) u89 89),Z1126,Z1126⟩,Z2027,Z3651⟩,⟨⟨Z299,(R Z6934 u21 21),Z299,Z299⟩,Z1347,(R u105 Z2326 105),Z5055⟩,⟨⟨Z511,(R Z7252 u54 54),Z511,Z511⟩,(R u32 Z1578 32),(R (R Z2678 u114 114) u115 115),Z5746⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7373 u37 37) u55 55) u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1852,(R u112 (R u96 Z3306 96) 112),(R (R Z6248 u21 21) u75 75)⟩⟩,⟨⟨⟨Z177,(R Z6766 u75 75),Z177,Z177⟩,⟨Z1178,(R (R Z7652 u21 21) u37 37),Z1178,Z1178⟩,(R u112 Z2071 112),Z3793⟩,⟨⟨Z343,(R Z7059 u75 75),Z343,Z343⟩,(R (R (R Z1410 u75 75) u89 89) u123 123),(R u112 Z2378 112),Z5276⟩,⟨⟨(R Z616 u75 75),(R Z7301 u75 75),(R Z616 u75 75),(R Z616 u75 75)⟩,(R u96 Z1643 96),(R (R Z2862 u54 54) u55 55),Z5834⟩,⟨⟨Z967,(R Z7428 u21 21),Z967,Z967⟩,Z1901,Z3373,(R Z6332 u54 54)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6807 u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R (R Z7695 u89 89) u123 123),Z1198,Z1198⟩,(R u105 Z2167 105),Z3860⟩,⟨⟨Z379,(R Z7179 u75 75),Z379,Z379⟩,(R u96 Z1452 96),(R u112 Z2433 112),Z5453⟩,⟨⟨Z676,(R Z7323 u75 75),Z676,Z676⟩,Z1749,Z2965,(R Z5942 u122 122)⟩,⟨⟨Z1018,(R (R Z7479 u54 54) u55 55),Z1018,Z1018⟩,Z1956,Z3488,(R Z6440 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6540 u37 37),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z7525,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,Z2014,Z3617⟩,⟨⟨Z285,(R Z6852 u55 55),Z285,Z285⟩,⟨(R u96 Z1245 96),(R (R Z7761 u54 54) u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2269 112),Z4909⟩,⟨⟨Z496,(R (R Z7230 u21 21) u37 37),Z496,Z496⟩,(R u96 Z1546 96),Z2628,Z5686⟩,⟨⟨Z765,(R Z7356 u75 75),Z765,Z765⟩,(R (R Z1815 u97 97) u115 115),(R u61 (R u53 Z3125 53) 61),Z6148⟩⟩,⟨⟨⟨Z141,(R (R Z6680 u54 54) u122 122),Z141,Z141⟩,⟨Z1131,(R (R (R Z7635 u21 21) u37 37) u89 89),Z1131,Z1131⟩,(R u48 Z2039 48),Z3710⟩,⟨⟨Z310,(R Z6957 u123 123),Z310,Z310⟩,(R (R Z1356 u89 89) u122 122),(R u105 Z2334 105),Z5137⟩,⟨⟨Z522,(R Z7278 u54 54),Z522,Z522⟩,(R u96 Z1601 96),(R (R Z2781 u114 114) u117 117),Z5752⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7386 u75 75) u123 123),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1857,Z3326,(R (R Z6262 u37 37) u75 75)⟩⟩,⟨⟨⟨Z184,(R Z6770 u75 75),Z184,Z184⟩,⟨Z1185,(R (R (R Z7663 u21 21) u37 37) u55 55),Z1185,Z1185⟩,(R u105 Z2110 105),Z3823⟩,⟨⟨Z347,(R (R Z7110 u21 21) u37 37),Z347,Z347⟩,(R u32 Z1419 32),(R u112 Z2388 112),Z5317⟩,⟨⟨Z622,(R Z7307 u75 75),Z622,Z622⟩,(R u96 Z1648 96),Z2869,Z5849⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R Z7432 u21 21) u123 123),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R (R Z1920 u97 97) u117 117),Z3394,(R Z6356 u21 21)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6821 u21 21) u37 37),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1209 32),(R (R Z7701 u55 55) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2180,Z3866⟩,⟨⟨Z403,(R (R Z7184 u55 55) u75 75),Z403,Z403⟩,Z1466,(R u112 Z2437 112),Z5531⟩,⟨⟨Z697,(R (R (R Z7332 u21 21) u75 75) u89 89),Z697,Z697⟩,(R (R Z1759 u97 97) u114 114),(R (R Z3023 u51 51) u57 57),Z5972⟩,⟨⟨Z1027,Z7491,Z1027,Z1027⟩,Z1962,Z3498,(R Z6460 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6560 u122 122),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z7555 u123 123),Z1095,Z1095⟩,Z2018,Z3633⟩,⟨⟨Z289,(R (R Z6858 u37 37) u54 54),Z289,Z289⟩,⟨Z1307,(R (R Z7789 u54 54) u123 123),Z1307,Z1307⟩,(R u112 Z2279 112),Z4940⟩,⟨⟨Z501,(R Z7238 u89 89),Z501,Z501⟩,(R u96 Z1556 96),Z2648,Z5701⟩,⟨⟨Z774,(R (R Z7360 u75 75) u123 123),Z774,Z774⟩,Z1822,Z3257,(R Z6172 u75 75)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z6750,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1142,(R (R (R Z7640 u21 21) u89 89) u122 122),Z1142,Z1142⟩,(R u48 Z2048 48),Z3756⟩,⟨⟨Z330,(R Z6982 u89 89),Z330,Z330⟩,Z1371,(R u48 Z2351 48),Z5189⟩,⟨⟨Z567,(R (R Z7285 u54 54) u123 123),Z567,Z567⟩,(R u96 Z1605 96),(R Z2786 u114 114),Z5785⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7400 u89 89),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1864,Z3335,(R (R Z6280 u55 55) u75 75)⟩⟩,⟨⟨⟨Z188,(R Z6781 u21 21),Z188,Z188⟩,⟨Z1190,(R (R (R Z7678 u21 21) u54 54) u55 55),Z1190,Z1190⟩,(R u105 (R (R Z2131 u73 73) u97 97) 105),Z3830⟩,⟨⟨Z351,(R (R Z7123 u54 54) u89 89),Z351,Z351⟩,(R u32 Z1431 32),(R u48 Z2405 48),Z5369⟩,⟨⟨Z653,(R Z7311 u75 75),Z653,Z653⟩,(R u96 Z1654 96),Z2887,Z5865⟩,⟨⟨Z992,(R Z7438 u89 89),Z992,Z992⟩,Z1937,Z3434,(R Z6388 u55 55)⟩⟩,⟨⟨⟨Z247,(R (R Z6826 u21 21) u122 122),Z247,Z247⟩,⟨(R u32 Z1216 32),(R (R (R Z7708 u37 37) u55 55) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2211 u41 41),Z3876⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z7191 u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1506,(R u48 Z2471 48),Z5592⟩,⟨⟨Z715,(R (R Z7337 u21 21) u75 75),Z715,Z715⟩,(R (R Z1763 u97 97) u114 114),Z3078,(R Z6012 u54 54)⟩,⟨⟨Z1031,(R Z7506 u21 21),Z1031,Z1031⟩,Z1971,Z3505,(R (R Z6484 u21 21) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z6596 u123 123),Z87,Z87⟩,⟨(R Z1121 u54 54),(R Z7579 u89 89),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2022,Z3644⟩,⟨⟨Z295,(R (R Z6874 u54 54) u55 55),Z295,Z295⟩,⟨Z1327,(R (R (R Z7810 u37 37) u54 54) u123 123),Z1327,Z1327⟩,(R u112 Z2286 112),Z5001⟩,⟨⟨(R Z506 u73 73),(R (R Z7243 u54 54) u89 89),(R Z506 u73 73),(R Z506 u73 73)⟩,(R u96 Z1560 96),Z2673,Z5707⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7366 u55 55) u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1846,(R u48 (R u32 Z3280 32) 48),(R Z6234 u75 75)⟩⟩,⟨⟨⟨Z173,Z6758,Z173,Z173⟩,⟨Z1148,(R (R Z7647 u21 21) u54 54),Z1148,Z1148⟩,(R u112 Z2064 112),Z3761⟩,⟨⟨Z334,(R Z7007 u123 123),Z334,Z334⟩,Z1380,(R u48 Z2364 48),Z5235⟩,⟨⟨Z605,(R (R Z7296 u75 75) u89 89),Z605,Z605⟩,Z1624,(R (R Z2836 u115 115) u117 117),Z5810⟩,⟨⟨Z936,(R Z7412 u89 89),Z936,Z936⟩,Z1868,Z3351,(R Z6306 u89 89)⟩⟩,⟨⟨⟨Z193,(R Z6795 u89 89),Z193,Z193⟩,⟨Z1194,(R (R Z7689 u37 37) u89 89),Z1194,Z1194⟩,(R Z2159 u41 41),Z3855⟩,⟨⟨Z366,(R Z7174 u75 75),Z366,Z366⟩,(R u96 Z1445 96),(R u112 Z2429 112),Z5413⟩,⟨⟨(R Z666 u73 73),(R (R Z7316 u55 55) u75 75),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1712,Z2892,Z5870⟩,⟨⟨Z1014,(R Z7448 u54 54),Z1014,Z1014⟩,Z1951,Z3455,Z6412⟩⟩,⟨⟨⟨Z267,(R (R Z6831 u37 37) u89 89),Z267,Z267⟩,⟨(R u96 Z1229 96),(R (R Z7719 u55 55) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2240 u75 75) u123 123),Z4843⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R Z7203 u21 21),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R Z1516 u125 125),(R u112 Z2475 112),Z5637⟩,⟨⟨Z721,(R (R Z7344 u75 75) u89 89),Z721,Z721⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u61 (R u53 Z3107 53) 61),(R Z6040 u75 75)⟩,⟨⟨Z1038,(R Z7512 u89 89),Z1038,Z1038⟩,Z1977,Z3528,(R (R Z6502 u37 37) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R Z6524 u89 89) u122 122),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1071,(R (R Z7518 u55 55) u89 89),Z1071,Z1071⟩,Z2007,Z3613⟩,⟨⟨Z282,(R Z6843 u54 54),Z282,Z282⟩,⟨(R u96 Z1241 96),(R (R (R Z7728 u55 55) u89 89) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2254 48),Z4900⟩,⟨⟨Z471,(R (R Z7227 u21 21) u89 89),Z471,Z471⟩,(R u32 Z1532 32),(R u112 Z2482 112),Z5662⟩,⟨⟨Z748,(R (R (R Z7350 u75 75) u89 89) u122 122),Z748,Z748⟩,(R (R Z1812 u97 97) u115 115),(R u61 Z3115 61),Z6112⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6664 u122 122),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R (R Z7623 u54 54) u55 55),Z1127,Z1127⟩,Z2028,Z3672⟩,⟨⟨Z300,Z6946,Z300,Z300⟩,Z1350,(R u105 Z2328 105),Z5061⟩,⟨⟨(R u9 Z513 9),(R Z7260 u54 54),(R u9 Z513 9),(R u9 Z513 9)⟩,(R u32 Z1580 32),(R Z2680 u114 114),Z5747⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7374 u37 37) u75 75) u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1853,(R u112 (R u96 Z3309 96) 112),(R (R Z6250 u75 75) u89 89)⟩⟩,⟨⟨⟨Z179,(R (R Z6767 u21 21) u75 75),Z179,Z179⟩,⟨Z1180,(R (R Z7656 u21 21) u55 55),Z1180,Z1180⟩,(R u112 Z2073 112),Z3794⟩,⟨⟨Z344,(R Z7070 u21 21),Z344,Z344⟩,(R (R Z1411 u75 75) u123 123),(R u112 Z2385 112),Z5284⟩,⟨⟨Z617,(R (R Z7302 u54 54) u75 75),Z617,Z617⟩,(R u96 Z1644 96),(R (R Z2864 u54 54) u55 55),Z5836⟩,⟨⟨Z968,(R (R Z7429 u21 21) u54 54),Z968,Z968⟩,Z1906,Z3378,(R Z6340 u122 122)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6818 u21 21) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1199,(R (R Z7697 u37 37) u89 89),Z1199,Z1199⟩,(R u105 Z2169 105),Z3861⟩,⟨⟨Z380,(R (R Z7180 u37 37) u75 75),Z380,Z380⟩,(R u96 Z1456 96),(R u112 Z2434 112),Z5480⟩,⟨⟨Z692,(R (R Z7324 u37 37) u75 75),Z692,Z692⟩,Z1751,Z3005,Z5956⟩,⟨⟨Z1019,(R (R Z7480 u54 54) u122 122),Z1019,Z1019⟩,Z1957,Z3489,(R Z6444 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1091 u81 81) u117 117),(R (R Z7541 u37 37) u54 54),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,Z2015,Z3618⟩,⟨⟨Z286,(R Z6853 u122 122),Z286,Z286⟩,⟨(R u96 Z1247 96),(R (R Z7773 u37 37) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2273 112),Z4915⟩,⟨⟨Z497,(R Z7232 u21 21),Z497,Z497⟩,(R u96 Z1547 96),Z2645,Z5692⟩,⟨⟨Z766,(R (R Z7357 u54 54) u75 75),Z766,Z766⟩,(R (R Z1817 u97 97) u115 115),(R Z3184 u54 54),(R Z6152 u54 54)⟩⟩,⟨⟨⟨Z158,(R (R Z6684 u54 54) u123 123),Z158,Z158⟩,⟨Z1134,(R (R Z7637 u21 21) u89 89),Z1134,Z1134⟩,(R u48 Z2044 48),Z3716⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6960 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R Z1357 u89 89) u122 122),Z2336,Z5150⟩,⟨⟨(R u9 Z528 9),(R Z7280 u122 122),(R u9 Z528 9),(R u9 Z528 9)⟩,(R u96 Z1602 96),(R (R Z2782 u114 114) u117 117),Z5760⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7388 u54 54) u55 55) u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1858,Z3328,(R (R Z6263 u37 37) u75 75)⟩⟩,⟨⟨⟨Z185,(R (R Z6771 u37 37) u75 75),Z185,Z185⟩,⟨Z1186,(R (R (R Z7664 u21 21) u37 37) u122 122),Z1186,Z1186⟩,(R u121 (R u105 Z2112 105) 121),Z3827⟩,⟨⟨Z348,(R Z7118 u89 89),Z348,Z348⟩,(R u32 Z1420 32),(R u112 Z2389 112),Z5357⟩,⟨⟨Z647,(R (R Z7308 u21 21) u75 75),Z647,Z647⟩,(R u96 Z1649 96),Z2870,Z5851⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z7434 u89 89),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,(R (R Z1922 u97 97) u117 117),Z3395,(R Z6360 u89 89)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6823 u21 21),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1210 32),(R (R Z7703 u89 89) u123 123),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2188 u122 122),Z3868⟩,⟨⟨Z404,(R (R Z7185 u75 75) u122 122),Z404,Z404⟩,(R u61 Z1479 61),(R u48 Z2458 48),Z5550⟩,⟨⟨Z702,(R (R Z7333 u21 21) u75 75),Z702,Z702⟩,(R Z1760 u97 97),Z3052,Z5992⟩,⟨⟨Z1028,(R (R Z7501 u21 21) u89 89),Z1028,Z1028⟩,Z1967,Z3500,(R (R Z6464 u21 21) u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6580,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,(R (R Z7557 u54 54) u55 55),Z1112,Z1112⟩,Z2019,Z3639⟩,⟨⟨Z290,(R (R Z6859 u37 37) u55 55),Z290,Z290⟩,⟨Z1315,(R (R Z7804 u37 37) u55 55),Z1315,Z1315⟩,(R u112 Z2280 112),Z4946⟩,⟨⟨Z503,(R Z7239 u89 89),Z503,Z503⟩,(R u96 Z1557 96),(R (R Z2650 u50 50) u51 51),Z5704⟩,⟨⟨(R Z775 u75 75),(R (R Z7362 u37 37) u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1828,(R (R Z3258 u123 123) u125 125),Z6212⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6751,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1143,(R (R (R Z7641 u21 21) u89 89) u123 123),Z1143,Z1143⟩,(R u48 Z2050 48),Z3758⟩,⟨⟨Z331,(R Z6983 u89 89),Z331,Z331⟩,Z1374,(R u48 Z2359 48),Z5191⟩,⟨⟨Z588,(R Z7293 u75 75),Z588,Z588⟩,(R u96 Z1606 96),Z2823,Z5786⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7406 u54 54),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1865,Z3337,(R (R Z6284 u75 75) u122 122)⟩⟩,⟨⟨⟨Z190,(R Z6782 u89 89),Z190,Z190⟩,⟨Z1191,(R (R (R Z7682 u21 21) u55 55) u122 122),Z1191,Z1191⟩,Z2136,Z3831⟩,⟨⟨Z352,(R (R Z7124 u55 55) u89 89),Z352,Z352⟩,(R u32 Z1432 32),(R u48 Z2406 48),Z5370⟩,⟨⟨Z654,(R (R Z7312 u37 37) u75 75),Z654,Z654⟩,(R u96 Z1656 96),Z2888,Z5867⟩,⟨⟨Z993,(R (R Z7439 u54 54) u89 89),Z993,Z993⟩,(R Z1946 u37 37),Z3436,(R Z6392 u122 122)⟩⟩,⟨⟨⟨Z261,(R (R Z6827 u21 21) u123 123),Z261,Z261⟩,⟨(R u32 Z1218 32),(R (R (R Z7709 u37 37) u89 89) u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2212 u41 41),Z3878⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z7197 u54 54),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,(R Z1513 u89 89),(R u112 Z2472 112),Z5597⟩,⟨⟨Z718,(R (R (R Z7338 u21 21) u54 54) u75 75),Z718,Z718⟩,Z1765,Z3098,(R Z6020 u122 122)⟩,⟨⟨Z1035,(R (R Z7507 u21 21) u54 54),Z1035,Z1035⟩,Z1972,Z3506,(R (R Z6488 u21 21) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6608 u37 37),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,(R (R Z7580 u37 37) u89 89),Z1122,Z1122⟩,Z2023,Z3645⟩,⟨⟨Z296,(R (R Z6920 u21 21) u75 75),Z296,Z296⟩,⟨Z1329,(R (R (R Z7812 u37 37) u55 55) u122 122),Z1329,Z1329⟩,(R u112 Z2287 112),Z5020⟩,⟨⟨(R Z507 u73 73),(R (R Z7244 u55 55) u89 89),(R Z507 u73 73),(R Z507 u73 73)⟩,(R u96 Z1561 96),(R (R Z2675 u114 114) u115 115),Z5713⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7367 u75 75) u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1847,(R u48 (R u32 Z3283 32) 48),(R Z6244 u75 75)⟩⟩,⟨⟨⟨Z174,(R Z6759 u54 54),Z174,Z174⟩,⟨Z1154,(R (R Z7648 u21 21) u55 55),Z1154,Z1154⟩,(R u112 Z2065 112),Z3762⟩,⟨⟨Z336,(R Z7041 u21 21),Z336,Z336⟩,(R (R Z1407 u75 75) u89 89),(R u112 Z2375 112),Z5241⟩,⟨⟨Z606,(R Z7297 u75 75),Z606,Z606⟩,(R u32 Z1629 32),(R Z2838 u115 115),Z5813⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7423 u21 21) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1869,Z3352,Z6312⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6796,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1195,(R Z7691 u89 89),Z1195,Z1195⟩,Z2162,Z3857⟩,⟨⟨Z374,(R Z7175 u75 75),Z374,Z374⟩,(R u96 Z1446 96),(R u112 Z2430 112),Z5414⟩,⟨⟨(R Z669 u73 73),(R (R Z7320 u21 21) u75 75),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2958,Z5871⟩,⟨⟨Z1015,(R Z7457 u55 55),Z1015,Z1015⟩,Z1953,Z3456,Z6416⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6833 u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),(R (R Z7720 u89 89) u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2243 48),Z4848⟩,⟨⟨Z459,(R Z7204 u89 89),Z459,Z459⟩,(R (R Z1517 u89 89) u125 125),(R u112 Z2477 112),Z5649⟩,⟨⟨Z723,(R (R (R Z7345 u37 37) u75 75) u89 89),Z723,Z723⟩,Z1796,(R u61 Z3108 61),(R Z6084 u54 54)⟩,⟨⟨Z1039,(R Z7513 u89 89),Z1039,Z1039⟩,Z1984,Z3533,(R (R Z6503 u37 37) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20726 ok20726)
