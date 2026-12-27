import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s42691 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372081034555501002938) (lf 7305793436785970806798) (lf 1138821)) (node (lf 125906229502117) (lf 927848737836482614) (lf 1099009158747635762) (lf 125906229502117)) (node (lf 46734412161093) (lf 9371873825534146887724) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 891802890870751265) (lf 8389369941) (lf 8389369941))) (node (node (lf 112709673787525) (lf 3178761) (lf 8707773011286746021908) (lf 112709673787525)) (node (lf 15906218125) (lf 7379517363785671557136) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710789) (lf 8043699252721969889338) (lf 59928551710789) (lf 59928551710789)) (node (lf 133056612303042) (lf 1157536168196784198) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 679987) (lf 3350935) (lf 8707809043382299934746) (lf 679987)) (node (lf 134702859460757) (lf 9371864807339775852568) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436448785) (lf 141301337702433) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368015970476) (lf 8707556831907562078216) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981871590655615114) (lf 3424633) (lf 1125991174495420454) (lf 981871590655615114)) (node (lf 8389107757) (lf 7379517371482252951582) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068499) (lf 1157536164438687758) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104664461525) (lf 9076536751577721241612) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 22541666230281) (lf 139105067245757) (lf 6125012668180596998164) (lf 22541666230281)) (node (lf 10920724719606218129416) (lf 1117012567442522202) (lf 8781596042767016542276) (lf 10920724719606218129416)) (node (lf 8412670170696942895236) (lf 8855355985369596788782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087631) (lf 882796790993436705) (lf 6376087631) (lf 6376087631))) (node (node (lf 43432789811215) (lf 3375385) (lf 7231862351899992031258) (lf 43432789811215)) (node (lf 12819226791) (lf 8043708236831480463376) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 9372026963314640552008) (lf 130305886871693) (lf 130305886871693)) (node (lf 581671) (lf 1062960569982205985) (lf 581671) (lf 581671))) (node (node (lf 117110136283269) (lf 3342663) (lf 7453232293481722200100) (lf 117110136283269)) (node (lf 16577405111) (lf 9297870667660967264284) (lf 16577405111) (lf 16577405111)) (node (lf 6107619411) (lf 1157540562082611208) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 891787497708077064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121506572230797) (lf 3539325) (lf 7748542329347709157414) (lf 121506572230797)) (node (lf 8523341883) (lf 9150485867354883948574) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 88520618557460) (lf 8120901705) (lf 8120901705)) (node (lf 66528440148023) (lf 1071933684510507020) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 756688309946753156) (lf 115457138711704186097745982) (lf 7231871355800711905300) (lf 756688309946753156)) (node (lf 12416524425) (lf 9297843639466133225488) (lf 9076743949046417866822) (lf 12416524425)) (node (lf 12101460473106039078920) (lf 7822320306140008218676) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587295) (lf 141300398063666) (lf 17114587295) (lf 17114587295))) (node (node (lf 113811198828687) (lf 3178789) (lf 9002758790178584969242) (lf 113811198828687)) (node (lf 3288670225) (lf 8043483061248158040088) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534031) (lf 9372026965513663807564) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846266603) (lf 1157562557281550418) (lf 16846266603) (lf 16846266603))) (node (node (lf 48932092846089) (lf 3162451) (lf 8707745998485074772004) (lf 48932092846089)) (node (lf 12416639145) (lf 9297996768450533867548) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400518164) (lf 1157516373094875148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577380161132323012656) (lf 9076707886164538376200) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10551960982613844549658) (lf 954870333587488792) (lf 9076870032243798425638) (lf 10551960982613844549658)) (node (lf 516157) (lf 9150666011339979096094) (lf 516157) (lf 516157)) (node (lf 52232909905995) (lf 1157559254585868308) (lf 52232909905995) (lf 52232909905995)) (node (lf 13872528070710259286072) (lf 9076707888363561631756) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 24740957921293) (lf 1056893) (lf 1107966880112853012) (lf 24740957921293)) (node (lf 59926672416805) (lf 7600770206279531741200) (lf 9076897073632771997770) (lf 59926672416805)) (node (lf 50033081294923) (lf 9372026952319524274228) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 1157536168062566468) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015053) (lf 3506477) (lf 8781532969282489057306) (lf 97316511015053)) (node (lf 3959857203) (lf 9297870665461944008728) (lf 3959857203) (lf 3959857203)) (node (lf 122609439694991) (lf 9298239994716249522262) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441399271468) (lf 1157562559563251828) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 6107144219) (lf 3260781) (lf 8781596025174830497828) (lf 6107144219)) (node (lf 11585104751533025091610) (lf 7379454321087469649950) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9003002018649834406084) (lf 1107974028415385612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1126035163149394130) (lf 6125012663782550487052) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 270353) (lf 981891931754414110) (lf 1107994367903711282) (lf 270353)) (node (lf 1548473) (lf 7600842279266732589100) (lf 1548473) (lf 1548473)) (node (lf 122610245066907) (lf 945844442769276954) (lf 122610245066907) (lf 122610245066907)) (node (lf 1702428837122097210) (lf 738668407570071566) (lf 1702428837122097210) (lf 1702428837122097210))))) (node (node (node (node (lf 9463472261) (lf 2072701) (lf 7748524301755060109326) (lf 9463472261)) (node (lf 1026919682362613892) (lf 927848738104918074) (lf 1126035154961088562) (lf 1026919682362613892)) (node (lf 178126521466949) (lf 9372026947921477763116) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369885) (lf 945846092506480676) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049477) (lf 3178765) (lf 9224281845351552991252) (lf 95118293049477)) (node (lf 130304812884109) (lf 8043618164838932889616) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468941) (lf 8043735281518988918842) (lf 59929625468941) (lf 59929625468941)) (node (lf 1876133) (lf 1157540566243360838) (lf 1876133) (lf 1876133))) (node (node (lf 46731190542357) (lf 3506497) (lf 9224317877447106904090) (lf 46731190542357)) (node (lf 1098981675520925844) (lf 6346391615862070296604) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448525) (lf 725156514947497992) (lf 14027448525) (lf 14027448525)) (node (lf 8523751535) (lf 738665109035188232) (lf 8523751535) (lf 8523751535))) (node (node (lf 1286173) (lf 3539321) (lf 8707745999584586399782) (lf 1286173)) (node (lf 12685107357) (lf 9371765731446508404766) (lf 12685107357) (lf 12685107357)) (node (lf 16577650899) (lf 1062938032275816462) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513108) (lf 7453232280287582666764) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1188989886728896521) (lf 9445872513900345131228) (lf 7748326146669990330388) (lf 1188989886728896521)) (node (lf 11342766245) (lf 5756068777307456864272) (lf 9076861041537218084932) (lf 11342766245)) (node (lf 5302198343) (lf 9371900848231422787630) (lf 5302198343) (lf 5302198343)) (node (lf 6376054815) (lf 1157533967026012198) (lf 6376054815) (lf 6376054815))) (node (node (lf 1216014782356914191) (lf 3522841) (lf 8707601877799440515098) (lf 1216014782356914191)) (node (lf 16040583343) (lf 9372026932528314974224) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 9298086866831360507980) (lf 121509793800333) (lf 121509793800333)) (node (lf 15369576617) (lf 1157559258209747018) (lf 15369576617) (lf 15369576617))) (node (node (lf 954862087250813060) (lf 3539273) (lf 9002758795676143108132) (lf 954862087250813060)) (node (lf 16577388711) (lf 7379472334386467536924) (lf 16577388711) (lf 16577388711)) (node (lf 981902380739748034) (lf 1107974028146950152) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140203773255855) (lf 1098953083654127624) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121508719730837) (lf 3539327) (lf 9076707902657212792870) (lf 121508719730837)) (node (lf 4228243487) (lf 9298077834343338311710) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 1157532866306408468) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672215) (lf 7305793435686459179020) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 900812294652559497) (lf 140204578824415) (lf 8707610881700160389140) (lf 900812294652559497)) (node (lf 15772016813) (lf 7379400270195359711248) (lf 9076861042636729712710) (lf 15772016813)) (node (lf 110514274869385) (lf 8855355988668131672116) (lf 110514274869385) (lf 110514274869385)) (node (lf 761945) (lf 141300800766002) (lf 761945) (lf 761945))) (node (node (lf 927837191354318991) (lf 3309861) (lf 891797393312727066) (lf 927837191354318991)) (node (lf 11879702697) (lf 9371648634557661675544) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 8855392031758801862734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1099008062255956076) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876937) (lf 3539285) (lf 7453376408669798318116) (lf 10268876937)) (node (lf 12416622745) (lf 9298077833243826683932) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206611) (lf 882794047046451212) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175194321) (lf 9076743914961557405704) (lf 16175194321) (lf 16175194321))) (node (node (lf 12819095707) (lf 878288799225069596) (lf 891820483057057842) (lf 12819095707)) (node (lf 499769) (lf 9372080983420424912926) (lf 499769) (lf 499769)) (node (lf 50033349713947) (lf 738675003700289562) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130777) (lf 9076743917160580661260) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1206988891270283277) (lf 2105597) (lf 7748515297854340235284) (lf 1206988891270283277)) (node (lf 11068316686594672459788) (lf 8855148803294062952464) (lf 9076861049233799479378) (lf 11068316686594672459788)) (node (lf 181425459019851) (lf 9371783759039157452854) (lf 181425459019851) (lf 181425459019851)) (node (lf 1777873) (lf 1062957271447273505) (lf 1777873) (lf 1777873))) (node (node (lf 114908697043081) (lf 3195187) (lf 7453376403172240179226) (lf 114908697043081)) (node (lf 64325524299827) (lf 7379517368183718068248) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532684431) (lf 9372026973210245202010) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 7231754255613330292744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 50031738740763) (lf 3375473) (lf 9076861023945032040484) (lf 50031738740763)) (node (lf 12819325083) (lf 6641611579735509680158) (lf 12819325083) (lf 12819325083)) (node (lf 9003002017000365523092) (lf 725160913396727822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528305913909) (lf 7453178237092054122508) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1319057) (lf 981891932425502760) (lf 1071967769371164722) (lf 1319057)) (node (lf 1515697) (lf 9297978762848117375020) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 1071945232335880218) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067229403) (lf 7231871352502177021966) (lf 139105067229403) (lf 139105067229403))))) (node (node (node (node (lf 10000375941) (lf 68727329366109) (lf 7748542316153569624078) (lf 10000375941)) (node (lf 1324087980348211239) (lf 954875284275494988) (lf 8781541999571487998020) (lf 1324087980348211239)) (node (lf 117111478853765) (lf 9371756733043346669614) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853149) (lf 1071946878649925665) (lf 14832853149) (lf 14832853149))) (node (node (lf 6346382602072256233604) (lf 3326221) (lf 9076743921558627172372) (lf 6346382602072256233604)) (node (lf 11142328850567662002214) (lf 7822320286348798918672) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 114912724082885) (lf 9371927876426256826426) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 1071965573770756166) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339658901) (lf 3195205) (lf 9003083049351756234778) (lf 99516339658901)) (node (lf 1499191) (lf 7379409283991684235292) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 1157506477221642248) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 747672308289945608) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85835946946058649289785356) (lf 3277179) (lf 9224254833649393369126) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 8855274911780210950174) (lf 16980091061) (lf 16980091061)) (node (lf 16577650887) (lf 1157555955648282638) (lf 16577650887) (lf 16577650887)) (node (lf 9298262528114529304756) (lf 9002758782482003574796) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 110510650499205) (lf 9445872510601273245884) (lf 738671706104954900) (lf 110510650499205)) (node (lf 12416524455) (lf 6641512492847125954576) (lf 8707773038774536716358) (lf 12416524455)) (node (lf 118211393167559) (lf 9298239972726016966702) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 1157554857747251238) (lf 14967070927) (lf 14967070927))) (node (node (lf 96216999387275) (lf 3473693) (lf 9224110711864247484442) (lf 96216999387275)) (node (lf 131403384938639) (lf 6346382606463792283672) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 9371900864724097204300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16711753897) (lf 1062964971585765458) (lf 16711753897) (lf 16711753897))) (node (node (lf 14429905049) (lf 3260747) (lf 909817289648783396) (lf 14429905049)) (node (lf 3825655833) (lf 7379508363183486566428) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 1157503178955145228) (lf 1744981) (lf 1744981)) (node (lf 1144046262788145326) (lf 9076680864566774104072) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 8117414157133615939732) (lf 981891930814890000) (lf 9002956955159259398182) (lf 8117414157133615939732)) (node (lf 12819325087) (lf 9150512888952648220702) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 945837291111456788) (lf 16711885013) (lf 16711885013)) (node (lf 135805995245751) (lf 7748524300655548481548) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13624254603) (lf 140204310388927) (lf 9224119715764967358484) (lf 13624254603)) (node (lf 15772115119) (lf 9371648630159615164432) (lf 9224480031222948347974) (lf 15772115119)) (node (lf 13490512009) (lf 9371873829932193398836) (lf 13490512009) (lf 13490512009)) (node (lf 729121) (lf 130852689133618) (lf 729121) (lf 729121))) (node (node (lf 26939175854093) (lf 3309863) (lf 1071941381091901466) (lf 26939175854093)) (node (lf 11879686289) (lf 6641539518842936737816) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 9298239990318203011150) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925323) (lf 1157562559026380908) (lf 1925323) (lf 1925323))) (node (node (lf 14563877001) (lf 3375457) (lf 9002902910864219226148) (lf 14563877001)) (node (lf 16711622809) (lf 8043744272225569259548) (lf 16711622809) (lf 16711622809)) (node (lf 134704470319253) (lf 1157536164304470028) (lf 134704470319253) (lf 134704470319253)) (node (lf 16174948529) (lf 7748272099076415275020) (lf 16174948529) (lf 16174948529))) (node (node (lf 12819095695) (lf 963877533110681628) (lf 1071964470836232242) (lf 12819095695)) (node (lf 1056825) (lf 7527109343968265453608) (lf 1056825) (lf 1056825)) (node (lf 121510733439179) (lf 88521021210650) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 666610813532012558) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 86321394720907) (lf 3318163) (lf 7453376399873705295892) (lf 86321394720907)) (node (lf 11879686309) (lf 7379472327789397770256) (lf 11879686309) (lf 11879686309)) (node (lf 120410282221707) (lf 9371873831031705026614) (lf 120410282221707) (lf 120410282221707)) (node (lf 1712289) (lf 1157555959272161348) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850316) (lf 3391797) (lf 9002902905366661087258) (lf 7674638256168252850316)) (node (lf 64325524299813) (lf 7600959361861928157208) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781587041621250719886) (lf 9372063014101892137072) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057627309) (lf 7231790284410349322248) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120407194837147) (lf 3482023) (lf 882796790993535014) (lf 120407194837147)) (node (lf 1126004373065261210) (lf 8043564129339985739806) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12617996333166656897094) (lf 738678859104550926) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1675407238955171892) (lf 9002704739286475030540) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 160531650773029) (lf 1116999921515298860) (lf 1062964968028782642) (lf 160531650773029)) (node (lf 2105521) (lf 7527172396562072010796) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029675210) (lf 1107974029354909722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578857179) (lf 9076545759876487626766) (lf 140204578857179) (lf 140204578857179))))) (node (node (node (node (lf 13221666949) (lf 114852675792889672121417788) (lf 9076743918260092289038) (lf 13221666949)) (node (lf 12215238823) (lf 981901280086278228) (lf 7748542345840383574084) (lf 12215238823)) (node (lf 125908377182341) (lf 8043618181331607306286) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353229) (lf 1125990077601628196) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046286980775231620) (lf 3440913) (lf 9076870022348193775636) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 9371846788543219826704) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871749) (lf 8855355999663247949896) (lf 130305886871749) (lf 130305886871749)) (node (lf 909383) (lf 1157560357452955718) (lf 909383) (lf 909383))) (node (node (lf 117110136316053) (lf 3342661) (lf 9224480007033692536858) (lf 117110136316053)) (node (lf 11437260579666835947558) (lf 7895918118056491204636) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14027399313) (lf 1157516372826439688) (lf 14027399313) (lf 14027399313)) (node (lf 69826438094895) (lf 8707610875103090622472) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 85837127663781805736230924) (lf 3416479) (lf 8781541983078813581350) (lf 85837127663781805736230924)) (node (lf 9298010295745849426076) (lf 7600959365160463040542) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901719) (lf 738678859507204116) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511255) (lf 891789696731332620) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 92919001391241) (lf 69827243663455) (lf 7748371182666264117268) (lf 92919001391241)) (node (lf 101716168319113) (lf 7600743184681767469072) (lf 9224281872839343685702) (lf 101716168319113)) (node (lf 117661570228418) (lf 9297978767246163886132) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587351) (lf 1157560355305472038) (lf 17114587351) (lf 17114587351))) (node (node (lf 113811198713999) (lf 3408159) (lf 7453232287984164061210) (lf 113811198713999)) (node (lf 3288719401) (lf 7379400274593406222360) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898083468) (lf 9298140910026889052236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136354744303784) (lf 1098993765584617505) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 117659959279768) (lf 3457357) (lf 1107975676205875236) (lf 117659959279768)) (node (lf 3825541145) (lf 7600896313666168111132) (lf 3825541145) (lf 3825541145)) (node (lf 64327403610181) (lf 1157509776025010188) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946225) (lf 9002902895471056437256) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 34636696870927) (lf 878296495538143256) (lf 9003074048749571244070) (lf 34636696870927)) (node (lf 17114325175) (lf 8855419026968287068190) (lf 17114325175) (lf 17114325175)) (node (lf 16711884953) (lf 1071945231933227028) (lf 16711884953) (lf 16711884953)) (node (lf 1117028513516011702) (lf 9076689873965052117004) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 1269899) (lf 9445881521099197104318) (lf 945837291111596052) (lf 1269899)) (node (lf 128654538801290) (lf 6641539514444890226704) (lf 9076743951245441122378) (lf 128654538801290)) (node (lf 14027399305) (lf 9371900851529957670964) (lf 14027399305) (lf 14027399305)) (node (lf 1827033) (lf 141303753916466) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 3375405) (lf 7305793443383040573466) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 7600770210677578252312) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 9298239993616737894484) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129722466349) (lf 1126030756914511905) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080612379) (lf 3514795) (lf 8781559996377811468324) (lf 2080612379)) (node (lf 67624193450035) (lf 9371927859933582409756) (lf 67624193450035) (lf 67624193450035)) (node (lf 134705007206597) (lf 1157554856002420748) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 7231790286609372577804) (lf 16443662547) (lf 16443662547))) (node (node (lf 1318945) (lf 878304192522305566) (lf 945864778902454322) (lf 1318945)) (node (lf 1564857) (lf 9298077839840896450600) (lf 1564857) (lf 1564857)) (node (lf 121510733373595) (lf 891797393312587802) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727731871803) (lf 693632411296284686) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 112710479093899) (lf 3482023) (lf 9002902902068126203924) (lf 112710479093899)) (node (lf 11611185293) (lf 6862999522521609830416) (lf 11611185293) (lf 11611185293)) (node (lf 8634004080183119200394) (lf 9372026953419035902006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876163) (lf 1107993271278157892) (lf 1876163) (lf 1876163))) (node (node (lf 417813) (lf 3359035) (lf 8707773014585280905242) (lf 417813)) (node (lf 134702591025317) (lf 9298059816646293913624) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465225) (lf 88520082333708) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 6125012661583527231496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 102815008776331) (lf 3309941) (lf 1062940778772709414) (lf 102815008776331)) (node (lf 4094074925) (lf 7379508364282998194206) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 1157532865903755278) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 738667308058443788) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95119098552453) (lf 954870335466537012) (lf 1126015363751493682) (lf 95119098552453)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 9224362949183415074970) (lf 90170758414372) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 138005018534075) (lf 945833992576712718) (lf 138005018534075) (lf 138005018534075)))))) (node (node (node (node (node (lf 1597573) (lf 9372081034554964132026) (lf 7748515294555805351950) (lf 1597573)) (node (lf 810742502202318980) (lf 981891933365026870) (lf 1108016358136594482) (lf 810742502202318980)) (node (lf 1459212463857270853) (lf 9371900847131911159852) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 909817289648668705) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293082253) (lf 3211529) (lf 8781559987581718446100) (lf 95118293082253)) (node (lf 130304007577765) (lf 9371765723749927010320) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 945864778902454305) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 3408193) (lf 8781596019677272358938) (lf 1220629)) (node (lf 134702322458773) (lf 9298113859841822457880) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965257) (lf 141303082745889) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 8781343808202534502408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981886983952629915) (lf 3449251) (lf 7305793449980110340134) (lf 981886983952629915)) (node (lf 8389107741) (lf 8043600158137004769310) (lf 8389107741) (lf 8389107741)) (node (lf 14967038163) (lf 945844441963970574) (lf 14967038163) (lf 14967038163)) (node (lf 139104664461493) (lf 747674507313201164) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 40133852274697) (lf 139105067180253) (lf 693635709831168020) (lf 40133852274697)) (node (lf 97318121824421) (lf 1135026965952036954) (lf 9002956971651933814852) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 9298077843139431333934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087583) (lf 1157532867514368038) (lf 6376087583) (lf 6376087583))) (node (node (lf 43433863553039) (lf 3408153) (lf 7305649328194964455450) (lf 43433863553039)) (node (lf 11745419407) (lf 9371900831738748370960) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 9372081006510169096264) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175112361) (lf 1157554860163170378) (lf 16175112361) (lf 16175112361))) (node (node (lf 810733705035423876) (lf 3424585) (lf 7748380198661611896868) (lf 810733705035423876)) (node (lf 12819292327) (lf 9371657643955939688476) (lf 12819292327) (lf 12819292327)) (node (lf 1522266157846528083) (lf 1157554855733985288) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507191861423) (lf 909801896485994504) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 121508719730843) (lf 3359103) (lf 8707773021182350671910) (lf 121508719730843)) (node (lf 4228309039) (lf 9298059819944828796958) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 141297176690708) (lf 5973286937) (lf 5973286937)) (node (lf 69826975031351) (lf 1098955282677383180) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 900803498022609028) (lf 140204578889967) (lf 7305658332095684329492) (lf 900803498022609028)) (node (lf 6789194545579406164104) (lf 9371630615761105649680) (lf 9224317901636362715206) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 9298059832039456702516) (lf 114912455614661) (lf 114912455614661)) (node (lf 778333) (lf 108862456250418) (lf 778333) (lf 778333))) (node (node (lf 783713206245908618) (lf 3195173) (lf 9076545766473557393434) (lf 783713206245908618)) (node (lf 7583703081) (lf 8855139800492854706200) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 9298276018015710412876) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 1071986461069115425) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028833030774804) (lf 3277139) (lf 8781532974780047196196) (lf 10330573028833030774804)) (node (lf 12416639129) (lf 9371783744745506291740) (lf 12416639129) (lf 12416639129)) (node (lf 119311307530437) (lf 88520081686540) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577380161132188794928) (lf 8707809033486695284744) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 86441664369572614550798350) (lf 963877532842246168) (lf 9224443984833743274022) (lf 86441664369572614550798350)) (node (lf 516153) (lf 9298239963929923944478) (lf 516153) (lf 516153)) (node (lf 52232909840411) (lf 1107974028952256532) (lf 52232909840411) (lf 52232909840411)) (node (lf 13872528070710125068344) (lf 8707809035685718540300) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 42333143965709) (lf 1056889) (lf 1125981278890770452) (lf 42333143965709)) (node (lf 59927477723173) (lf 7822131135164449013776) (lf 9224480033421971603530) (lf 59927477723173)) (node (lf 1486237360290627659) (lf 9372080995515052818484) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1810641) (lf 945863679390810145) (lf 1810641) (lf 1810641))) (node (node (lf 97316511015049) (lf 3359023) (lf 9002893898167406329882) (lf 97316511015049)) (node (lf 1378133375436881971) (lf 9371657641756916432920) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405532717199) (lf 9372026971011221946454) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 1126035157578367094) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50031738724379) (lf 3309933) (lf 9076743930354720194596) (lf 50031738724379)) (node (lf 12685107355) (lf 8043537107742221467678) (lf 12685107355) (lf 12685107355)) (node (lf 8117540287063797563540) (lf 1157560353560641548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 693631311784656908) (lf 2007157) (lf 2007157))) (node (node (lf 1319071) (lf 1080971123556745246) (lf 1126008766681628722) (lf 1319071)) (node (lf 1548465) (lf 8855220876281263800364) (lf 1548465) (lf 1548465)) (node (lf 138003676356811) (lf 1157540563290570778) (lf 138003676356811) (lf 138003676356811)) (node (lf 1702429936633724986) (lf 7305649321597894688782) (lf 1702429936633724986) (lf 1702429936633724986))))) (node (node (node (node (lf 10000343173) (lf 68727732084845) (lf 8707754993589701623822) (lf 10000343173)) (node (lf 1026919682631049348) (lf 981891933633462330) (lf 7453376426261984362564) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 9372080991117006307372) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 1157540563961659428) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479093893) (lf 3195149) (lf 8707809040083765051412) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 9297996761853464100880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 8855419042361449857082) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443613413) (lf 1062958370958917665) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 3522881) (lf 8781713113267584204826) (lf 46732801155093)) (node (lf 1098979476296204436) (lf 6420178592157042720796) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14027448521) (lf 1157502079175065608) (lf 14027448521) (lf 14027448521)) (node (lf 7584211023) (lf 7305649318299359805448) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944730714125) (lf 3187075) (lf 8781532975879558823974) (lf 15944730714125)) (node (lf 16980091067) (lf 7527109338470707314718) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068487) (lf 1157554856136638478) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618513076) (lf 7748380185467472363532) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1188989886728962057) (lf 9445872513900345131196) (lf 8781343814799604269076) (lf 1188989886728962057)) (node (lf 97318121824393) (lf 5829855753602429288464) (lf 9076870048736472842308) (lf 97318121824393)) (node (lf 5839069255) (lf 9150548926545760272430) (lf 5839069255) (lf 5839069255)) (node (lf 6375989279) (lf 1157536166049300518) (lf 6375989279) (lf 6375989279))) (node (node (lf 1216014783430656015) (lf 3375389) (lf 8781388854094412939290) (lf 1216014783430656015)) (node (lf 16040452239) (lf 9372080975723843518480) (lf 16040452239) (lf 16040452239)) (node (lf 130305886822541) (lf 8855392030659290234956) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712081609) (lf 1157560357721391178) (lf 16712081609) (lf 16712081609))) (node (node (lf 954862087519248516) (lf 3162443) (lf 9076545771971115532324) (lf 954862087519248516)) (node (lf 1107989974287311014) (lf 9371720694350722990108) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1089988771796639938) (lf 1157560353292206088) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1144046262788374734) (lf 1107960283043086344) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 121508719730829) (lf 878285499884830736) (lf 9224281855247157641254) (lf 121508719730829)) (node (lf 8523341855) (lf 9371864810638310735902) (lf 8523341855) (lf 8523341855)) (node (lf 16711885015) (lf 891794094777704468) (lf 16711885015) (lf 16711885015)) (node (lf 140204444672183) (lf 7748515293456293724172) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 9597722763) (lf 140204578824383) (lf 8781397857995132813332) (lf 9597722763)) (node (lf 12550774923) (lf 7526974222785304559632) (lf 9076870049835984470086) (lf 12550774923)) (node (lf 14027399367) (lf 9150503893848021368884) (lf 14027399367) (lf 14027399367)) (node (lf 761937) (lf 115459526115378) (lf 761937) (lf 761937))) (node (node (lf 927837191354310794) (lf 3326245) (lf 909811792090644506) (lf 927837191354310794)) (node (lf 11879702673) (lf 6198817661073102192664) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 9298140911126400680014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 1157559260491448428) (lf 1958123) (lf 1958123))) (node (node (lf 12416393365) (lf 3359063) (lf 7748524313849688014884) (lf 12416393365)) (node (lf 16711622837) (lf 9371864809538799108124) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785941) (lf 1157532865769537548) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175194289) (lf 9003074032256896827400) (lf 16175194289) (lf 16175194289))) (node (node (lf 14966579355) (lf 900827138327379996) (lf 909834881834975282) (lf 14966579355)) (node (lf 499745) (lf 7379508369780556333096) (lf 499745) (lf 499745)) (node (lf 67626072694811) (lf 738678859909857306) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130745) (lf 9076861010750892507148) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1207006483456327693) (lf 2105593) (lf 8707745989688981749780) (lf 1207006483456327693)) (node (lf 11068532865974057410596) (lf 9150296708473952649232) (lf 9003083080138081812562) (lf 11068532865974057410596)) (node (lf 120410416455883) (lf 9371846809433940754486) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105561) (lf 1157554859760517188) (lf 2105561) (lf 2105561))) (node (node (lf 114910844559497) (lf 3277107) (lf 7748524308352129875994) (lf 114910844559497)) (node (lf 29140480991253) (lf 9371765728147973521432) (lf 29140480991253) (lf 29140480991253)) (node (lf 131406606491791) (lf 9298276025712291807322) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057823917) (lf 7748263089678137262088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6107389979) (lf 3408241) (lf 9076870031144286797860) (lf 6107389979)) (node (lf 16845889723) (lf 6862972508620426952734) (lf 16845889723) (lf 16845889723)) (node (lf 9003002018649834291348) (lf 1157506477624295438) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 7748326142271943819276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 1116999921246863400) (lf 1098989367538040882) (lf 1351717)) (node (lf 1515681) (lf 9371765739143089799212) (lf 1515681) (lf 1515681)) (node (lf 120410684874907) (lf 1157555956453589018) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067229371) (lf 7305658328797149446158) (lf 139105067229371) (lf 139105067229371))))) (node (node (node (node (lf 11074117765) (lf 68727329366077) (lf 9076707889463073259534) (lf 11074117765)) (node (lf 100617059377319) (lf 981896882039767116) (lf 9002902928456405270596) (lf 100617059377319)) (node (lf 125908377247941) (lf 7896026214343152943150) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 1157555957124677668) (lf 14832804045) (lf 14832804045))) (node (node (lf 7526974222789667537028) (lf 3211535) (lf 9224317874148572020756) (lf 7526974222789667537028)) (node (lf 11142328850567662002190) (lf 8043681215233716191248) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130306155323595) (lf 9372026955618059157562) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547813) (lf 1157555959406379078) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525703317) (lf 3227973) (lf 9076870025646728658970) (lf 117108525703317)) (node (lf 31339772796967) (lf 7526983236581629083676) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 725164211529007112) (lf 16174948557) (lf 16174948557)) (node (lf 62129856700463) (lf 7305658325498614562824) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85837127537679366701088780) (lf 3309947) (lf 7453376409769309945894) (lf 85837127537679366701088780)) (node (lf 12684992669) (lf 9150422816960100646942) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571270) (lf 1157559254183215118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040562678857908) (lf 9076545758776975998988) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 92919001325701) (lf 2089087) (lf 7231862348601457147924) (lf 92919001325701)) (node (lf 11342766217) (lf 6862873421732043227152) (lf 8781560015069509140550) (lf 11342766217)) (node (lf 963883583378350274) (lf 9372026949020989390894) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587355) (lf 1157555957258895398) (lf 17114587355) (lf 17114587355))) (node (node (lf 113809185431691) (lf 3490077) (lf 747682203894595610) (lf 113809185431691)) (node (lf 131404458745999) (lf 6420169582758764707864) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 8855401037858544992332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355549839560) (lf 1157554860700041298) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 14429905055) (lf 3293515) (lf 945846087204618276) (lf 14429905055)) (node (lf 8120639543) (lf 9297969746852769595420) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 725160913262510092) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144045712696787118) (lf 7748524298456525225992) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8117414157133615939724) (lf 878287699444989976) (lf 9076743931454231822374) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 9298086841542593069086) (lf 17114325179) (lf 17114325179)) (node (lf 14564368537) (lf 945844442366623764) (lf 14564368537) (lf 14564368537)) (node (lf 140204310192311) (lf 8707754992490189996044) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10403045515) (lf 9445881521099734106334) (lf 882786895388885012) (lf 10403045515)) (node (lf 15772016779) (lf 6198817656675055681552) (lf 8707809069770579001418) (lf 15772016779)) (node (lf 14027399365) (lf 8043735278220454035508) (lf 14027399365) (lf 14027399365)) (node (lf 663585) (lf 141303216980018) (lf 663585) (lf 663585))) (node (node (lf 44531361898509) (lf 3424553) (lf 1098962979258777626) (lf 44531361898509)) (node (lf 16174686381) (lf 6862900447727854010392) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 9372026966613175435342) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1157559260625666158) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 3408225) (lf 9076689887159191650340) (lf 101715094446217)) (node (lf 9150418326558640242840) (lf 8855419025868775440412) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134704738771141) (lf 945844441829752844) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464107209818288) (lf 9224011624975863758860) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966579343) (lf 981891931620196380) (lf 1107993268392067122) (lf 14966579343)) (node (lf 401441) (lf 8043618178033072422952) (lf 401441) (lf 401441)) (node (lf 138003542139091) (lf 141297579343898) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 7305577264003856629774) (lf 2056315) (lf 2056315)))) (node (node (node (lf 95117487743115) (lf 3350935) (lf 7748524305053594992660) (lf 95117487743115)) (node (lf 11879686285) (lf 7527046280379342618640) (lf 11879686285) (lf 11879686285)) (node (lf 120410416439435) (lf 9371900852629469298742) (lf 120410416439435) (lf 120410416439435)) (node (lf 9445732885817342951584) (lf 1098986069003108385) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674638256168252850312) (lf 3424565) (lf 9076689881661633511450) (lf 7674638256168252850312)) (node (lf 64324987297813) (lf 7822320290746845429784) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297806) (lf 9372081028500401651824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 7453151213295266594824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 102814874558603) (lf 3506545) (lf 891803990382493734) (lf 102814874558603)) (node (lf 1548349) (lf 8855220868584682405918) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 1157515273717448718) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641320661) (lf 9076491715581447454732) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 160532187643941) (lf 981891932828155950) (lf 1071972167417741362) (lf 160532187643941)) (node (lf 2105505) (lf 7600977387255553949740) (lf 2105505) (lf 2105505)) (node (lf 8191345281055680184474) (lf 1107970179386490906) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578857147) (lf 882783596854001678) (lf 140204578857147) (lf 140204578857147))))) (node (node (node (node (lf 13221798021) (lf 114852675792886373586534460) (lf 9224317870850037137422) (lf 13221798021)) (node (lf 1384489) (lf 1080980471888609364) (lf 8781560013969997512772) (lf 1384489)) (node (lf 8412670172896167502018) (lf 9371783754641110941742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 1157562554194542628) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980976582788) (lf 3457297) (lf 9076897043945958047764) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 8043699229632225706000) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 9298077857433082495048) (lf 112713566560397) (lf 112713566560397)) (node (lf 909351) (lf 1126008766681628705) (lf 909351) (lf 909351))) (node (node (lf 99516339626117) (lf 3162439) (lf 747687701452734500) (lf 99516339626117)) (node (lf 11437512784544570728498) (lf 8043492070646436053020) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16174948497) (lf 88519813251080) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735787) (lf 9076545756577952743432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86322065875085) (lf 3441021) (lf 9002902911963730853926) (lf 86322065875085)) (node (lf 4228341815) (lf 7822320294045380313118) (lf 4228341815) (lf 4228341815)) (node (lf 5973401625) (lf 1157515274120101908) (lf 5973401625) (lf 5973401625)) (node (lf 69827109511223) (lf 909804095509250060) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 110511187435657) (lf 69827243663423) (lf 8781388850795878055956) (lf 110511187435657)) (node (lf 12416524453) (lf 7822104113566684741648) (lf 8707809067571555745862) (lf 12416524453)) (node (lf 1646665) (lf 9371765743541136310324) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 1157562554328760358) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911371) (lf 3440927) (lf 7748380193164053757978) (lf 96217938911371)) (node (lf 3288719377) (lf 7526974227183351070744) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 9371927886321861476428) (lf 1695823) (lf 1695823)) (node (lf 136355549610152) (lf 1157559258746617938) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14362787992) (lf 3490125) (lf 1125990074983792676) (lf 14362787992)) (node (lf 8120639529) (lf 8043618171436002656284) (lf 8120639529) (lf 8120639529)) (node (lf 64327135043605) (lf 738678858970333196) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323242064) (lf 9076689871766028861448) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 52228882915343) (lf 878300893584719896) (lf 9076861025044543668262) (lf 52228882915343)) (node (lf 12819226783) (lf 9150566932148176764958) (lf 12819226783) (lf 12819226783)) (node (lf 1794139) (lf 1157555956050935828) (lf 1794139) (lf 1794139)) (node (lf 1144050661371592886) (lf 9224263826554996965388) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 13624369291) (lf 9445881518900173848766) (lf 1062930883168059412) (lf 13624369291)) (node (lf 128655344107658) (lf 6862900443329807499280) (lf 8781713139655863271498) (lf 128655344107658)) (node (lf 14564270217) (lf 9298122882434240004148) (lf 14564270217) (lf 14564270217)) (node (lf 1827025) (lf 141304022384690) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 3391789) (lf 7453367395972985421850) (lf 82209907429036952849072136)) (node (lf 8855234388183685070992) (lf 8043492068447412797464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532717255) (lf 9372026969911710318676) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 1157562559160598638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 32437673631771) (lf 3539297) (lf 9076707901557701165092) (lf 32437673631771)) (node (lf 67624193450011) (lf 9372026939125384740892) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510330671253) (lf 1071933684510367756) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846348531) (lf 7305577262904345001996) (lf 16846348531) (lf 16846348531))) (node (node (lf 270367) (lf 918841536971112478) (lf 1062958370958917682) (lf 270367)) (node (lf 1564849) (lf 9371864816135868874792) (lf 1564849) (lf 1564849)) (node (lf 138003542139035) (lf 891801247240732698) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243499579) (lf 7305604285601620901902) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 112711552835723) (lf 3514795) (lf 9076689878363098628116) (lf 112711552835723)) (node (lf 15906218149) (lf 7379508356586416799760) (lf 15906218149) (lf 15906218149)) (node (lf 8634058123378647646346) (lf 9372062982216054931510) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990891) (lf 1157560357318737988) (lf 1990891) (lf 1990891))) (node (node (lf 679957) (lf 3391803) (lf 8781559990880253329434) (lf 679957)) (node (lf 134702591025301) (lf 9371846792941266337816) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965263) (lf 141296773898254) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 693629112761401352) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 120407194820747) (lf 3252619) (lf 1071947978161668134) (lf 120407194820747)) (node (lf 4094074909) (lf 7600869293167915466782) (lf 4094074909) (lf 4094074909)) (node (lf 14564384967) (lf 891790796242821134) (lf 14564384967) (lf 14564384967)) (node (lf 139104933028053) (lf 7305649320498383061004) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125905692598437) (lf 981891933230809140) (lf 1071986461069115442) (lf 125905692598437)) (node (lf 1663171) (lf 9371864818334892130348) (lf 1663171) (lf 1663171)) (node (lf 9224371956382669815962) (lf 141298250432548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 138004481663163) (lf 1071934784022134798) (lf 138004481663163) (lf 138004481663163)))))) (node (node (node (node (node (lf 1597579) (lf 9298289549712696230074) (lf 9076680867865308987406) (lf 1597579)) (node (lf 1026919682631073957) (lf 1144021519950659638) (lf 1126030756914511922) (lf 1026919682631073957)) (node (lf 178125984563269) (lf 8855419034664868462636) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369933) (lf 1157536165915082788) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479126669) (lf 3293449) (lf 9002920916466635718676) (lf 112710479126669)) (node (lf 130304812884133) (lf 7379535378184181071888) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 9371864826031473524794) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007269) (lf 945864784204152902) (lf 2007269) (lf 2007269))) (node (node (lf 1946361877) (lf 3440961) (lf 9002956948562189631514) (lf 1946361877)) (node (lf 846777897163456660) (lf 9372026936926361485336) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436416017) (lf 141303619682337) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007367613317292) (lf 9002704737087451774984) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 981886983818403978) (lf 3473785) (lf 7453367402570055188518) (lf 981886983818403978)) (node (lf 12685107381) (lf 8855256897381701435422) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164807) (lf 1157540562485264398) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 7231871351402665394188) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 40134926016521) (lf 139105067180221) (lf 7305604288900155785236) (lf 40134926016521)) (node (lf 101716168335525) (lf 1144046259834699888) (lf 9076743947946906239044) (lf 101716168335525)) (node (lf 1630279) (lf 9371864819434403758126) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 891803990382395425) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863667727) (lf 3424537) (lf 7453223280784909303834) (lf 43433863667727)) (node (lf 16040452263) (lf 9298140877041540218896) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 8043708269816829296716) (lf 114912724033677) (lf 114912724033677)) (node (lf 16711983305) (lf 1071967769371164705) (lf 16711983305) (lf 16711983305))) (node (node (lf 954848893111279748) (lf 3457353) (lf 8707610890496253411364) (lf 954848893111279748)) (node (lf 135802505322663) (lf 7379454319987958022172) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410953392339) (lf 1071945231127920648) (lf 120410953392339) (lf 120410953392339)) (node (lf 140203773485263) (lf 945830694041829384) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 103914386137229) (lf 3383707) (lf 8781559997477323096102) (lf 103914386137229)) (node (lf 4228309023) (lf 8043699237328807100446) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 882786895388745748) (lf 8120901657) (lf 8120901657)) (node (lf 136905775538391) (lf 1107962482066341900) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 900812294115631236) (lf 140204578889951) (lf 7453232284685629177876) (lf 900812294115631236)) (node (lf 12550791341) (lf 5829873768000938803216) (lf 8781713137456840015942) (lf 12550791341)) (node (lf 119310502125765) (lf 7822338320538517733428) (lf 119310502125765) (lf 119310502125765)) (node (lf 778329) (lf 141300532297778) (lf 778329) (lf 778329))) (node (node (lf 927828394321764490) (lf 3227941) (lf 9224119719063502241818) (lf 927828394321764490)) (node (lf 7583703057) (lf 9150287705672744402968) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 9372062994310682837068) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941739) (lf 1157555961956515948) (lf 1941739) (lf 1941739))) (node (node (lf 10330573028833030774792) (lf 3391829) (lf 9002893903664964468772) (lf 10330573028833030774792)) (node (lf 16711622839) (lf 7600977378459460927516) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530389) (lf 141296639819788) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194349) (lf 8781596009781667708936) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551960982613844549646) (lf 981891931351760920) (lf 9076897053841562697766) (lf 10551960982613844549646)) (node (lf 516145) (lf 9372026940224896368670) (lf 516145) (lf 516145)) (node (lf 67626341195803) (lf 1157560354097512468) (lf 67626341195803) (lf 67626341195803)) (node (lf 16712130805) (lf 8781596011980690964492) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 42334217707533) (lf 1056881) (lf 7305793440084505690132) (lf 42334217707533)) (node (lf 59926403915789) (lf 7895918111459421437968) (lf 8781713144053909782610) (lf 59926403915789)) (node (lf 181424653697099) (lf 8043618185729653817398) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105565) (lf 945863684692525124) (lf 2105565) (lf 2105565))) (node (node (lf 114908697059465) (lf 3506479) (lf 9076680874462378754074) (lf 114908697059465)) (node (lf 1482805) (lf 7379481339386699038744) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 9372081014206750490710) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104127639757) (lf 1157562559697469558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3959676955) (lf 3342701) (lf 9224317882944665042980) (lf 3959676955)) (node (lf 16845873339) (lf 6862963501421172195358) (lf 16845873339) (lf 16845873339)) (node (lf 9003002018649834406036) (lf 1125988426924900364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867093) (lf 7231817308207136849932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319069) (lf 1135014319085289502) (lf 945866977925742642) (lf 1319069)) (node (lf 1548449) (lf 9297942734051098345516) (lf 1548449) (lf 1548449)) (node (lf 122610245001371) (lf 1062938033081122842) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204713140467) (lf 9076536752677232869390) (lf 140204713140467) (lf 140204713140467))))) (node (node (node (node (lf 11074084997) (lf 68727732084829) (lf 8781541969884674048014) (lf 11074084997)) (node (lf 1368103) (lf 1135017070347386952) (lf 7748524331441874059332) (lf 1368103)) (node (lf 125907840344261) (lf 7379508373079091216430) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853197) (lf 1062939679260966945) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835717) (lf 3244301) (lf 8781596016378737475604) (lf 112711552835717)) (node (lf 1433647) (lf 9371783738148436525072) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 9150566947541339553850) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676933) (lf 1157554859894734918) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 3547567) (lf 9003074042152501477402) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 6641539521041959993372) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16174948559) (lf 1157503178686709768) (lf 16174948559) (lf 16174948559)) (node (lf 7584210991) (lf 7748371176069194350600) (lf 7584210991) (lf 7584210991))) (node (node (lf 51129237069845) (lf 3219847) (lf 9002893904764476096550) (lf 51129237069845)) (node (lf 12685058221) (lf 7600896314765679738910) (lf 12685058221) (lf 12685058221)) (node (lf 14967038151) (lf 1071934784021995534) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040563618382004) (lf 8707610877302113878028) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 84122371432581) (lf 9445872513900345000124) (lf 9076491719979493965844) (lf 84122371432581)) (node (lf 11879653543) (lf 6198790635077291409424) (lf 9076897070334237114436) (lf 11879653543)) (node (lf 5839118407) (lf 9371909855430677545006) (lf 5839118407) (lf 5839118407)) (node (lf 8523603999) (lf 945847192018108454) (lf 8523603999) (lf 8523603999))) (node (node (lf 1216014783430770703) (lf 3391773) (lf 9002749782979330211866) (lf 1216014783430770703)) (node (lf 105015105872015) (lf 5829873772398985314328) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 9150539935839179931724) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712081577) (lf 1126010965704917025) (lf 16712081577) (lf 16712081577))) (node (node (lf 12282224793) (lf 3195211) (lf 882795691481907236) (lf 12282224793)) (node (lf 1515577) (lf 6715398554930970476572) (lf 1515577) (lf 1515577)) (node (lf 1089990970819895490) (lf 1125988426656464904) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1144046262788374702) (lf 7305793433487435923464) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 6936696433977169445004) (lf 878288798419763216) (lf 8707809049979369701414) (lf 6936696433977169445004)) (node (lf 12819325111) (lf 8043708244528061857822) (lf 12819325111) (lf 12819325111)) (node (lf 14564384921) (lf 891801246838079508) (lf 14564384921) (lf 14564384921)) (node (lf 136905775308983) (lf 9076680866765797359628) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 10403029131) (lf 140204578693311) (lf 9002758786880050085908) (lf 10403029131)) (node (lf 15772115117) (lf 7600761199080276983824) (lf 9224444002425929318470) (lf 15772115117)) (node (lf 114912455614601) (lf 9298077846437966217268) (lf 114912455614601) (lf 114912455614601)) (node (lf 761889) (lf 141301337702450) (lf 761889) (lf 761889))) (node (node (lf 1187857) (lf 3162407) (lf 945840589646479386) (lf 1187857)) (node (lf 16174686383) (lf 6346391613663047041048) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 9371927887421373104206) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 1157560360003092588) (lf 16846250187) (lf 16846250187))) (node (node (lf 14563877013) (lf 3359067) (lf 8707755005684329529380) (lf 14563877013)) (node (lf 12416524441) (lf 8043708243428550230044) (lf 12416524441) (lf 12416524441)) (node (lf 134704470319301) (lf 891789696731193356) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175177937) (lf 9076870015751124008968) (lf 16175177937) (lf 16175177937))) (node (node (lf 122606218076303) (lf 927848736091652124) (lf 945863679390810162) (lf 122606218076303)) (node (lf 466993) (lf 7379517376979811090472) (lf 466993) (lf 466993)) (node (lf 67626072629275) (lf 1157515274522755098) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712114393) (lf 9076870017950147264524) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1207006484530069517) (lf 2105585) (lf 9002893894868871446548) (lf 1207006484530069517)) (node (lf 11068532865974057410572) (lf 9297870661063897497616) (lf 9076870056433054236754) (lf 11068532865974057410572)) (node (lf 129206509478091) (lf 9298077847537477845046) (lf 129206509478091) (lf 129206509478091)) (node (lf 1777825) (lf 1071964470836232225) (lf 1777825) (lf 1777825))) (node (node (lf 6493974569610265067656) (lf 3309875) (lf 8707755000186771390490) (lf 6493974569610265067656)) (node (lf 64324987412517) (lf 7527109335172172431384) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 9372081016405773746266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091597) (lf 6124985639985762959368) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87421711769739) (lf 3441009) (lf 9076897052742051069988) (lf 87421711769739)) (node (lf 138001528610971) (lf 7379481342685233922078) (lf 138001528610971) (lf 138001528610971)) (node (lf 1761367) (lf 725164211931660302) (lf 1761367) (lf 1761367)) (node (lf 1675407239156768820) (lf 8707556834106585333772) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 29140078370853) (lf 954870334929666092) (lf 1107996566926999602) (lf 29140078370853)) (node (lf 2105529) (lf 7527109346167288709164) (lf 2105529) (lf 2105529)) (node (lf 138003407855771) (lf 1098966830100152346) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067163867) (lf 7748380186566983991310) (lf 139105067163867) (lf 139105067163867))))) (node (node (node (node (lf 13221601413) (lf 114852675792889672658419804) (lf 8707809036785230168078) (lf 13221601413)) (node (lf 11678318759) (lf 1144026468625399884) (lf 9076689904751377694788) (lf 11678318759)) (node (lf 117111747289221) (lf 9150404811357684154414) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353237) (lf 1157559255659610148) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046280383705464964) (lf 3375377) (lf 9003074038853966594068) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 9150485859658302554128) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 9298276008120105762874) (lf 114912724082829) (lf 114912724082829)) (node (lf 15369543845) (lf 1157559257941311558) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3260741) (lf 9224443978236673507354) (lf 99516071190661)) (node (lf 34638307680295) (lf 7600770212876601507868) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432081) (lf 738678858701897736) (lf 14027432081) (lf 14027432081)) (node (lf 8523735119) (lf 7453232278088559411208) (lf 8523735119) (lf 8523735119))) (node (node (lf 85837127663781805736280084) (lf 3375485) (lf 7748524314949199642662) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 9297996769550045495326) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 1125977980355747854) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 9224119711366920847372) (lf 2023543) (lf 2023543)))) (node (node (node (lf 110511187370117) (lf 69827243729007) (lf 7305649324896429572116) (lf 110511187370117)) (node (lf 97318121808009) (lf 7379382255796850196496) (lf 9002920943954426413126) (lf 97318121808009)) (node (lf 113263121064130) (lf 9372062977818008420398) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070879) (lf 1098969576328445985) (lf 14967070879) (lf 14967070879))) (node (node (lf 96217938927759) (lf 3522845) (lf 7231871359099246788634) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 6641530511643681980440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 9298122895628379537484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355549839528) (lf 1071972170840522834) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 12215107736) (lf 3342667) (lf 1062939679261081636) (lf 12215107736)) (node (lf 3825639449) (lf 9371765730346996776988) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 1157506477490077708) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 8707754990291166740488) (lf 1974385) (lf 1974385))) (node (node (lf 8117414157133615890572) (lf 878288798956634136) (lf 9224317884044176670758) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 8043735266125826129950) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 1157540562887917588) (lf 16711885001) (lf 16711885001)) (node (lf 1144050661371822294) (lf 8781541968785162420236) (lf 1144050661371822294) (lf 1144050661371822294)))) (node (node (node (lf 1171595) (lf 9445881521099734106302) (lf 891794094777843732) (lf 1171595)) (node (lf 102266259734666) (lf 6346391609265000529936) (lf 8781596046065551425610) (lf 102266259734666)) (node (lf 14564270277) (lf 8855392017465150701620) (lf 14564270277) (lf 14564270277)) (node (lf 106390194915959185433296928) (lf 141303619682354) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 26939175854089) (lf 3506473) (lf 1107970178647736346) (lf 26939175854089)) (node (lf 11879653521) (lf 7379409281792660979736) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 9372081009808703979598) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 1108016361022341230) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 9224263839749136498724) (lf 7969822190145161560200)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 119311307415701) (lf 1157540562351046668) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 6051198665889813790732) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966841503) (lf 1135014318951071772) (lf 1126007667169984562) (lf 14966841503)) (node (lf 96718788214909369626001440) (lf 7822320299542938452008) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733439131) (lf 882794047985975322) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827377979483) (lf 7748299121773691174926) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 112709673787531) (lf 3416479) (lf 8707754996888236507156) (lf 112709673787531)) (node (lf 15906250925) (lf 9371720687753653223440) (lf 15906250925) (lf 15906250925)) (node (lf 8634058124478226456770) (lf 9298140897932261146678) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925349) (lf 1157559257807093828) (lf 1925349) (lf 1925349))) (node (node (lf 7674638256168252833928) (lf 3359031) (lf 9224263834251578359834) (lf 7674638256168252833928)) (node (lf 93091568025198314593222676) (lf 8043681219631762702360) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092566125265038) (lf 9372081032898448162936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 7748299118475156291592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120407060603019) (lf 3539313) (lf 909818389160411174) (lf 120407060603019)) (node (lf 4094124085) (lf 9150368773764572102686) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415315) (lf 88520215904270) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576213) (lf 9224065668171392303116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 160532187676709) (lf 900827139937992756) (lf 1098993765584617522) (lf 160532187676709)) (node (lf 9445588753034933305504) (lf 8043699245025388494892) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029675162) (lf 1157560354500165658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578791643) (lf 891790796242960398) (lf 140204578791643) (lf 140204578791643))))) (node (node (node (node (lf 7231862348606289805445) (lf 139105067245805) (lf 9003083042754686468110) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 1135023667417153620) (lf 9076707919149887209540) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 7600959373956556062766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353181) (lf 91270270042150) (lf 16980353181) (lf 16980353181))) (node (node (lf 1171471) (lf 3490065) (lf 6125057707475405668378) (lf 1171471)) (node (lf 131403519221927) (lf 9298077826646756917264) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629963) (lf 9371864833728054919240) (lf 130306960629963) (lf 130306960629963)) (node (lf 974919) (lf 945866977925742625) (lf 974919) (lf 974919))) (node (node (lf 117108525670533) (lf 3211591) (lf 7231871364596804927524) (lf 117108525670533)) (node (lf 12416639143) (lf 8855148809891132719132) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 1157532865501102088) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 9224119709167897591816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 103914386186389) (lf 3473789) (lf 9076689888258703278118) (lf 103914386186389)) (node (lf 4228341807) (lf 8043681222930297585694) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 747686058761961492) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 945832893065084940) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 110512261177481) (lf 69826975227999) (lf 9076536755975767752724) (lf 110512261177481)) (node (lf 11342749833) (lf 8043465042451602014224) (lf 8781596043866528170054) (lf 11342749833)) (node (lf 40136939708425) (lf 7600896326860307644468) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587343) (lf 107756703334433) (lf 17114587343) (lf 17114587343))) (node (node (lf 113810124955787) (lf 3490079) (lf 8707610884998695272474) (lf 113810124955787)) (node (lf 3288702993) (lf 7600761203478323494936) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556295) (lf 9150666036628746534988) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664285675688) (lf 1108000967859552338) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14362787998) (lf 3359055) (lf 7305793448880598712356) (lf 14362787998)) (node (lf 8120639513) (lf 8855274910680699322396) (lf 8120639513) (lf 8120639513)) (node (lf 102762089264516544363790356) (lf 1157515273583230988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161132323242032) (lf 7748542312855034740744) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 52231030431771) (lf 918841536568459288) (lf 9224434977634488516646) (lf 52231030431771)) (node (lf 17114325167) (lf 9298140884738121613342) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978123) (lf 1098959680723755028) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144050111280234678) (lf 7748542315054057996300) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1663115) (lf 2105473) (lf 1071938082557018132) (lf 1663115)) (node (lf 128655344124042) (lf 7379409277394614468624) (lf 9076861044835752968266) (lf 128655344124042)) (node (lf 7969930299079227113608) (lf 9298140896832749518900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105567) (lf 1157533969039278148) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 3440941) (lf 7748515301152875118618) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 8855148807692109463576) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 9298276022413756923988) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441600868428) (lf 1157560360539963508) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 50029859676187) (lf 3178861) (lf 9224281854147646013476) (lf 50029859676187)) (node (lf 67623924949019) (lf 9372062967922403770396) (lf 67623924949019) (lf 67623924949019)) (node (lf 134705007206549) (lf 1098955282677243916) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880275) (lf 7748299120674179547148) (lf 16577880275) (lf 16577880275))) (node (node (lf 270365) (lf 927848736225869854) (lf 1071965570347876402) (lf 270365)) (node (lf 1564833) (lf 9372026945722454507560) (lf 1564833) (lf 1564833)) (node (lf 122610245066955) (lf 909815645750247450) (lf 122610245066955) (lf 122610245066955)) (node (lf 1702429936701104218) (lf 7748326143371455447054) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 86321394720901) (lf 3547567) (lf 9224263830953043476500) (lf 86321394720901)) (node (lf 12684992653) (lf 8043591143241168617488) (lf 12684992653) (lf 12684992653)) (node (lf 8634058124478159274122) (lf 9372080996614564446262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925315) (lf 1157562556342026308) (lf 1925315) (lf 1925315))) (node (node (lf 417819) (lf 3473723) (lf 9076707896060143026202) (lf 417819)) (node (lf 103915996881045) (lf 8043699234030272217112) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465169) (lf 88520619204628) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 7305604282303086018568) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 120409073901723) (lf 3375481) (lf 1098969576328544294) (lf 120409073901723)) (node (lf 8389107765) (lf 8043591150937750011934) (lf 8389107765) (lf 8389107765)) (node (lf 16577667287) (lf 891801246435426318) (lf 16577667287) (lf 16577667287)) (node (lf 139104933028021) (lf 7748371178268217606156) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99517145063557) (lf 1080971125033140276) (lf 1099008059235991602) (lf 99517145063557)) (node (lf 1728707) (lf 8043708252224643252268) (lf 1728707) (lf 1728707)) (node (lf 6241869909) (lf 882795691481792545) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034555501134042) (lf 1098956382189010958) (lf 9372081034555501134042) (lf 9372081034555501134042)))))) (node (node (node (node (node (lf 13020250244) (lf 9372076526007534436538) (lf 9224254820455253835790) (lf 13020250244)) (node (lf 1026915284316102788) (lf 918841538850160698) (lf 1108019656671526962) (lf 1026915284316102788)) (node (lf 178126521434181) (lf 9298140892434703007788) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241755165) (lf 945846087204503585) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3326217) (lf 9076707892761608142868) (lf 112711552868493)) (node (lf 130303739076749) (lf 7527109330774125920272) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 8043708259921224646714) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876165) (lf 945864782056669254) (lf 1876165) (lf 1876165))) (node (node (lf 29139004497941) (lf 3473729) (lf 9076743924857162055706) (lf 29139004497941)) (node (lf 1098981675520925860) (lf 9372080980121890029592) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965201) (lf 137449759055994) (lf 7583965201) (lf 7583965201)) (node (lf 1957999) (lf 9076491713382424199176) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952621706) (lf 3506553) (lf 7748515307749944885286) (lf 981886983952621706)) (node (lf 12685107373) (lf 9297978755151535980574) (lf 12685107373) (lf 12685107373)) (node (lf 14430134471) (lf 1062927584633036814) (lf 14430134471) (lf 14430134471)) (node (lf 134705544077493) (lf 7305658327697637818380) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 40134926082057) (lf 139104127525053) (lf 7453178241490100633620) (lf 40134926082057)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 9224317900536851087428) (lf 92919941079177)) (node (lf 47834058006599) (lf 8855364992568851546158) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 891803994342080550) (lf 8523604055) (lf 8523604055))) (node (node (lf 1215997190170869775) (lf 3490073) (lf 7748371185964799000602) (lf 1215997190170869775)) (node (lf 12819226767) (lf 9371927853336512643088) (lf 12819226767) (lf 12819226767)) (node (lf 130306960629957) (lf 8855365009061525962828) (lf 130306960629957) (lf 130306960629957)) (node (lf 16711983273) (lf 1157555959674814538) (lf 16711983273) (lf 16711983273))) (node (node (lf 954862087519273109) (lf 3490121) (lf 8781397866791225835556) (lf 954862087519273109)) (node (lf 16577454263) (lf 8043537106642709839900) (lf 16577454263) (lf 16577454263)) (node (lf 133605361377491) (lf 1157559253780561928) (lf 133605361377491) (lf 133605361377491)) (node (lf 140203773485231) (lf 1071931485487251464) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506572181645) (lf 3506559) (lf 9002920926362240368678) (lf 121506572181645)) (node (lf 8523341879) (lf 8855355976573503766558) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 882794047583322132) (lf 14564384981) (lf 14564384981)) (node (lf 136905775538359) (lf 1125976880844259340) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 900812294652502148) (lf 140204578889919) (lf 7748380189865518874644) (lf 900812294652502148)) (node (lf 11745468555) (lf 6862891436130552741904) (lf 9003074066341757288518) (lf 11745468555)) (node (lf 13490512069) (lf 7896125296833490157620) (lf 13490512069) (lf 13490512069)) (node (lf 778273) (lf 111061479538738) (lf 778273) (lf 778273))) (node (node (lf 927837190414786698) (lf 3260709) (lf 882790193923768346) (lf 927837190414786698)) (node (lf 11879702701) (lf 9297861658262689251352) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330831) (lf 9372081008709192351820) (lf 61029271330831) (lf 61029271330831)) (node (lf 16846282987) (lf 1099008059235991585) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252200188107194376) (lf 3424597) (lf 9076680879959936892964) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 8043699236229295472668) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785989) (lf 882782497342234636) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107185) (lf 9002956938666584981512) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579279) (lf 1135014318682636312) (lf 9224480013630762303526) (lf 10671579279)) (node (lf 516129) (lf 9298275992726942973982) (lf 516129) (lf 516129)) (node (lf 67626072694859) (lf 1157562553120800788) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554777) (lf 9002956940865608237068) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 42334217805837) (lf 2105599) (lf 7453367392674450538516) (lf 42334217805837)) (node (lf 59927477723149) (lf 8043492064049366286352) (lf 9003074072938827055186) (lf 59927477723149)) (node (lf 181425459003467) (lf 9297996782744185028662) (lf 181425459003467) (lf 181425459003467)) (node (lf 1810593) (lf 1157540566109143108) (lf 1810593) (lf 1810593))) (node (node (lf 97316510998665) (lf 3162419) (lf 9224254827052323602458) (lf 97316510998665)) (node (lf 33538661834789) (lf 7379508360984463310872) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439662223) (lf 9298239996915272777818) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307900154029) (lf 630578717978099720) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6107160603) (lf 3285391) (lf 9003074047650059616292) (lf 6107160603)) (node (lf 138001394393243) (lf 8043555122140730982430) (lf 138001394393243) (lf 138001394393243)) (node (lf 9002984002601856041108) (lf 1157562552583929868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867061) (lf 7305604284502109274124) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1319065) (lf 954870334661230632) (lf 1062960569982206002) (lf 1319065)) (node (lf 2105533) (lf 9371729710346070769708) (lf 2105533) (lf 2105533)) (node (lf 138003676356763) (lf 1157554856941944858) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204713140459) (lf 747675606824828942) (lf 140204713140459) (lf 140204713140459))))) (node (node (node (node (lf 13221568645) (lf 68727732019293) (lf 9076689875064563744782) (lf 13221568645)) (node (lf 3691323431) (lf 927853686511222860) (lf 8707755023276515573828) (lf 3691323431)) (node (lf 112713432342661) (lf 8043591159733843034158) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353243) (lf 1157554857613033508) (lf 16980353243) (lf 16980353243))) (node (node (lf 112711552966797) (lf 3293453) (lf 9002956945263654748180) (lf 112711552966797)) (node (lf 61026049777679) (lf 7600959357463881646096) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 9298140900131284402234) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676901) (lf 1071965570347876385) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 3178821) (lf 9076861018447473901594) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 6862900449926877265948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027448465) (lf 725160912994074632) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574799) (lf 9076536749378697986056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 51129237069837) (lf 3244411) (lf 9076680881059448520742) (lf 51129237069837)) (node (lf 12685058205) (lf 8043618172535514284062) (lf 12685058205) (lf 12685058205)) (node (lf 16577716439) (lf 1071945231530573838) (lf 16577716439) (lf 16577716439)) (node (lf 9150688575524852891828) (lf 8781397853597086302220) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 92918464454789) (lf 9445872513899808129212) (lf 6125057704176870785044) (lf 92918464454789)) (node (lf 101716168335497) (lf 6346364587667236257808) (lf 7748542346939895201862) (lf 101716168335497)) (node (lf 1468220762757857351) (lf 9298140893534214635566) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 1157540564095877158) (lf 14967070935) (lf 14967070935))) (node (node (lf 87420906365067) (lf 3440925) (lf 9076536759274302636058) (lf 87420906365067)) (node (lf 131404458746023) (lf 6198808653873847435288) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 9298113888429124780108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16174882985) (lf 1157562556744679498) (lf 16174882985) (lf 16174882985))) (node (node (lf 14429708441) (lf 3244363) (lf 891802890870865956) (lf 14429708441)) (node (lf 3825655861) (lf 7379481341585722294300) (lf 3825655861) (lf 3825655861)) (node (lf 1089990970954113218) (lf 725157614727577612) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1080995317913600174) (lf 7748515291257270468616) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 8117288054694580748428) (lf 918841536031588368) (lf 8781596026274342125606) (lf 8117288054694580748428)) (node (lf 12819325103) (lf 8855364983772758523934) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 1157533965818052628) (lf 14564368585) (lf 14564368585)) (node (lf 140204310421687) (lf 7453376395475658784780) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1155211) (lf 140204310388959) (lf 9076545763175022510100) (lf 1155211)) (node (lf 12550791307) (lf 8043483056850111528976) (lf 9076897071433748742214) (lf 12550791307)) (node (lf 14564270279) (lf 9371864822732938641460) (lf 14564270279) (lf 14564270279)) (node (lf 729169) (lf 141303082745906) (lf 729169) (lf 729169))) (node (node (lf 9346855575561) (lf 3211559) (lf 1062934181702942746) (lf 9346855575561)) (node (lf 11879686313) (lf 6420178589958019465240) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 9150666037728258162766) (lf 131405666967755) (lf 131405666967755)) (node (lf 2056427) (lf 1126029657402867745) (lf 2056427) (lf 2056427))) (node (node (lf 12416393353) (lf 3318163) (lf 8781541981979301953572) (lf 12416393353)) (node (lf 16711622825) (lf 9371900838335818137628) (lf 16711622825) (lf 16711622825)) (node (lf 117112149942421) (lf 891801246301208588) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177905) (lf 9076897037348888281096) (lf 16175177905) (lf 16175177905))) (node (node (lf 122608365592731) (lf 954870333855924252) (lf 1062957271447273522) (lf 122608365592731)) (node (lf 466977) (lf 9371765736944066543656) (lf 466977) (lf 466977)) (node (lf 104576584825608357357961242) (lf 747686059164614682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 9076897039547911536652) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1207006484530167821) (lf 3187075) (lf 9076680871163843870740) (lf 1207006484530167821)) (node (lf 90673421238059478307602444) (lf 7379454313390888255504) (lf 9076897078030818508882) (lf 90673421238059478307602444)) (node (lf 113813212455051) (lf 9371864823832450269238) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105553) (lf 1071964474259128388) (lf 2105553) (lf 2105553))) (node (node (lf 7674566190327676371080) (lf 3326259) (lf 8781541976481743814682) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 8043618169236979400728) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 9298276037806919712880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 666607514997129224) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008792731) (lf 3457393) (lf 9224480012531250675748) (lf 102815008792731)) (node (lf 16845856923) (lf 7600842271570151194654) (lf 16845856923) (lf 16845856923)) (node (lf 65426781003847) (lf 1157509776159227918) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675405039931916340) (lf 8781343810401557757964) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1315079681447624741) (lf 981891932693938220) (lf 1126010965704917042) (lf 1315079681447624741)) (node (lf 1450145) (lf 8043618180232095678508) (lf 1450145) (lf 1450145)) (node (lf 138003407790235) (lf 1157559254988521498) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067032763) (lf 8781397854696597929998) (lf 139105067032763) (lf 139105067032763))))) (node (node (node (node (lf 11074183301) (lf 114852675792889672658288700) (lf 8781596013080202592270) (lf 11074183301)) (node (lf 12215189671) (lf 1135020368882270286) (lf 9224263857341322543172) (lf 12215189671)) (node (lf 125907840311429) (lf 9371765740242601426990) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832803997) (lf 1157560355171254308) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582794) (lf 3408145) (lf 9076861015148939018260) (lf 7527046286980976582794)) (node (lf 11879702671) (lf 9298059812248247402512) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849541) (lf 9372080998813587701818) (lf 121509793849541) (lf 121509793849541)) (node (lf 974959) (lf 1107994370789785670) (lf 974959) (lf 974959))) (node (node (lf 117108257235077) (lf 3293509) (lf 9076897047244492931098) (lf 117108257235077)) (node (lf 65424633258023) (lf 7822131141761518780444) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 1157515273314795528) (lf 16174948553) (lf 16174948553)) (node (lf 8523735087) (lf 7748380183268449107976) (lf 8523735087) (lf 8523735087))) (node (node (lf 85837127663781805736280076) (lf 3391869) (lf 8707755006783841157158) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9371783745845017919518) (lf 16980091037) (lf 16980091037)) (node (lf 5973401685) (lf 725164212334313492) (lf 5973401685) (lf 5973401685)) (node (lf 8523817079) (lf 882782497342373900) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 110512261111941) (lf 69827243728959) (lf 7453223277486374420500) (lf 110512261111941)) (node (lf 11879653541) (lf 7526956208386795044880) (lf 9076707920249398837318) (lf 11879653541)) (node (lf 117661167575234) (lf 9372080992216517935150) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967038159) (lf 1157559255793827878) (lf 14967038159) (lf 14967038159))) (node (node (lf 113810124972175) (lf 3359007) (lf 7305658335394219212826) (lf 113810124972175)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 8855419052257054507084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131956697792680) (lf 1157555960211685458) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14362591384) (lf 3391821) (lf 1071946878650040356) (lf 14362591384)) (node (lf 8120639541) (lf 7527109337371195686940) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158293) (lf 725164211797442572) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946257) (lf 8781541966586139164680) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302559) (lf 878294296514854936) (lf 8781713119864653971494) (lf 1302559)) (node (lf 12819292319) (lf 8043744273325080887326) (lf 12819292319) (lf 12819292319)) (node (lf 14564270233) (lf 1157554856539291668) (lf 14564270233) (lf 14564270233)) (node (lf 1144050661371822262) (lf 9002902897670079692812) (lf 1144050661371822262) (lf 1144050661371822262)))) (node (node (node (lf 13624270987) (lf 9445881521099733975230) (lf 909808493555761172) (lf 13624270987)) (node (lf 128655344124076) (lf 6420178585559972954128) (lf 9002956974950468698186) (lf 128655344124076)) (node (lf 13490495625) (lf 9298113875234985246772) (lf 13490495625) (lf 13490495625)) (node (lf 1827037) (lf 135250735710258) (lf 1827037) (lf 1827037))) (node (node (lf 44531361898505) (lf 3522857) (lf 1125984577425653786) (lf 44531361898505)) (node (lf 16174686377) (lf 7526983234382605828120) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 9298140914424935563348) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930605) (lf 1157560360137310318) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269787) (lf 3490145) (lf 7748542328248197529636) (lf 1269787)) (node (lf 67624059232283) (lf 9298140883638609985564) (lf 67624059232283) (lf 67624059232283)) (node (lf 134704738771093) (lf 1062926485121409036) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 666609714020384780) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140627843104910) (lf 878297595452440606) (lf 909835981346619442) (lf 8191210140627843104910)) (node (lf 1564861) (lf 8855355982071061905448) (lf 1564861) (lf 1564861)) (node (lf 138003542139083) (lf 1157532866709061658) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827377979451) (lf 9002677718788222386190) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 95118293049483) (lf 3449251) (lf 8781541973183208931348) (lf 95118293049483)) (node (lf 12684992677) (lf 7379481334988652527632) (lf 12684992677) (lf 12684992677)) (node (lf 8043708269824413548682) (lf 9371927874227233570870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990885) (lf 1107993268392067105) (lf 1990885) (lf 1990885))) (node (node (lf 221205) (lf 3408183) (lf 7748542322750639390746) (lf 221205)) (node (lf 101716973625493) (lf 8855337958876459368472) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092016033906830) (lf 141296371245064) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 6051225685288554807304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 120409073885339) (lf 3277173) (lf 945847186716246054) (lf 120409073885339)) (node (lf 4094124061) (lf 9297942726354516951070) (lf 4094124061) (lf 4094124061)) (node (lf 14564384979) (lf 882783596853862414) (lf 14564384979) (lf 14564384979)) (node (lf 139104664576181) (lf 6125057699778824273932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413531813) (lf 927848737702264884) (lf 1108000964973576242) (lf 99517413531813)) (node (lf 1614019) (lf 9150503889449974857772) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029609626) (lf 1125988427864424474) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578660539) (lf 909805195020877838) (lf 140204578660539) (lf 140204578660539))))) (node (node (node (node (lf 1122313) (lf 139105067245789) (lf 9076870019049658892302) (lf 1122313)) (node (lf 10920724719606218145800) (lf 1135024766928781398) (lf 8707809066472044118084) (lf 10920724719606218145800)) (node (lf 8412634141899923931268) (lf 8043699246124900122670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 141298384650278) (lf 6376087639) (lf 6376087639))) (node (node (lf 25840603766799) (lf 3522833) (lf 738675004639838234) (lf 25840603766799)) (node (lf 131403519221903) (lf 9371864802941729341456) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849485) (lf 9371900862525073948744) (lf 121509793849485) (lf 121509793849485)) (node (lf 974887) (lf 1157540566511796298) (lf 974887) (lf 974887))) (node (node (lf 117110136348821) (lf 3260743) (lf 7305658340891777351716) (lf 117110136348821)) (node (lf 135802102669479) (lf 9150296715071022415900) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033618231379) (lf 945844441561317384) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203907735759) (lf 882780298319118344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 121506572230805) (lf 3506557) (lf 9224263840848648126502) (lf 121506572230805)) (node (lf 4228341791) (lf 8855337962174994251806) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 1157516373631746068) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 1062926485121548300) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 110512261243017) (lf 115457138711704186634616894) (lf 747678905359712276) (lf 110512261243017)) (node (lf 11879653513) (lf 8855121781696298680336) (lf 9002956972751445442630) (lf 11879653513)) (node (lf 12101460473106039095304) (lf 8043618184630142189620) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14966972575) (lf 107762944606258) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198697611) (lf 3522847) (lf 8781397861293667696666) (lf 113811198697611)) (node (lf 7583703085) (lf 7895909108658213191704) (lf 7583703085) (lf 7583703085)) (node (lf 43435743043599) (lf 9298239989218691383372) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 1157560358258262098) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 3490127) (lf 7748515306650433257508) (lf 1253401)) (node (lf 12416639157) (lf 9150422815860589019164) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 747686058225090572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991998988336) (lf 8781559980984648679432) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10551960966121102983182) (lf 927848735823216664) (lf 9003083055948826001446) (lf 10551960966121102983182)) (node (lf 17114325151) (lf 9371927861033094037534) (lf 17114325151) (lf 17114325151)) (node (lf 67626206978075) (lf 1098966829697499156) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955258445950812216) (lf 8781559983183671934988) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1155085) (lf 1056895) (lf 1098959680723894292) (lf 1155085)) (node (lf 1417261) (lf 7526983229984559317008) (lf 9076870052035007725642) (lf 1417261)) (node (lf 1663051) (lf 9298239976024551850036) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 909834881834975265) (lf 1826977) (lf 1826977))) (node (node (lf 79724190736521) (lf 3457325) (lf 8707745992987516633114) (lf 79724190736521)) (node (lf 3691421747) (lf 9150296712871999160344) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491851) (lf 9372081013107238862932) (lf 131406606491851) (lf 131406606491851)) (node (lf 1639371844329504812) (lf 1126034055449444385) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 3959660571) (lf 3244397) (lf 8707809048879858073636) (lf 3959660571)) (node (lf 11584834534455804051482) (lf 9372080982320913285148) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 134704470204565) (lf 1157559254048997388) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 270361) (lf 954870333990141982) (lf 1098987168514752562) (lf 270361)) (node (lf 2105535) (lf 9372080988917983051816) (lf 2105535) (lf 2105535)) (node (lf 138003676356819) (lf 1157536165243994138) (lf 138003676356819) (lf 138003676356819)) (node (lf 1702429936701104186) (lf 9076491716680959082510) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 95117487743109) (lf 3383707) (lf 7748542319452104507412) (lf 95117487743109)) (node (lf 15906349229) (lf 9371756716550672252944) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 8043681238323460374586) (lf 1679437) (lf 1679437)) (node (lf 1990851) (lf 909835981346619425) (lf 1990851) (lf 1990851))) (node (node (lf 679963) (lf 3506491) (lf 9224281848650087874586) (lf 679963)) (node (lf 134702859460773) (lf 9298077831044803428376) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 88521021857818) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 7748326140072920563720) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 837756402579759242) (lf 3408249) (lf 1107976775717503014) (lf 837756402579759242)) (node (lf 4094009373) (lf 8855247890182446678046) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 1157533965415399438) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641074869) (lf 8781388846397831544844) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517413499013) (lf 1116999922052169780) (lf 1108015258624950322) (lf 99517413499013)) (node (lf 1613893) (lf 8855364991469339918380) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 1157532867380150308) (lf 6241869853) (lf 6241869853)) (node (lf 9372081034555501134010) (lf 1107963581577969678) (lf 9372081034555501134010) (lf 9372081034555501134010)))))))
set_option maxRecDepth 524288 in
private def p42691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf41408c16a6eb1d643404037806e001a9b7c1f70d694db63048198a6d71d9c682ce1526ea3702634c86707ce19941f981b5166a357c6e0818b1a0a37ba60bc867140a19941f983ed07ce305c6348059000e4dac6e081b526de2cd29b5ce9510ce19bc335936a98d3305c74a8d5f10ce2814337866b0cca0fcc1f38def03662cd40c58dc118d24d3402a800726d7002c00c8d271cea117421e8c6a98d337bc6af88670cca0f9c1f981b3166a062c6e0866f07e22e2409a815b029231a407a936d1506015403080c3048a2faa60bcd5f10ce2814337866507e60fc41f38d051bde06cc59a936b000e01546c9934d01e22e24541815b00c2027c6348beb048a305a9b5cd051bde357c433866507ce0fcc0d98b350316370433783f10002002c00c80f526da2a0c0318c6f0962137406382a326d534164338a050cca0fcc1f683e71a0a37040da8b3500b2001c9b7d36f1c2a0c3c61d937585d639529b7c8670cd60fcc1f692ab001a31cc0aa810915d534160ab886710da31e44348c7d140a341442e83f107ce040c9b78b350c120e0c0ca88b310f6267c40d86d30dae2fac1459373802e4dc29b7c86703364dcc087936f15d54dce4338a0526e30164003536f9abe219c33783f307e20fb400580171a4e03d49b68a8300422f3c12182a326514db66c988670cde0fcc1f88d2701e6033c541536b90ce19ac33283f307da0f9c9b5800d002e4aac00981551b8206d46398aeb02122cd29b5ce371caa219c1f883ed07ce38541838c3b05d637040058d27048608745e7536980a6061a9b3ceb326cb0404727529f838e06024c5c483253d2206466898b11014d8e2c38438a6c3014c003535f85e607d29aec86d10d607c49adc21b0d694d6643688690d8a1bea9abc8670c7a19ca0bcc3b102f2075a9aac2cf03ee090a9a9c8630b32187c32a443987f210e299ec51126794d462fe8198a69f142c003932107ee11729a6c3df0cba075a0b9c173000d4d2e3438422a693013404a49518caa20fc4d18950a67307943089338a68f23c417a534583ca0e241d683f4a68701dc1054c1d983a17ca9a0c68904114cfe3ab8680a67b102c22e533b809a001a99cc6310ce54cde1fb850b0c624cc4991867308d616bc21153359a92352c1fa53338816184c25853318c1618342114d9b9b3636641fa532f88d613ba996c6cb0e594cae48183d4a647142c9918672983b14a4295875f0bed2e665cc80a301422db25cccb99013e3072994c21904854c9e1fb8420a64b1d543db5323888a13ba990c3f9000d4c7e33f8006a63b0134048531b90fa256a98cc877130117f632a88ad1332254a2cbc5fd0b2d4c5e97c8190a62b266446d45978c3e165c28f86550a7a254c4cc894492af21ec4ab8654a2cb196427748e18c0a1b6c137848f11c224ee4ac893a934726944d1515da2ca17248ae53138d0e1082988c6c10e054c3e2af8306a61b2b843b38adea6170b3c1c681f71a7734f469d83f49c33386470d83f4a613066417a88af130623ca983c75b0d014c163678680a60707dc980c38d060d4bfe3418680a5fb0e3416783f4a5f71b0434052f991660f5443d89089b3b36746cf83f4a5ef186441852f590961cb2979c2f7044a0822449c893131a24b2978c94f13254bbe3658680a5db0fec368847c91f3269447c52eb8d8e1a02219c3f908654ba64cc88aca5cf21943a092e587aa25bc4b88906a5c726644b5498f92f6263a970c3f7088e10ca96fc04f04f2024296ec6930d0124f64b489a5127925764c5895ca5b321bc4ae86dca59f0c0c1054c2590da21a44338c3718661b5461252cd8cde1994003800f001212e2963c3f107ce006c00a828aa5171d74945529980964ac26e9cdd30eb64a2c9634dd3a5321b1c106886d10d2219c332865d07e60fb41ef832b259e19dc395872d0ffa0aac0eb92d91ba64b3496b85f2a5b7263444952d98cba0f7c1f981d724ea4b5e337865d0bd213bc96ac58702794b3e96792990d8e21a443392d50ffa1d7c93a52d5a59e4b542f49274a5ab4a6436386650cba17cc1fe92d38ebe1a02968c017000d4b3e34f8e58a59b17a407f8e4c925f25ec49752c7a58e4b2e6f192c981fa3932963c101257d4b1672485c91ba54a6694c869b119737ac07f8eb690e721cc46552b590da21a495a52c381fe37aa4a0c90f12814b062998408a57f03fc6e952b990da21a495c52bd8242001a95dc0651ab1250e4b38942a57309ec37e52b7888e1aca95ac4990df549d60809274a5673b742998e7aa5331d7c94c52b1802a001a945c86b10ce4a2a957c10b1b814ab600b812aa55719ac3328017003615aa954c98b11814a9e435886907da0f9c3c592a3060922264c58888a54b00642a7812aa54721ac43485510f1123ae4b388eaa51b037c02580c68f471e8c61a4be590da21a49468be4a543120494fc467253b4a44202529b929e24ca94cc69b0d4249f49478e92a52f120494ac46725271024948c92b121f262c487528f90d6219c2c287b4a51b21b443486d90db630c2945c5890f692f965f286d517c54a260c5806ea50f012c00352858902102248ec98d12394a0e6f58ea70b923ada940c67d0cf649fe2c3852ea4fb1a7c34d8ed6a4f71b6436d8ce6a4f31a5c75548cf931a233a93bc86d10ce0a94396527581fa378a939c3291c5d49c628182c30e81) (q (ReplayFast.packedGroup 6 0x1d94765868527512e26435886907da0f9c34887930846006400d83048e7b19bc39e801f171210441ff886710da31e42368c6f09fe21a463e86d50c0a281442e83f307e22f3c02f848f126e21d44b58743058a2a0c94c80f2979f219c2368c6f0e7a007c33783f307e203d49c38a829713219c4368c7910d231f42368c6f0daa1cf400f8c170cde0fcc1f88bcf171203d46ac8a8300c64e1c08e8b3497132f3c39e801f0cd619bc22e8b89274d2f3e39e801f0cd619bc22e866507e60fb40aa85630b0e04ea5c4c86710da31e44348c7d08da31bc36a873d003e305c33783f307e20134025934d01e6362c5c48a83014231c4218813c88db305c4338a0510da21ac337866b0cca11b45e7840b095e12e402886b50d0a4e942b54bcf90ce21b463c886b18f611b45e7833b0e7a007c60b886918fa281442e866f0cd619941f983ed18e61d942ce86010f8625fc43a894527121b5c5f59381150600845758155020615041ff9398a71321a44338c7d10d631ec6398765182e3b2c34293aa88db4e2460b93a31d9619bc33286a92756102c23684b8a757305c435886927531e243ac936688db305c9c486a927463b2c39e801f10ce2814337866b0cca102c99e84af00a24e9c2b187590d0211b49b153a790ce28149d2c011000d4e8e60b886710d631ec4348c7d140a19bc33586650ec61d94639840b0ad612bc25c93a180224e6e0288006a713305c433886d18f221a463e8a050cde199436b8beb27124e6625784b900a24e4e0468006a71721a44338c7d070618244368c790a0e0b140f0886b18f621741f987c312fe260443a8877115a22644aa819701b219540ab81bb013a4d345c4538990ce21b463c886918fa1b5c5f593990e7a007c4358c7b10ba19ac33283f307da0f9c1ff840b18e61d942ce86010f8625fc43a89450a82040c0aa8aeb02124e2a9c3c86710da31e44348c7d0daa305c502866507e60f9c6ac8063166a4dbe9b881b298ef016c003473d982e219c4358c7b10da31e44348c7d140a19bc332873d0dae1b545f58c6f27324dbc9c484af0972014402f8087011e2a0c59a81e1058a18241c18c77112e21d4456819703324e1c2d28aeb259a4e4a9ccc86710da31e44348c7d0daa31bc36b8beb182e21ac63d8a050cd60fcc1f883ed07ce0cec19e833727362f3c5758c3b03ee055408a828b272f01ec003536f90ce21ac63d8c730b3a21a463e876510da31e439e86d518de1b5c5f58c1710ba0fc41f387c3130221dc44c93972702349c5418685058a1e4c63b936f05154e5e433886b18f631cc2ce886918fa1d9442e87c3130221dc44c886d18f21cf436a8c6f0dae2fac60b866f0cca4e5c63b8457097131de02f80871506078463b473d982e219c4358c7b10da31e44348c7d10ba348c2288457272e1cf44b6887713024e6c9cc8c730eca4e7e2ce87c2a733219c4358c7b182e348c9cd845108ae21b463c93970e7a25b443b88d31d1a4e642d28aeb007e2f3c350821ea73b101c487891aa7370cec19e8bcf007e2baa9cccc171a46114422b886710da31e49cb873d12da21dc4c088a51a0621ac63d886918fa217433586650f861d8c3b3856b1876051408c8aea8e7b305c433886d18f2217433786650cba1d0c39e84ff09f6141c3838c6f18e22a0c25c80df09e94e5e16182c5179e00f45415393982e219c4368c7910d231f4502866f0cd619941f983ed02aa348c08b86d70daa001c5f58c6f00f612e29c4cc1710ce21b463c886918fa102c63786d508ae348a9c3c157182e219c4358c7b10da31e44348c7d10ba19bc335866507e60f9c081856b03621d8c59a87c3270a062c4c086d70daa21dc5f58c6f113212e40438a83058a31de28380dc982f1a0c36286d310ce21ac63d886d18f221a463e885d0cd6199437e86fb182e31dc324864f0b3a16842d28c7318d62bac20585610ac61d8c0898b350706206c4cb814910ea4e044b58a83058a1d0a63bcc1710da21a436286fb0da6219c4358c7b18fa217433586650cba4e1c08193890ec61d943b38c731876158408c811f09322bac59a81df0c120e0c9c98875115a265c0ca881902ae17cc63b85cb272b173474f539390ce21ac63d833d03be4e3e4518142a7134e1c08186d310ce21ac63d886d18f221a463e885d0cde0fcc1f89389166a07743048383270a206c1e6833b067a265c4cf8bcf15d621d443d896b11661d0c0cc85030a0e017c6358a83007e03d29c4d387020621b443486c50df61bf4369886710d631ec63c885d27121f0c4bf8981130e21d443b887b132e25b4453938f15d6077c0a3801f27022a0c9c8c2c50a0e1d0a9c7c86910ce31f442e8113022231cc61d8601271b0df440d5389867a0cdc575811118754e1e60b886d10d21b1437d86fd10ce19941f983e7270e4e249c5cb35011e06d29c4c6d310ce21ac63d886d18f221a463e885d0cd60fcc1f686090706206c9c28997079a0cec19e8875179e2bac4b581550e8600fc2818c6aa70f219c4358c7b10d231f433586650ec61d942b28c72a70b0e0c30487c3103625fc9c1c999132d4e0633783f307e2021c07a4c17982e23029bfd37d08112306435886d0d6921be43788c103e94df648c937b90e607d29bcc8c926ef253c48b4c1790da21a436286fd10ce21ac63d8c7d140a0fb49ba930318761d9c362886d10d2) (ReplayFast.packedGroup 6 0x19ac1f983f107da0f9c46f828b01ea2fec54f86d70042383c6ac8b0103da01840aa8c4f02362d2a46fc86b10ce331419d821b003e06fc4348cc710da330442e866b07e60fb41f3801102aa2c0435a85a500421a1454f830f00fe01f46278bfb16961d9c36b93848403002400341bf98f6004c0df82010d12081a100c8df037e21ac436820091bf06fc63d8013268106fe63d805f03d6219c4358869198e21b4660885d037e3274281826f17f607ec35948d990d621a433586650f161e343ac856284df0afc36b838104de1d0c97188da837f31ec02f81eb10ce21a4663886d198206fc00f803d153e0784162850701ba225c43a88db11b2313c0fb8bfb0dae0e0413748d990ce06fc01f8b01007a2a7c4358cc510d2331c3b3938e837f31ec0098867142a21ac6628869198e19941f983e7037e1d9c3b28c4f196207dc17a811f10ff4cec0d842f58cde0fcc1f8809b0132012c07941bf98f6004c02f81eb10d6219c6628869198e19bc33583f307e20fb417a8a9f01e6012c0df8b4b013218241c181f7189e0cdc1be8103020e4e621bec1dd261106fe33783f107e603cc04e8c7b0026017c0f58aeb10ce21a4663886d1982217433283e701062fec15f86d70702340c765826f0d26236446f820b10fe21e418188b7133a06c440d81570c8606fc0e38baa85eb31ec0098aeb10ce21a4663886d198219941f983e7019a0bd40fb8bfb0136025436b804d1d960c0c0d842f590da219c6608507058a078463d805f03d621ac6628869198e217433583f307da313c1be8337271e2c040aa810305ea23c4479887510ee225c48188af01b20f546f7936d169537be04e886b10d2219c1f9819b02264d343c68bab037237ba9c7c86718f6004c33283f307ce4e3c0818107169606c4026886727472854003538f90d6219c66285a5066e21a4663837d03c207ac17a88f110ea4e3a93bc6cb24ed4e1e33783f307e200f407a4c7b95d621ac4338cc510d2331c4368cc10cca0fcc1f38c7b189e4e8c9d581f7270e2fec5a586d7036a3b2c08f876519614eae34488c0a74f040471753a390ce31ec627868910d621b433283f307ce0c0c0da8b4b270e1ad29ccc15516014e2e4c287c2a70f219c63d8c4f15d621a4663886d198219bc1f983f103ee07f411e8bfb01ea249454f53478d1221b443582290d6932ee65d8e3098f721ac4338cc5066e21a4663837d05ca1a244368cc10cde0fcc1f883ed07be31ec3c587550d6a08f411480f506562a7c03d81e1058a141c3cf8e591c721a6c18a92e698f7219c4348cc710d633143b38c7a99770cac642c31700f531ee6af868910da21ac433866f07e60fc435a823d045203d46938e37153e1a6c0678ed31b261b2c155872c98f31d9c627420184021ad2635c40518d34de40f84c3b90da21ac434868b0f1619ec37d4c1790d6219c6628869198e0fb41f387630ece1d946278cb1061e040c08f811916962c040ee8609070606642d2833d028e2fae456899911452f3e43c896e966b01cc0034705990a1f6465d47018e0a19d43804aeb8d064d62541c3f107ce2a0c0ff800905152a0e33783f307e2001c50281f7008a01cc02a80f0940b0fc41f3804f051524960c4825f0dae018404d8d58924721b443586b5007e1aca3c9c98512e224923c6c7930cee1e3239ec013000d1af6491898312d911b6006800680f721b4435886910ce2174335866518fa31e463d846d18d6140c2d0873d179e01ec57581df067a1af45f582bf0dae1d0c4b68877114a248c502814718d21102502ca0500be219c03d8aeb08da31ac33783f307e2007c01180f515052816433886d18f211b4635850310d631ec4348c7d0d7a2fac36b885d057e1d0c4b68877114a25ac43a88db179e305c765876718760e0403d8aeb067a077c2d083ed07ce09bc0f5830f0206050a35ec867179e1cf44358c7b08da305c4348c7d140a0fc41f683e7166a1d9c61d86bd061e0a2c0908c73809e001a35ec86d10d608040fb86bc98d30ffc081856a966b219c4358c7b00f62bac19e8bcf10da31e42368c6b0b42140c60b886918fa217433786651d961f0c36a898518de21e44928b3508824e1c1ff84b8966b219c03d8aeb08da31ac00f802327022a0a03dc73d10ce21ac63d846d18d6168460b886918fa21741f883e727164e6403d81030232044c61d8b3506fa0cdc3e18c7312fe0a2c43a81eb268d01ee433886d18f221a463e8bcf182e4e6476586d518de4e2c39e8a050cd619942b592c7000e01ec6345399979e1cf4433886b18f621a463e83ed07ce1d9c61d811906114e2e5e7873d10ce21b463c886b18f6305c4348c7d0cd619941f983ed07ce2fac36b8ecb0ece30ec08c856b061e0554343800f271308f41034bcf90da21ac2368bcea70f017c433886d18f221ac63d846d18d61684281885d067a1f0c4c0887718e6077c44c8b3501062a0c16280dc98e7017c433886d18f221ac63d846d18d616844348c7d10ba4e149c586d51506021c637473d90ce21ac63d846d10d231f45028c730eca1cf49898015003231c4634473d90d2219c63e886b18f631cc3b2886d18f211b46358c17140a19bc332873d18de12bc25c805118e23b2c36b939317d531c6436886b179f1a14359473d8daa1004735446d982e219c4358c7b10da31e44348c7d08da31bc36a873d18e6))) (q (ReplayFast.packedGroup 6 0x21a4433886b19ea337c2ce84ff1a06040c42e866f0cd639ac2008ca308ba007c9d186a917be0b0c19d874312da21dc452934aa7473a3454f86a11c614d2e0a38149160d331600c8422940b00649a541118d0a04423bcc14717d60662137c86d10d2219c5e486d5178904463bc886910d609bc088886d0f1219ec3aa86fb140a2a7c65d4a0590da21a43bc886b0f1219ec37d8a050f1a0c0c1378111001633140df4a0590d621a433c867f0f111de60df886d10d2219c2a887790cf219f45128a270df61b549b34779996209bc088800b037e4ea417a877927464c223bcc1bf04de044450293a905ea002c3bc9309044e4aba9d4c55126cd4e1633783f307e210d40218071016603c261dc86b10ce30ea502ca0504de044400581bf10da21a433283f307ce4db49c286770cf61d543bc86fb19760bd40a481350246001c03b816d03654e16502936d27464e1443588670f6d4e8e435886906061a4c3c5538584de044400581bf19624e129ccc04d26994e166628cbaa6db21ac43383ed07be0cac3aa8c3b8b221ed2502c5510a6209bc088800b037e21b4435886918e210ec34293850eaa1e2c67b86b505ca0c0c10d803d26da30ec1f883e705162814049536d90da21a4380825f26d94e16342826f02222a7c2a8866b0cba0fb41ef93798b260cac9a1c1490275331698482f498770bd49b3426f87ee09ba088c11103dd2bae7468eb30ade3b320f7c66b0cde11746384111837e21b4435886907da0f7c1fc86850d6a1acc21d811118764de40f78aeb0f161d5473d8cc5268e0cac6428e22998b4d0c7354aeb837e1a14436886b0d6a1acc21d8c3b07f204449bc81ef1cd60bd4181891710e3004498442f590da21a44338aeb198a33ca0f7c3f104361a140df886b10d2219c33783f310e21e2c3c48cf705ca0c0c2988121000e281417a80f5122e383c6ac81ef00ce01945284871837e1d64438830318f64d0e48b8d51802231ca48bc3f107ce0a2c5758cc090e31d64342821b10d621a43c6853118f606fc436886910ce121c2408d51080e245c43888c9270a07c26a8d3431a7a354400b938f80ba001a9a1c011000e014409193431c094de67209379037d4e1636c86db19e54de67278487090235149d08e489877086c436886b10d21c0461d86fb04be0b94181867b25461e24298936da6da37ec0f78e40a6db4c3c0f781011c154c3e0808e6683df07bc1bed379080d0446342886d10d621a40888c3b0df6046433d8788822321ac43686850d6a0fe40df886906fa39ac0888119275104460df837d02221a1443588690f1a1e2c08b8755000e32ec1148a0505ea3564241805d1d4532ee7278ecd07da0f7c65d437d87e204443b1810310da21ac43488670cde0fcc9c28cf319e22d6c3028aeb07064db43c68c61022e0cdc98781eb06fa017c03180f515514e161f881110ec6040c435886910ce19bc1f986d50db233d45af8c0b0c0e4db43c68c63022e0cdc1bd8007140a07ac1be805f00c603d4555536d86060454984530f90da21a44338cf315d64c265028006a55f1a4c1044def9cf61204755411190d621a408981110f19348e435886910ce33d43d08ce499ef21ac434878b023e1e22662c6d918153306434886710da33cc33783f307e20f9c07a828b1556302c03286d91ab132c6345935895d721b44338aea97f721b443586ba95d71b5436d8c08942b21b4435866f0cd61174359426f8abe2e220dfc1bf15d6219c4368cc110d2331c50a86d717f6281413793a2993b229c0a14c798ece4aba580ce5502023aea50ac1bf15d621ac4338cc510d2331c1f683e7142a0c1c63c8eca942b285410d8b00982f1a1435a4a1595d606fc7078867142a21ac6628869198e305c65887651d961e345c48c7105ca39ac21d8b4b0809305e5758e4f037e383c433886b198a21a46638531182e39ac5d5876705d63b2c6db855118f704047594c1795d6393c0df8e0f10d6219c6628869198e305c627876705d63b2c2af8db6982f0fb41f3930f06092f6e22b841e975710245a5d37903e52c0634288c0953f21b443582330d69249613781bf15d6219c50a8869198e21b4660866507e60fc41f3828b17f62c0454f892526de2d2a580c86707e209bc50a866f07e623ce07888f180aa001a137c1bf15d6219c4348cc710da3304435866507e60fc41f3826f11e20a2c5fd86d71ab2348c00581b51696018454f802f00621aea478c26f037e2bac4358867198a21a4663886d1982217433583f307da017c0048011182e348c67b81550dae2c045fd85a5067a01fc3e18a9f13120b1428380dd11bf21f444f426f837e2bac4358867198a21a4663886d1982217433583f307da0f9c00f88f10022055458085a5067a09bc54f807f00fa2fec5a586d71b6e4e140838763061e313a137c86b10ce33141f983ed003e19ac478801102aa2c0419e85a5002a017c46f8bdb15d621a4663886d19820b142838023193a1aa41378bfb01122d2c4798c4f11b21d9c0838dc091e70f9c0df83ed060909be42e86d704de1d0c735896d080a21dc48b898110e21f0c464876703e523c600f83ed07e206fc43388df17b6090c0008aeb10d2331c4368cc10cde19941f983e7051603d45fd8a9f0dae356403080cf1696362c0d982a304aa05bc06148df803e06fc575886710d2331c4368cc10cde) (q (ReplayFast.packedGroup 6 0x34440118b0481ab219c436866f07e20fcc13480f51552265c4a288ad10d233cc1c1860903ba21ac678885d0cca1d942ce881b0da603549d8854100c60ffc25c892481ab21b4433866b07e60fb4081810901a9035e433886d0cde0fc41f9826901ea2aa44348cf3070618240ee866b07da06646858103004603560aa8b0481a74d1c433886d0cde0fc41f9826901ea2aa40688875126e22b44348cf3070618240ee86650cba034c1ff840b037e018c28081971a82122c0ab8dd308be359c2fb93ce81a71a249a3886710da19bc1f883f304d203d455480d110ea265c456886919e60e0c304886b19e22174335866508ba1ad4069806100c6302449281f709723184369938c81a70774335866507e60fb40cc810302aa158c2b5858726da04ea068c86910ce21b4679838303ba09a44358cf110ba19bc335866507e60fc4451897f01a231840698b050b4a0cf40a28143003e040c08480f519b62aa4010802317ba328406a81eb03ee302403080d718f215aa06bc2bd07fe102c0df850111c1035642e83ed07ce334a069c26910ce21ac436866f07e60fc40698aa901ea00e401d86ba81a7219c435886d19e20354671859912fe254c45c886919e618240ee826910ba0f343df83c306760ccc5ee807b120a04b40a48bc50c5219540e280d701a6342a3dfc97f10ce21b40688c6110d633c406a8ce30b320f34481886919e60e0c0ee8a2510ba0f5460b93cb022a1efc3d0807b025a2f1400383a9073e30cc1278c92982f240c0ee886910ce21b4679838310ba25fc4358cf10b320f341ea89530cd60fcc1f683e702aa241460b800d19a70c3c63cc7630f85305e1f983ed0cd60554066886710da2894022800710ce21ac4368cf10b3221a4679860903ba09a442e866f0cba305c5e2862907521954619850109fa249466993c3017e11bc22484ee982f21b4433865d07e604b403d839b0746324c61980bb02f124161f983ed0cd6055400f886710d621b4678859912a6225c4348cf30c120774512885d007e00cc65085050caa4d4c06d862919d202745e2817b26990f364368867144a19ac1f983ed079a0b0415e82bb17ba30246198247120a05540198006920b219c435886d19e221749e587c281ab219c43680d118c225fc481886919e60e0c0ee886b19e221740978131178a01ec19983a507aa03549e58119273e336a06ac86710da21ac33583f307da055406a8905155200e435d490590da219c51282c1057a0aec5ee8c09186600cc123800681ab21b4433803b007e2aa41608bdc81a3240c45c88a310d2219c4368cf307060774134886b19e2217433783f307e20cdc3bc8b05120a19142cc8ce3025e04c45e2807b074a0f540e2809d01e22aa406a886d10ce0f1406881c5025e2f1206ac86710da21ac67889050b4232842cc8ce30c8a228c3bc8b05066e240c45c886919e60e0c0ee826910ba04bc0988bc500f60e941ea81c5058203545ee803f1a152416433886d10d633c419b886919e61d9c4bf885d0f851de619b81dd0b4a041c0a1426990d2219c4368cf310d633c402f93c9160a077c2d2833d04d231849ed866507e60f9c3bc890503611de6433886d18f228943bc490590ce21b463c8a2526751de6003886910ce21b4679886b19e209a4630876700ee01e46048701037e04449e24269a7aa21b443583ed07ce09a49a38c17060d0ade0ef877884d3219c43693dd178a4f544358cf127922c1419e85a503be21a4679885d07da09a408193e3260630241c08143026a22941098877186624141d482b707a94f8e9f18268a7cb0e0c9e053e382221d8c0818c7910ce21ac4368cf127922c1419e85a503be21a46798a250286001c451807910ea2d6c09286090706157c9e0426990ce21b49ee93c907da0f9c18281eb03ee30241348134a64b21ac433932491b721ac434854d0eb21e22134c86910ce21b4679838127ba2f149ea886b19e24f24582833d03be017c42e821318660ea415b83d5120621d446d8268a7c3260c4524c7990ce21b49e48b0507da0f9c0098011002a31e434293df860a236263cc86910ce21b4679886b19e219ac33283ed07ce31e29eed39910da219c4348cf3144a21ac67883ed07ce001c0098011002a0c1463087671a0a1a1446c53bba7763a529edcb5b0c12041c9d88beb02854f6648283d4a7330fcc0259398a7ab21b44338a2527aa31ca9ebc35d19254f56433886d27922c144348cf310d633c4335866507e20fb41f380130022002400a82430d6a1a1463cc56b061e336c63c8c60a7a71f64674532d8d0e1aca64ec86d10ce4cb243dc1df130e21ec64e53d199b6047c63053cf8b9a33a29e6c6890d654f2e434886710da33cc4358cf10eca1d9c66d811918c14f269e3886d10ce289463948f5934a23d29e3c66b07e60fb4008800902a94f1636d8ecaa78721b4433866f0cca0fcc1f883e7096211c402b805b08de33a407881b3269a334c5548b5b178a02840ae8d6ea78321743378665115a265c9d8881b00be1b4c25c53bf930e4ef64ac88a6a777349c21e8e74a773015c00353b790da219c158872ca76b1afc39553b386521eda9d8c38303314e363b3938ca75f0cdc3e153ad90da21ac10d86baa75721b443588690d161e2433d86fca7531a0c35953a3914a260c4aa487990f2226a9a5c9a5116d05ee0bd80069a07) (ReplayFast.packedGroup 6 0x57464841218cca0f9c1f981b301a221b44348867037e044423d86fb178a251436a8b0502412f16068886910ce2d7c5ac8b430fb21b547684b5b944a035433283e707e606cc433866f16b61b1436884b5037e04445e282f51bce25147688ea30b9a2d625e2cb5b0d8a21ac43486750f160f9c13483f907e20a2c0ff800696b709a41fc825b15521a02582cced02c6325a554c3f107ce1a4c345828a944b21a443387570d9e1ffa06ac2690cde199432e85f70bea1b443ac825b144a2aa434880d49553199432e85f70da217d43ac8a7587f21a02512c3f925ba23824cbc3f910d621a4337866509ba11dc23e86750cf61b0c21a8789081612e245fc3f90eb249fa134c05504d1228e4348867114521f643e88be84df21b4434899684d30164137805d04d1265e34586fc84d319bc1f883f301e219941f381b310ce249425a81bf02220bd44a28d5904d229424a2cde71ab2062c6db492590da21a434586c50df9240e4cb887512d61d0a479d2e50e8509be02c83f3269a19bc1f883e70cba0174123824b193a13cc481826f05161a2c479490582c6056c5df426f8cde199413d936d096a06fc1379325197509be33283e707e606cc068886910ce1b54090826f16be056c64b48f387f221b443586b511e610d2481c05d0cba19bc1238c9d09e60fe421a821511e7111c33786650962044447081fb03ee2362470c3f107ce32c414547bf90da219c395454184d229440338a7484d3018c0328b2a81a30f9c134866507e6219c43680d116b606d42a0800b0f7d228e36088028a83228c13488e10a82357a470c86710da03445ad83e704d219941f981b502361efe0d98a2526e1046e4358869023604743c645418a82219c436866f07e20fcc13480f51552228c33283e701a22d6c0d981b5144a19ac69380cf1b26014c3df8b05004632844708019096212e422e86c309ba11f40b880c491c3219c43683f304d219941f380d116b606cc0298a25000d1efe134886710da03445ad83e70cca0fcc0da8a250f7d1506433886d0cde0fc41f9826901ea2aa4451866507ce03445ad81b3036a28940888d271abe033c6c9854100a62f740108b050f7f043c003454187ce09a433283f310ce21b40688b5b036a04444518d5f0a821efc65048a387ce09a433283f310ce21b40688b5b036a21a4679886b19e21d943b393d08f7f219c436866f07e20fcc13480f5155219941f380d116b606cc0da8a251a4e008c0678b051b26043c9b0454190ce21b433783f107e609a407a8aa90a820f9c33280d116b606d4088886919e621ac678833318c21d9c6938d5f019e364c3df86a926b11efe332826907ce0fcc433886d01a22d6c0d98053036a28941f892d1051515060df826910da21a44338c090e020bd495d448f8e020bd46ac433387e20f9c0fb86a926b20a2a090cddf090a34e206bc0a11b15035634584b881a714942b140d190d2219c4368cf3070618240ee8a2510d633c442e83ed07ce034443a88ad132e034c06a86d3271a206c40c8c610ec61d941878cdb020604840ca815701ae302400387d310d2219c4368cf30cca197402e824b0665035e434886710da33cc30481dd01a221d445683ed01a621744358cf1132e0354369938d18c20f9c1c1881b0ec60c3c08193b10eca336c0908269144a19bc1f983f100c2150206ac48f01a221d4456826910da219c512866f0cca12e425a87bf00ba4b3406a80d719b6102c65047bf90ce21b413483e707e2034c1458c090cca19bc24784b5144a0fcc030805d15524b3407a448f81a609a4436886707e20f9c0df848f0516302417a80671ab1123e0df80d301a221d44cb88ad10d2219c4368cf3070618240ee8269144a21ac678885d0cde0fcc1f883ed07ce1b4c658938d103631843b2830f19b6040c09087be81a7123c34780d326b10cce64985f727a5034e436886710d233cc4358cf10706034443a89970c12217424786d310361d9466d833301a600341348a2508164f0c003448f81a6219c4368269144a19bc332848f096a0174966448f90da219c4348cf310d633c41f683e7091e1d8c3b38c611146040c18448a390ce21b44348cf301a6034443a81bf001a22b430481dd04d2289433783f307e21efe3df93b0891f034c0688875037e00344cb88ad10d2219c4368cf3070618241348a2510ba19bc1f983f1102e123c3dfc0630a8323cc554448f8fa621a4433886d19e60e0c30481dd04d20f9c1ef819702ae0dc49eb8d44879b1a54210433381a608f45fd40d381a221d4456886910ce21b4679860903ba09a44358cf10cde0fcc1f880f515520ccc3b1876718c20f349d88061181207dc5fd886710da034443a80d501a6336a1e6c86d10ce035466d866f07e20fcc13480f5155224dc456886919e61824335866507da040c1e681550ad62c141ff840b037e018c2808541091d0cce436886701a221d406a8cdb132e22b44348cf30706182442e881710361b4c19980d30799150617a8d0b03ee00845ee43cd90ce21b41f983ed0cd6040c0aa8b05020e318433783f104d203d45548ca117f6035c0fb806118110cce3e9886710da19bc1f883f304d203d4554886919e60e0c30481dd0cca19749d8819500c6055c49284b908163284199855f0a9e17d475d85cb19d10cce433886d0cde0fc41f9826901ea2aa433583ed02aa)))) (q (q (ReplayFast.packedGroup 6 0x25bc343897115d64e2a3bcc66f0cba0fc41ef8778828b21a4433886b19ea328c2d080d10a06007c513886d10ba04fc0ef833d028a229c4548959121a261c49487c308820ffc35d823d15522bae088886910ce21ac67a866b0cca0fb41f3830f0ad6318c3b48cde9553002c02180070cde0fc41f9804f01e12a7e3699390950735cc4348867144e001c9848c0b1b1609940278d30926f040c491c56b19bd1de627a82b50c0b21a44338cd501a230dc389886910ce33544368c370e62028c6c845c392e617064ac889c8b2f0b1428380d889172564453833383be0512088c1110ec621a4433886b19ea21741f9866507ce0ccc00f848b036a2d7c0ee85c1160e0cf42d285968b830ccc34289228917122c4348867144e31ca245c333003e1a14088876310d2219c4358cf5144e0344436885d07e619941f3800f001223640da8b5f03ba122c65186bb0a061684019802f160e2aac19e82c50f8626044c1889912da03749c880610da62a0c605448b90d2219c1f381110cca0fcc00481b516be0774006801f0ec621ac67a80d110ba0fc401a8031160e2aac19e85a5058a141c3e18981130622644b680dd27220184369828b18150cce34281110ec621a4433886b19ea21741f9866f0cd60fb41f38155160e31c4512833311b2117406a848b00260c12245c86710d22c1c51383f30cd619941f3933b03622d7c0848cdf0ac6161c0039399026d0cce434886710d633d41f983ed022219ac0aa8b070b4a0cf43b1885d0f86261c4ac88a703be05146388981130625544bf8999126e289c337866507e20f9c1ff8605153e2aa42058cc7091606d407a8b5f15561de4010806318c62f7c199848e8917034427f886910ce289c42e83f30cca19741f3805f267606c45af86070caa122c22f85f319da17042e18de2955321a44338a2718e22a7c42e876307e60fb4088866b02aa2c1c4358cf5144a1a1433283e719be108c0848b5f036a01e45954a9f881e10445c4490390d6219c3da48b780ea001a44bc4870972331a43ac33b067a2f7c01f8b068b2f1f0c4c38959114e0512210c86910ce07be5138006822321a44338a270cde19940888aa903de19d433b86910d16240c9d084ae83df2aa40f7800b16b210843ac92a6884307bc54f8b430cd619741f683df08421d549bc442190d2219c5138aa90222108443a811b00be040c43586650cba22dc67b8051273201d45af85f317922aac44b8cec884307bc005886910ce289c2af8457084107be5548b4310ce21a40888103144e0344436886b10ba19ac332865d07e20fb40f783ff0c0a157c00c8cdf27561e245ac87570eaa1ad42c9824319ca2bac5ad8ced0a3e34042cb873724ee3ada5adc5f108e2001a554cb5b022219bc3328aa90abe12c402e8b5c95532d6c554886b10d2219c1f9866f0cca19741f883e707be1e243ac8bdd00ba016402a824b048e17cc0d980f103ae241461b8aab1792027c6b74bdd96b62d7606a8b5c978b002c0034115822a001a5aec86910ce289c0038019001607ba5adc11110d2219c5138011272d22de3c592bd0f1122ce3aa88ad8d0a1a0244dc6d10d0122560f080a10c56036444a889b134a25c445b88b103860f040c8489781a2141c16281e110d2219c42e866f0cba17fc0ae81931bbe22cc4568959133225cc44b874101b21c1c261809d09e633525a1c0d5009e2d0a5acc693259d2d0e1fc93a501a909a633d878a823701349d240d587f209a408d80d5022221d446dc019000d035608d80d504d20fe4436886910ce19bc33283f307e20f9c0da8b43037e1c04247854101e203d40e3800710ce1504007802d11b62d3e2c3813696872cac43a448f90da21a424781be965721ac43483ed07ce001c20a801b060a1e32528c3f9001e112420f48db85ea3acc6db88670cd619942b18e6b0a6a2d3c0338c0290eb19bc33284b109721b0c13746058d22236a08dc0d502ae09a43b183f90cde0fcc1f883e70c0a040c0888007002e046c0058019051603d43698a5110e928960ef833d0b4a050c9df87c290eb21d45124a5190d621a408b81150f1921d6068886b10d2219c42e81df14a22c1467a887515552946068886b10ce21745ae8a5110eb0cf443a9390960b18241c1881b032a290e4cf887792b222ca43ac1df10d621a4433896b12da21d443b88a5028619242d28cf527ca2d72512c0d110d2219c42e8a4315922c1c0f08507058a18241c1874325c64f024a2c1011d7d23863aa86808c0b2aa413483f90c0a001c0ffc1ff00362362302caa911c20fe4435886907da0f9c182878d11b2105400340d587ce0f7c06a860506e1249620a84b88c0b03541fc8757124a1812481c66f0cca09bc3408691097118163ab87d30ec60fe4088812101a206fc27f866507ce0fcc0d9886d10d2219c42e870105ea25145af8b2b0c0a205415f8902924b19bc3328121124a12d425c86d1132f1a4434041219552093434040d58cca0f9c1f981b304d20fe44338a2501aa2d6c33b867b04b6097412f812108fe265c4828bc504f62c12482c90516b22d0c0b48b22932f0fe4337866507e64d340608997086a12c42078006978b21b44358dcd0d6a1acc10d843b088e31ac6eb4b0587f209a451280d516b619dc33d812104ba096c337866507e20f9c1ef84b505164bb44cb84db268e0ad2482c905172e) (q (ReplayFast.packedGroup 6 0x21a44338a27086e044433586650b0e1de42b0800b029204949c28006828b21a44338ca300e204444358a2710da0fcc337866b0cca0fc400f80f31556033c0a284370d66161c343856119be07dc6a58d5f0a6635520fbc86910ce289c6a840d78586181409f887500e20444434886710d633d4436843b268e1a2422386b50436035c6c98d790056221c4808919080a101c23f87690a66318c6c281f70b0e1fec17a87011975035e436868910d601c435a84470876181409f886910ce289c06b8017000e21d433783f107e611040798aab03d6033c027821b022221a4433886b19ea0fb41ef8d4b1abe00ac443890112321014203847f0ed2123c9858c628c0b21a443388750cde0fc41f9844101e62aac583802117be08a443388690cde0fc41f9844101e62aac0f080d7020621ac67a85a5067a050c45289831132229c4ac897310ea008c6518a27002e001c0688507058a01c442e865d07be111c3a18741043e1c1c2cb82b5186e181414784f300a2350243ac44100e24d1c43a8447058521d63bc85870ef234643fd869f1a551fee3ae89028ef334740888d2710d2219c33586651a4215842998cde89ff1b1434792b8843f017c4348867144e19bc33286d3043e12e45af8063198d11060388451058721b443593cc81af01c4434886710d621b41f9866f07e2035c55580f308a24f3206bc07101ae114406b800d019a08f402240d780e20444434886710d633d4335866507da0f9c06b805f0026051465182c31b82111c2b58cdf0ed20c24631433b8eba4a3a161c86910ce017c0a28ca307e60fb43358155160e01c4088866506762d7c0848cdf088e15aa0a2c86710d20fcc1f6866b02aa2c1c088886b19ea034401184411a4e22a468840d790ce21a41f983ed0cd6055458381eb022219941f381b505862d7c084810719be318c2b5869501ae018460581f71181035e1ff886910ce21ac67a80d107da0f7c68584410042328c5ef840b2616123a038c77909fe0fc41ef886710d219bc1f9807101e62aac32e84f50c0a335406b8687028a289c4368007048e016412981d70dfa2f240508a828ef313fc93b80d707e201c4343886d10d60fb412186b489ff051443388690cde0fc41f9807101e62aac513886d0cba4d1c3bc86cb0e564e3c27740d781ae19bc038886d10d619ac22e93cd09fd051606b8071028a006400b84ff8cde21a44338665142a1a0c25c8cc1198d051606b886710d219bc1f883f300e203cc555866b0cca0fb41f38155036a2c1c5af887500360514161cd351a22033c6b540d780e221a44338a2707e619741ef80d71792075c9cc933b274a13fa06bc86910ce289c161801127360b0c081886910ce035c5af805f01a219bc1f883f300e203cc5558507058a21b4332865d09de335405088951b02055c0ae815b19da325c2fb8d7f097a1fec3958d9090ff126c0288092858721a443380d716be017c33783f107e601c40798aab10d633d4068866b07da055458384ff10ea0ffc2208ca310fe00845ef82c31ad636bc49186a11b7649dc6cf487f80e2219c434866f07e20fcc0798aab01ae2d7c43a866b01a221ac67a805f07da055458383ff0882328c34384ff10da344416186b48883169428382c503c2008c06e8441113e2434494487590ce21a41f983ed0cd6055458381110cde199422e856b1946337c01181091a2113fe088886910ce19bc33580150026117457593bb1945035e088886910ce289c335866510ea2f2406b8007002a004427f4875822221a44338a2707e619ac332865d07be075c9cc933b274a005427fc08b011215ac49b8c0a81af219c434866f07e20fcc03880f315560344436865d00a201dc03c84ef18161c046638cd50db2035a19dc86910ce289c1f9866507ce040c43f42c382060444434886707da0f9c5af8109020e337c631840b061e07dc04d421f87e619941f3936e828b0444434886707e619941f683e7020606d41878b5f020e318a038c86910ce21ac67a814510ea0514161845709fe219c43480711556078400f821f12b2227406d80dd112e25d448688d712de25c44c288a710d633d442e833b17be00fc11e8b070b4a051c3e1810315d5225e02f80d110d2219c42e866f0cca1d043a189230da6225c72e433b8436017c436886b10d2219c337866507e20f9c11081eb0d6a1a0c25c828b198e0194605421f90ce21a40388aab028a115c27f82c3003e21ac67a80d110ba23544b987410e0e1de4106823317be0cec10f4071828a115c00f886910ce21ac67a8a2707e619bc1f8803101e200f401d8bdf160e0cec45b8071126e2cd4605493790ce21a4663811101a221b412f86d90e023b2c7358d03115236da038c86710d222dc663886b19ea169402f8111144e19ac332856b0206001c038807316be302c303837f056d22de4348867144e22da325c1090c060ada27fc01f022221a4433886b19ea03441f9866f0cd619941f8864f0c96141c27f8aab198e03c401e803b010e021402f8bdf160e302c5af833b06fe0adc084893685870344434886705860b145ef803d1555248e43488670cde197438384c509ea3352454c11110d2219c335866507fe14ec491414590ce21a40a28b07029221ac67a8ca30b420344281811110da21741f683e70d7608cc11e8039061e2aac63182c5066e1de438387410d66) (ReplayFast.packedGroup 6 0x285461b8699142a1a7476b48e3934a238a633c2130d692fee24d828a944f2fec5134c379d261a5c74c4bfb8d322fea619c0550546032a220c055088130b61948c1498570fec23e817d019514be1fe852e92671f8c978893298531b14140825a982f01641518936982b0a8c10c4c13826a1ec409b447186de21a4433847098173a7c604c1011c912fee50a896e97e7071c9b44be380124cea50acbe325162fcc93b8a1497e71a845134bf18a66101a5f1d27717c61a8434f8e9897c738e434e8e2887e70fcc33783f101e600240784be18bd611f25efc76518512f7643488670bd21ff24c8c96713212f6e0038117026d2e260808e5896bf17bc3fe4b5d8202387a5adc3f30cd60fb40068155026d2d0e41a880b00e12cae019813a924701fc1454917922e4e546f149178b96171c6ef407b9246245c03d4b078b96324203dc86900f6248c3eb8c7495d7091437e49258cde19944924aa9906a1f8a54fc6d5037d2a3e23f86fa950717342344a279c8a04047444a15a74e387a4c0c1011d6d25be75b894b8202394a3d1c1c702791e8672d81011d811e6e43588670f461e843cd879918251e86433886b0f4601ec3d08c2c926f071c06549299c5e0c5c726492390d201ec63287d518cd245e3ed87d900e1240e43481bf19061f5464048d797c61c3c5f048d59ace121476848b78e321c4c06848a98142028c5b848a7997232dc36b8bf4914b06fc4368869194e1c3c5f986d71951228664d8bf10dae326244fcb99151d1e060ee81090672051a3bac7750f021a0244ec11d072606d244cc2d101e1225e319885a912b18e42c947a3982a1e8c615487582a604a2438c51b05b203ca3fdc397105d1de6284932e8e83002400581ae8c3f144430686728c0b21943a045c38a3203c2247c7850c2a20b223bc86906961df43e841b583ca06d2236c38310311086007868717b51046346841e85eb1a34211421f83ba0ddc0b1819483df005c9a0411583ba0dfc030819882230bb41799054821f1d641fe85510a59036e19e85a50caa4e8c0a140d780a211da038c3e707da199433583f310ce21a4513811100e2104402a80d7021e15ac0f780db19be06d45af810d18c611b4187410f90ce21a403880d700aa289c5e240db80e2035c02a8411022221a44338a271b82001c0068aea81af1044088886910ce21ac67a83f30cde19ac33283f107ce07bc07a8aab03c2043c583833d0b4a036c4c188a50286040c2b581b501ad043e337866b082201c4433886907e20fcc0f780f515560154088886b19ea289c068885d0cca0fb40aa811518c6001c19b810f022e2d7c66f859d0ed2357c3e180631302331c4c184b912da2a7a06dc86710d219bc1f883f303de03d4555841101a2141c16281e100e2027442e8665113225b406d8597272200843698bdf0972331c210891703f2087a0f7c86710d20bd4038804b03dd0bd620880090026004417a44718eb61ffa210c86710d2331c6058065091d1046038841100aa1082208c11110d2219c4358cf507e619bc335866507e20fb41f3800f002a006c00c81b501ea0c3c0aa8b5f1556318c58381071b8234443b4802319be104465144418546097206bccdf02122d7a038c07101ae07de436886b028b111c99640d780e221a443383f30cde0fc406b8aab01e6007c22881f681af051406b8cfb01a22174238860508822a0c02f86d30b2e170c9c846058a62035c0a28d731af204446c98aeb10d2219c0058011022e04746868d31160e2d7c011802100c215c6634840688e304440a28d9301ae21a4433886b19ea0fb41f38cdf0ed20c1c631444190d2219c2208bc9144e001c0a28d3110d2219c1f9866f0cca0f9c02c81b31ade2d7c0ae806319da331c23884b0888321a44338a2707e619741ef937103ad051606b807110d2219c513886b07e619bc32e83f107be0514228844701e62aac17a84410ae2075c097812d18fa1eec6918d2b019e046c6b1457181ae01c40a28451088e0bd41f983ed10ce21a433783f101e62aac513866507be2f2404f80a1186e33542b88243056a230426d8683095e331c6a88cc08ae321a44338bc9028a01c433783f107e611440798aab014233542188ce50c5221ac67a859901ae111c17a83ed0cd6110409e809f186e040c068850703c20444513885d0cca0f9c109830717be230463186770d0615c408b81130ac2001c9848b5f0a5e302c1bd847300c24d442578607198d15c606b8071028a114422382f507e6219c434866f07e203cc555811110d633d45138cdf0a561da43bc8e15019e07b46af88711815110606b83ed00e20514223857102220f9c332866b0ac20c1c220457190d2219c4358cf5160e169419e80d700e20514228844705ea040c068866f07e20fcc0798aab0a0e0b140f0842510ba19741ef851d0b0e4d8c0a18ce5026e228445381d7134a25644a589730ae21d0430f870719da17ac279444190ce21a463180d700e20514228844705ea19bc1f883f301e62aac088886b19ea337c3b48d27019e357c008812885eb0444434886707e619ac33283ed07ce0c3c0aa8aeb0ad6318c5838dc10216337a161c2ed18c505160a281f781a221a44338ca30a0621ac67a85a100e2109421f892712b2261c06b811110da21741f683e70d661a1c0fb830f15d64ebc63141f790d621b403886b30d0e))) (q (ReplayFast.packedGroup 6 0x31b29fdc00101e203bc16a8046a7f306bc0d9838f025116b633086590b6616b460e53f78c2e0e240d953f58c1617da05dd3ed018202ec23c53f381824fb29f8c01b083d4fbe1668752a7db0eec0eb53eb807e0d340aa52ed8ebe4bb29f4c43b0d6d4f9e33c8006a7cb12f423253e3912224d29eec5ed25014f6e3448680a7af17b496653d5a2e203f485a53d381f2410a979c48125e54f461fe933aa79f0ff49b053cd871a0b1c1fa53cba11a03e48f953c9a0e64c5e07c91d89bc7201c3ff860f262d35566aa8d5307e924f66f18de107e9132e265893d0c094bd636382af25e94f162c98136a78704049e0c0fb20a94efe07d9052a77714cc82653b1890a12047c253af802e4d629d5c2d30ea54e9e07c9068a7474c643e153a182023fd29cfc0fd1f394e6625f8464a72b03f486e53918a1a10d29c6d0b7271703f48b942f985f24aba9c2c51511314de6080917ca6df004c94353698a764a129acc10126ab03ec81f53538d1208f422886b6a6a308a410a534d865604d29a0c5312509391622b8e44a67b161c9b184370a164cf2351c6a30e5d4ad695a90a2a67b10dc966844f0ba5026e04d8001012d4cce3af852d0a5615cc2e953318b0e377a997c8050ffe0ee444b532d900e1ff41c58830a637084c35d5317872220c2989c3450fa14c2e2699303889610d297ec43b043631aa97bd12f01f240d2979c4670b7614b42988408a5e3161c96652ed8bda14b26bfc4811afe119425d93629aff24ac4878d7f25cb161c21b4cfba6ee4a6c2028cfb08c94b8e3af852c8bbf1a7434f91948ba7174c2ef8672a5bf005420f52cf900a20c41eb885aa59b1d7c29740e181c2024295dc2310429427e080909ea57308c418e8216a56b03f489752b18a261d4a953c50d0ea54a8e3638ce4853b0a741168214a53b06040f281a10ce54a663ab88aca51f1aa410b528b8202477293fc457194149c607f919982024322818c40500da3a6644889189d2710e421b84bb087633ca744c4430869200e22384349003200c33d88009cbb08740f84e45801e3282717c69d0d2e466247fc1c1117b22f447f4e2981f63d5a6efc447086d375e34380151942107c2d386130ce5374e2d587d09b9b04047c14daf820245c26cfc3f70d0e1a026c9c1491b23002c0234d8b8d561cb26c2c10123a1360607d905c9aff10ec6344d7983ce078c09b4d6f820247226b5c0531a97071c0614d4186ce35025f0c69517c1351628a80f29a830db41fa4d3985fa082a69ac7e50d0134c6424872a92ff25fc9c188169a47088c10a44a98952108a68ec4851a33033c0364d1181f640c2686c101225d342e02692b09a070ac410a4d01872a20c267dc43b097610d267bc757103e201267ac48119e74a742324cf1922625543704ced809a0054674c3f7000d33961fb8757132d338e34a842298570fe44cc4be18036082a5adc75725b92c16026819b030928961fc933a934b1214232499980264cea4c6c19b002204aa4c1c55f0d2233124bdc1dd26a125de0ee931692e3016c61540db83be036a4b3c01716b5192e2cf864a92bf0774582495980b62f823c0c59f0f0121d60058874929f218c51241ff8d2607fa236c86108d924fe431938c921b0d1c97e47c390c61f0a3e0c8630f81065e0ee8196832b07740ca419183ba06420c9c1dd032506660ee8198907f217c41f484190be210206ec1e101b903660f080d88e77219439d474390ca1d0a0a3c1df028d050e0ef8142902f218440b481b90c2206a40ac8611029206643088188e7f219439f48b5921a22d2493c959127d24064ac8926917b256445e48ef920223ba448c9011121221e4808886911f253c4474885929e221249cc9711271251e4c1894691f7266447d494d934a25324adc96712ed25564bd895e911b25ec4464883931a220a32ac95b0ca9254e4aa86549213254c32a43d592120f52483c90707a9337e1fb92988383076c0e041c383b6070a0e2c1db03891d060f28740913b022444e47798c621de244bc867112d123e434848e8ff721a43fd489983d222622e1c1e90b8521fe00a887e879b006c1e6441187ee104206bc3fb01ad0bd61fb82f496b3005c5ac459783c2165a10fc5ff043d336e4329390998b0fdc6624a0587ee281266ac3f72661334e2d7933c82f3078c0bc4cc1868e4d52658c5112665328e00992de99430fdc9894c9b90d24bda64cc3472605325e00b92f281eb07a407a40ef83d203ba076c1e901d903ce0f480f2836307940d8441f87ee107a078c1e901e106be0f281ae835b07940d641b383ca06ca23cc3fb08f11d4e4368752883b0fdc20e442387ee108a295c3fd0a5514a61fe852899272194938441b87ee106a21bc3f9086d10d61fc84348a5b0ff4296447587f611d223ec3fb08f905560f3815499231d64951447b87f611ea63ec6c3256920c6434883090b7219c42d47d190d61f420ebc1e303ad2166433885890af219c42b485590ce2152429c86710a520be434882e905b21a4416482b90d220aa414c869105130a60278c2890e307a4438442187ee108263cc05d25d9234e4c188d292170f5432a931b121531d6080911a98e30f54486890a944f071c062493789d210e227bc053126d13c627b865b09e12856513928b142931a62408404986f21a476d8e131d8a39c47698dbb101614ec1798c56942b) (q (ReplayFast.packedGroup 6 0x107a9aec00d26b94ea675784811cf94df6455934b038121f643e8654a6bb089c1034121a61e0482994c2f303e50486090886d10d219bc33286c50d061bf437d8da3850212c26b9c677187531f66d18e751ae6399c29b8da888e3285419d86650cba17c423885f2985f199432e85250be12f76345868096030dbc61448cb8d7e1a02090ca1518fa04846178c7d0d8637ac0908e7106761a5c73d48c18ebe2f72451c5870a5d13fe9be840484d310e42938c78824321b4435812108764ea2090c6c310da21a4994868310da21ac1f883ed024213fc46086b308a2090a090c1210d8621a443686fb08fe097c6f583fb0d021d7c3ad88c1268e086c3d088a30d2e17bc465412184be1b0c434886d0df612841348deb02420fec27f86811602137421a843918f2149c4b74b0188fe2c047098405123221cc9ae4deb90da219c26d872a960321b443583f107be1c1c34b82b50d6611fc43588671182086c10987a106761eec2b6843118f216ec2028919122a21cc4a181f10a46382a3d0cc6b1c2d048663e86c310da21ac43481210f4239d427f868311821bec37e86b3043611fc12f843b27bd251612f81f08f7f1a6c71b47a1942a1b0c3d0886910da1a2c37d84a101aa251441a87be92df0fec33786650cba0fc402b847d0bea4d840e38c1101891efe36187bf282a50447294945a82a1d5472c875912891e86361886910da1a2c37d84a1282a1d543ac87d3142a136c137c0d51bd625ba090c6c307f621b44348b010d1609bc37d84a1024250543ac87a0a82b1b0c34583fb0d01048643488670eae04843ff4b018d863b84a0a8edd0eb62f7458054158d8621b443386971da61cac26d869d1d29504e23f8404914709a4436886910ce1ff4451867715d5148e299852284d309a450a83f9281f1b1497f54058d8a0a040278258984f1c2461354018d364d1c71d53878d1e1a02994c6830df932161fc873c982300c407a479ba7062422237c05302fe01f4061426988de09a438bc7170e1a0342134ca1503ee2854134846f0f3630d46088e7a986b0cec6174c11906a39f43af8c2e97bf0404720479b942a1e6c10a826910da21a433b867b0dfa21ac4338071186a2f7c73a828101a92f7e3b18767193230423cdc269142a21ac433866b0cca1e6c0388c35190a0cec3aa8bdf261f07dc50a4c8584d228549c3879b04d228540fb8c8497bf39d42b08bde990b388c1f683df06563214720479b8f361d6c237869b0d2e38e248bc05906de09723d8c69b1c711e6e134846f142a0fb41ef879b26da1ec4195833b087210dc9948917185f4c3c72049178cee21a4436867b0df628541fc94050cde199432e83e707be126420784f30be24d841b8891718321f5c61753298d3638ea3cdc269142a1e6c2c8858726524e5e0fb8e7c8f372854134886b10ce1e6c3dd938783ee39ea994c46f1bd74e045c4c8351711368e6b98ebb0a6a37026b9c5330a7636d269ec5910871345e2c884368807085419542698cee21a4436867b0df637ac25082690dfa097c23f8a1507f250049c3840304f6017499487b1086e086c21d8037080a244c48c888d10e607c469e8d731a32345a3d8c7b10b0e1d82201d4010eb64e5c10c866507fe19ac134875f0ac219dc434886d0cf61bec37e8a151bd6128464c821b04be11fc1f3827b00ba09741b781b3080610ec21b8131024e368c965ce5501f237026d1c3f107da0f9c1ef92cb0a6603ec6cd940f1b454b2e72680f91b69100e9ef840325954f7e6358e14880714cc201891910e607c40808dfaa72f21b443486770cf61bf450a83ed07be0cac13d9328a70f015c26e80c7270e10d2994c86d10d60fc41f6932908a21aca9c0cebf106a3b026f5c3ff10da21a433b867b0dfa1bec50a83f90cde19946f5426987fe21b443486770cf61bf437d8a1507f219bc33282691bd712c46e2c08d272d09a633b886910da19ec37d84a107fe13fc02e826913030fb41f393de84d328543ab867b10da21a433b875508de1bec23f83f910d6001c0058dc5042a086c359843b080a246443982691302386a6e2c3f107da090ca004dbb9b8e20d46e249819c2e20d406a446fa80a285433b886910da19ec37d86fd27023a9c63e8e7108de083472983f907da0f7c4c0832b02023adc07e8deb0b0e17ac02d80f90276001c29481171b7511be719846f0429260619d898088df394c2378ed328231d644c0446f843611fc1fc81011d6e4d8c2c3846b08de14a4003853103f2384ca07c2ed175550362c887baa7035014337845f0cba4e042798a151ca64d8c4c0540ba81a3b5a9c0c45f28164e02a06c69f1c65502e50a886d10d219dc33d86fd0df60fe4a05940d00964e4aa06ca1508be21b443486770cf61bec33786651bbe12c2a05ca1510da19dca04c86b08621aca9c0ca1510da21a433b867b0dfa1bec21a84392812086410a940b007a4e02a05c1330191502650a843510da21a433b867b0dfa1bec337866507e20fb446081f708a212c4143824291af21b443388d69803089c10a4bff8e1e3082134c86d10d621a40f881f304be0b9413486fc97cf1ff476d48d797fe235c5f34bff916e21b44338bff0e223002a03c6c300a2128423c4c7d8d1a31f2a02c86d10ce1afc39654038d8611e2a00c68311814ffe0df87d508cd4ff6394885a874f0eac1d38ba90266) (ReplayFast.packedGroup 6 0x199409081f7095e02ec436886b0d661ad44ba8ea708323a8c43386970e2e3aac3db87b5042610c46128715184d25d693b8418922f014c51349038d9e245a20cca151c56302c19d8418914f1644195486f90d6219ca06440d991e056c5ab437980b2061a05dc379017619dc4538eab187602ec1bc867510da219c206872b0cde197443784ee914f103493b80bb06f21a7c715486fa76e3a043508e2a88331a7c755437986f21064009886e8833103493b8a1506f2219c33a886d0e5619dc43583f107da0f7c4378009278e090c61d832b083204ea437c379009e4f9a41bc12127523b42238c869037e32e43eb890286f319d4433867706f221a43ff836f0cca219c43486770cea1ff405d865d0be621b4206872d0e560fb41ef9277055611c40eb832b25ad0e9e4368869114d0de61bc86870ec90de609083e707e21a2414580bb0cde199425a88670cea21b4206872b097621ac43483ed07be2f5c1bc8ed11c32359c132846517f22fdc437892a86f31d8c05d81210cde199425a81bf0cea21b4433840d0e5612ec343837910161f547358463142a49dc4958e31121e1a7c2048ecd0a66506a1bcc0bb024219bc33284b5037e0f9c1f8828b0cea21b4433840d0e5a1c1c435886910ba0fb465f8bf919860afc15580f1153a078428383070c0a31344ba896d066e0de46389319074e20dc3e0859919692f5e344812110ce19d4436840d0e5612ec34386851d96385473a8d5f04ca119449592a9121e07c4202843b27591d961f883ed07ce0f7c3b28485266a12043b2c1211cd6120c6ac440d8eca1aa42064b5d842604d254fc04f01291d9605d87651d4e285434b8eab0676302493947bf88ca4a6c464476597ae1a1c05d86750cde197450a843509e601545f3825905461d943df869b1c451efe34287bf0cde02ec33281210d0e12bc24081bf0e122a7a3b2c689081a19bc05d866502421a1c2578685043621a43358ed31c2639c47198481153e1a7c93e8b5d28320cec3b285330ac232ba5f3c689081a285421a84bb17ae1a1c342821b0cf219dc33a886910ce0fc41f6825f1862090c6108ed31c2639c40f884811192231494d895508c61b842dd880b17cd30c609083e707e20a2c00493089843285405d94110d0e30c433780bb0cca04842578c21186a333a618c66f017619940908687095e12046104a9f8cde02ec33281210d0e12bc34486850cf221b443483ed07ce2a7c65f8c31257a0c3a610c1bf10da1c5c3848c2097af19dc09094231d891d963b3876517552d76435886919861b5c5fb4a9f90da21ac4348cbf197a1d9c624441780aa0962206cb5d153e01c43848a9f082e285433b886d10d621a44338cd1081a1ed420cc4310d751036434886d153e105c6688a15083221b4434840d197e1a1c434886b10da33bc03880bb1bde1aec3cc843119c1103605d81210cde19942064a9f882e285420c868916ba02ec33b812110da21ac33786650d0e12bc6b986850d7611446e080d11992333c65e8bd7194e10c465987991c2e34ac10e8a9f1c71333e05d86971bdd3326436886b10ce19ac33287b5067610c42b08ccf194e332424087651ce9370636a866f0176199409084af0e1206fa6b9ca151ae62d7405d92789ae702ec19d8c0a953f504410a44178d0e19bc05d8665024212bc20c8b5d1ae62a7c20b4953a632254a6b9c71500e12a7e3878a9e882f1c54068440d895e105c2068413194110660908b5d08322d746b98121283d32ae9bb8406986321b44358cbd0eca32aa5afc04d033602625aec677284a19dc343886d10d619bc05d8665024212bc7538ec51ce212040df86851da619d443488671dae49f43cb8e33198632f410a880b0dae3b6c5fb82450ffd02ee33a8a151bd62d746188b5f1db6048476280bb10d621a43358665284e3b5c34386851ce215847698533101601c43cb8cdc96bf19d450a8deb16ba30c45af92c298bf00449f3486f8ece21ba618cb5d017619d475b8deb14292d7605d94211bea2d74618880b285130c66fa87d301762d7403893b327012d766fa8b5d284219e434286891862202c70a82651abe017407d93a51b8130c633286850cd602ec34385610d1237d433b886d10d621a44338071106a1a6434d87170e121c546188cd919a24acc3da87b718be3a54a1684312635317e434886b10da33bc1f683e70ed20c1c62f54298d0a3aea5aed42916ba4ece05d927390d6219c33b87b70d3649ca5aed42927661a6c5ae542f92aa1b7a9d9c86b10ce19dc9d9542d8d0a38daa14cdf5284202ec3e9942928564e0441a886d10d219ac33286851dba202c3438e7b0ac214cc3848cd8a857034436a8070a8531a5c75f94290d0a3b72a14c80b0dc2258c9bb8687258239ea6fad4271bea2d7c34b8ee49beb509c05d8df50d2e3afa6fac69701fe37d2a13c677284b30ec50a5423942a30eca0f5421824202ec9b3541f8d2e3b325afc6770cea21a44338b5ea83b016c2f5847aa5571f545cb4e8d80ba096a239c05d04b902ee05d9363142902ee05d85871429106634c8e8c817719e433b852f0a5611cc00384190d0a19e433b852f08e6001c23585eb0a5619d4090866b0cca19741f883e70ad62f6c955801101760a2c12c541b86763acaa0cced706763adaa0bc28d0e59505613c8013040d5046337865d24ee0a8c27953df8032))))) (q (q (q (ReplayFast.packedGroup 6 0x2854238807b074e07dc41b43a788e201ec9878e7d114a1c5403d84711c760e9c20c8a15017621b4435886707e20fb435a86b308a2086c1218c691222233ca00869f1db63b944378c3b062219eca0b82108e2b2294238807b261e39f438a8a1507f24d1c3b48c7316c91da6238807b017621b443586b5268e086c6358e1a8e2b11c403d8a15272e1064238807b0e2a02ec436886b07e20fb41f383df0ed2386400b8dc711aa12ec232892b121e1e8420248d580f611c450a936301f63b023b4c47100f623546b38715074e0994452876918d5235638a847100f602ec00a8011002639f46e38e1b0ed22294202891910e64ca40f98ee105ca2362452c0bb10da21ac3d0c43b0d651da605d886d10d64d6a38ac47100f610640908837002a2352238c7690e2a28541fc897508e11c56090866f0cca12d400a84ae88e31da438a80150cd61994008856300260e9c20c80bb10da21a423888d918fa1e842408da91cea39041778c550daa315a3d0c86b10d232bc656936b18891c563b480bb024221b443583f107ce1c5414581f90d691c5638a876900021b3c12d8e4d06de49d238ac3a70ed2000450a83f901764c14367825b06de1fe438a927525891da61d38b670ed228541fc886d10d2219c33786650cba25d4003805500b217cc400824b049e1c5464e928309e61e8446b88a50db61b646684b67942a19bc332812103ee12ba4a8c62d075625425b2c3a700f6359c1328e1a944f14ec5d54975817622de3af930490fb1d6c9824839968e2e940ad8c808f632c245b3816316c91e8645b8be510da22dc5ff476585da317239bc0df008516f6367836f04b511c61f683e706090e9e05d807b02423b441d38eb30ebe28541fc86811c9e03f49ee8de6874f04849b2407b824228541d3807b0d2e11c476645999d9a20d465d447186764d9a1d3c07b0cde19940908a1503ee12bc05d886d10d61acc22883f107da1ad43e984190cba1da441a847104860e9c6f78765067617c44ba85c704f21c521d3c47100f619bc3328121142a07dc2578769106a1f4c32e8599074e17c419d87b08b3311c403d866f0cca048450a81f7095e1da441d88390e0e02ec436886b0d661064434885d07e20f7c2de85cd0faa32fc66187110e6e1c3c6118ca9056a0304218809d175232d40ed81c30b3221f2238c07b0cde19940908a1503ee12bc3b4883510da1f4c20c865d268e11c470b8dff067612042f88e0b0b8e1c2465b4769a85606fa38ac86d10d21c545fa8c070daa3012238ca27268e01ec3378665024228540fb84af08321da41d384811bde0cec5ef8974874f21b40df83a708e232dc1228711183d1da65eb80bb10da21ac359843b0d6a086c50a81f70fa61064332865d0be21da419d84850f4239ea5ebca270cde19940908a1503ee12bc13287690e29289e03d866f0cca048450a81f7095e21b420c88690b8e2f5c19d8975144d2f5e03d866f0cca048450a81f7095e21b44348def144f06fc3ea8709197d1da603d866f0cca048450a81f7095e02ec436886b0d6610ec35a821b0fa60fe432e85f70be2016419d80071bde39ec6b18011037e10146dd891910e607cc99482e517ae3b7238ac25f10da21a493d83a680f719bc3328121142a07dc25780bb10da21ac359843b0d6a086c22887d3083219741f883ed144e01ec12187150ed2120493b8e13283231ac28e85c704be17c41d3476990d621b405d86b507e21acc50a845107da01ec12181f70ed11c56435886d01761ad41f886b3142a11441f6807b048607dc38a8769a4ee39c238ac86b142a289c3378665024207dc257841910d212040df87150cde19940908a1503ee12bc20c8a27090206fc435886d01761ad41f886b308a20fb403d82430876086c93b8e1318d61b5c3cb8cbc80f7289c9a3807b0ed22fdc604880b0d3e38da604c66f0cca048450a81f7095e106424081bf10d621a438a4bf7942a07dc34f8e228ed301ec9a38a270cde19940908a1503ee12bc05d886d10d61acc22886b50fa61064434866b0cba2fdc73d8e750676202c2f885611cce171c65c8ce719d6335c36c8769180e330462e4bf7883228540fb80bb10da21ac35986b5043610ec3378665024212bc513807b09022fdc3378665024228540fb84af017621b443586b308a21f4c20c88690cba34ac693833b101617c469085c719712fde2408c691222244c441892f005600a49ff886d10d621a465f8cc3067a169428382c50f821814494cbcf130901ee9a38a27142a4db4992940b142a4d1c9b680bb10da21ac359845107da1f4c434866b00f61d64648878902aa22fc617813a80f728549a3936d264a19bc332812103ee12bc3e9841910d219742f8807b0b8e25d475f81bf12522f9e3ea8c6c80f728549a3936d264a19bc332812103ee12bc20c8be708e201ec2408def1c460c5c7204be78cde19940908a1503ee12bc05d886d10d61acc22886b50fa60fe420c83f107ce0f7c1b88c9d00b20aac12292d101e60e9c46c876503fa4d22513c12126ce04845138ec497af02ec64888d8944f048450a833b1d9a49dc34f8e3092eb048475984811ccd1c5e00493d08e2b1e5c6614419942a25d4753841902423a8c434866b0cca0fb41f3934703ee381473087150d2e3aac19d875b0eaa3a7c2b08e491d5e3aa4183880b05da14cc62b47158cde) (q (ReplayFast.packedGroup 6 0x31ee1b7818498db1b445838259075e31a616480ba98cf186c0da4c5d84160d1c1034c599122259262ac00d04720822624c279002650541a3820a988b033c0144c35801a089c61a4c3b85620862611cc23005130de30980d0986b081c1c682089863164409d4c2f8452085a613c05d08f112de28484f2896712dc33184b2984b18f442c4c23910e24625fdc49917f5308621e8404983f18f49fe4c0b869a04d2604c05505461b2c5a5cb4b0881301e2f492cc980b09741c38258980708cc10a4bff8d961cca5fbc51b05b203c4a02875297d716a41374be58d8a1a025efc05906de061a5ebc27f17530d9412d4b898d9613ca5a1c2151686097204bc2811852025c54f838902ee00440d84b67892e11140684b6580ba1b442398b4b842a2d0e12c83ad16830d045814b2984ba2c0c12c48938c7e13c4279850b026610da056c4c308d2224c05641798d960a945a08b29076205e412c8219042a0c745814b298d960a945a088d704ba0edc5944b418c7e19043994b2980b2075a583c6d11d192c0e167838701752a8e29d8406942b08a435c498183d2079c0068227008125d60f481e312df0a8c06149678ac22d642b1494b80220492492c0190249248e0f281e70249243637e86ff0722236630c882c91af0a9410c48d58b4e230631b80d0914b210c3da487f8bd211ea437c2d11245105e07a80ef0596105a436c7ad262521ae363929890d316243ae852a90cf4c54136485d8c720ee43d9885690771b4412e8259070e0b4414548378932500a3bbc3950df220ba033c5b906a20552032c06500c6019c538406596520194524473985b203d2339d299106119be0058009036919ae0d286658022048a0c8c3c30782064432ecbeb0285187e3bb83910d021b1c41745d388aa1ae22ccc6790d6912b62f492e288330a94a0243f589564b7a1f9c04f04b20ebc12d43f18e8a1cba1f6c60d0c2614b21f3c09901260b4407943df8d061afc25683a78e8a1bfa1c0c6c125fd0cee118831f042d01c603893cc866f01c499e430d80e2375a185c07125390bc6038933285d301c42e942bf80e23502137c0710c3d09a6038933683ff01c499c41f780e22432090c07126890356038932281a301c433940bb80e20fd2046c30d07c20c2a040c27504b101ee0388259042a086413a834107e901c603d80710d9a23041f883ed07ce0f7c040808d259224f2046c101257e0206038807b10d2219c2f7836f100101c6038833b0242285420c886f01023b14727808d0eba31ea046c1210b3102060408101142a106472980710d36387a040ca15083221bc19d80811ca639343ac875d1caa2d0c72c408180f6017450a886f0cf60fec332865d011a137463c8479086a09a42fa9361038e25bc04080c4811b01c450a841900f60174437867b07f60fc41f383df056a096412e8371017650740468006817701ec02e886f0cf60fc41ef8071142a106415a825907f604841f380f91b6a4b4408d828a80e301ec02e83fb000e01ec02e886f0cf602ec12e83df07ce28541b88259042a1064090866b0cca0fc41f692c7011a07e4a0e828b00224f1c03f83810612159463e8c370ec21e549b383ed07ce0c2419d8071259502ee50a807b00ba21bc1fd800701a2106419d81210cd619941f683e701aa1e543aa875d017600540088013278e15841848c7d186e01c475d8d05057d01c6436886b10d22174405807118ae336466e8b0310761ce419b81df0b4a1f044c48c7105e20ba46fd40bb942a07dc43780d5142a01ec02e867b01760484436886b10ce19bc33284b908f207fc63387ba83ff02ec436940881ab285403d805d10de0fec00382a30cf60484335866507ce0f7c0ff825b06e203543b085eb0b0e507421b8529081e15ac08d892481ab285403d805d07f6001c05d826f01aa0054008898081ab21bc33d83a7083203541f9894b083221bc33d83a707e62e2419d426f90de19ec1d38a1500f601741fd800708320cec009826e87e74e0475b41ff80f6017443783fb000e0fcc33d812107e20f9c046847b106e50743b083810516005c0ff4381802202241c0483790de0484332865d07e20f9c1ef81d70bea149c4b38137278e0a2a2a0c40d17790e0603d80bb10fe09e44c042bf8cd6199428e856510da219c63e8c590e1231520dfc15d1681034603d805d07f6001c0908a1508323b14437833b01a220d4766875d26cd034615183f3142a20dc12280d103ee04846ac807b00ba21bc33d88670cde199432e84b908f606fc45285f502ee1502068c07101a20484433866b0cca017c00a80111cd636dc4528eb30ac614d46018aa3057e0e04136931512d6336a41bc07b10de19ec0908e8d258e229446a80131c9e04847078eb31cd601ec1fd88670cd619941f683e7106e046c6db83050ac614d41758c5891ab04841f883e7268e0a2a046c121258e19bc332808d097120de19d81211bce0d7441b48a58242285420c8ec510de1d74a0f486f80f60fec05d889a906f04846f3833b10ce199432e8eb30bea2c1a3d0c4090ed34ddc4bc471585ca1dc2238cb4b080d106603d86c91bd50e9e03d83fb01764dd219dc07b0da228546f58edb01760fec0908ed110da21ac434866b0cca0fb41f394010d2e386c35a81f71dca086c73e833b11663b047708561060e396c29982ed18aa315c36a8baa80f7) (ReplayFast.packedGroup 6 0x7f444048e783ce078c56a83dd115622c49a588790386165c3168af715f61c8c3fb8c2491030004009801103ce078c56a81e5157222040c08af502ba234607c8dd09103079c0f28ab907d6078c1f2813701a62bcc086830515cd07f670981fd01f238fa0fec10503f90dfe34287c50d7107f600081f9002600440048881004207f41f581e507ca0dfc68d48cd84be07d2440c1fd07d6078c0f283ef03ce2344592824316ba07940f18b1103fa0fac0f483e501862cbc04f8d7506ff0c141758b3083fb0fac0f481e303ca0fbc0f38d15004204d40fe8b11164a090c10980c306fe2cba0fec1e703c6345409a802107d607a41f7810703fa2f2c5bc82430426030c606837f813e35c20fec3eb07ca0c120fcce1307d607a40f181e507ca0fbc1ee8d4915d20dfc52e8b111aa62d840fc810711a22de40fe8d3a83f307a40f1837f14ba079458881f918822e045748d5316c2084c5b68001018634bc0518e131a9234cc440891d07ba0fbc1f583e503c6079c473437f86fe2ba40f481e5119a041452448cd86fe2ba47098d4907d60f941f783dd12ce354c4748d3f03f2385c65583111a12084400688cd1c3234ea474cae91aa60dfc7098d4907d607a41f283ef07ba079c4748d091302012469d88d11c2a084c70b48e986fe386c574437f92360fac0f183e507de0f740f38d33001634246558a8106fe3584473c1371a8615b42178d4f0b0e04046aa437f9a66002c6848cab1882005c5748003000207a4542891f14f64af454886030b3e350c1ee83ef07d60f9469d82e311d2239c44192a9005207d419c837f0cbb19740cc491f8016342465581f91c26352400b81e503ce0b940938531123e308c203491f87ba0fbc1f583e51a7607a410d821503da0914538491b95d2384c6a481e903ca079c48d891f121e23ac70f8d531492310454081051a66101c298812705ca0b8c6a14e1f923a246c5748e131a920fac1f283ef07ba22046998e191a7600346848e1b820a32aa70cc90f2552101c08581f291030fac1f283ef07ba005c4408d3a9aa707a40f3821b004201246844ae983ca079c55c81f918822ba41948d529ac300040f481e3097602840628d2e9aa7079c0f18d431ac204dc0808d530b0e1a746a74a818002078c0f2835502b605fc69b4a6f87562bea468c109020e11c2440c1e503ce230c4888e1883f3384c6a483eb03d2078c1f283ef07ba079c69f81f9009234245408d33002e34ec10e8a6f16c2259c4688881042123460f281e711a223349bb92a91c33101c0f98bd58a620b940934967800207a40f1896695032f5470c81f903d2079c0248d091c26040c6208a811a920fac0f183dd026e034c57985351aa621a419540d38cda199c0694e1983ce078c56a800103ca060457a815d1a6d2f560fc81e903ce01246848d3f1c26040c6208a810cda078c3338109026e38640108bd50d42158c2c38d4e9c3319b41f581e90cce0f745488563179b16241954a8183d2079c5e68ae900422a02620c1e303ce22020fccd3f03c6079c70c8d3303f22206188813483f3086c00081e903c6079c0fc8a3515aa22044b3c28d013e030c69748819c2635241f583e507de0f744408d09001a34ec10888d1119a4ddc9548407021a07ca440c02b110208420fcc21b1c26352433683eb03c60f9433383ef07ba079c084810708e234ec0fc81fd1882259c09b85870d42353a70cc3eb07de005c00582429957007c7098d4907d607a40f283ef03ce292455c8021164a38541468e170622084c1218d3f002e07f41088d33166223440858caa9c2f079c0f181349c2b07940f18b1103d229240008e149c2700041f581e903c607941f781e70036003c00a8d091c2629245888ab900422c9409a8243042638560618e15165d384e00a80191a6604147094e15813e34ba709c0150032006c69983dd07de0fac1f28d3b03ce0c146a182eb15cd33462878cd09c1f0d1c19f8216850f004c143820a9c172fcc0bf8e058c2206d26ffc451086937ee02080470a3222626fac483206137be02380410b5214640684605858a141c3024deb87f20fec38f850d09d9379e33f86790f121e3c1c883470175375e1fe83f90b52164a0e2c09f075207126e3c3f907f6142c2774dc187ee0fec30c881d095d36ee2d785a7086d36de2fc85f70c6236d62bf84389b53195c33184f285070a1414180ba92832504203448f8722123a6b9c05709ba11e26b3c4390e5e1cc4363885c9ac71b2427184789abf0c8c10c4d59842e0ed419f80709a830d0c10b4d2b905620c432b860f10b6201a693cd27098613148eb4d27a3d212fc8ee4d21877e19040eb4d058c1e20ba677c50f01e9339e12d825d04ee09c415080ba99c708a41a2821699c309149a84cd784f2335a66ec27b0d1e1bfa66cc68910f9335e12c825b07e631a265ec6191979334616580b901e1333e13c827b0971332631987f710ad330e36883bd076611ca660c3bd183d32fe40088070eae20c2636c01b0d2a01743688c5d0416081c12d838518d932f63bb882f19770e2c12d4cb78c7a32d61dc8856996701743688c2700361a54671847b27e216bc318860b0a160342657c6d1184e31e4656c43508722fae3178bea9953171c8c04ca78c764fb2634c01304f250546248c6904153276405877099231e6c40b4c69870a31a263ec6cb04b1))) (q (ReplayFast.packedGroup 6 0x6fc42b81630f561ea409c4163837e199c1f287d3105e078c0f2831b0b7e05a40b187d9164116fe3e9865f07ba215c3ca885903d2079440685bf0f660574523850709fa2cf438f8b388b7f16fc2e2480d83c607945c9815d167d1ece0f481e314b6141c27e8b910e3e2e322e2c1e303ca079c55b815d15a516fe2e285bf03b2254a1abc5970316050a18dc7d30cbe0f740df88570f2a216433383e5105e078c0f28b6d06ba0d5c1ad880d063618a65aa815b17750c6e5bc879503d207640f28863067a16943e0897d130a262447a8bcf18e2203c4a98b5702b618ac3148a4f169a2d4418d82bb0e521ecc5964b578e0e07a40f18a670c0a0aec5dc872116e1203e38381e903c6203c0ad8a670c0a13f45dc871f1759203e38381e903ca293c30284fd16a61c7c5a6480d8cce0f943e9882f03c607945c089d316ae20344078ec90d9622ca5c0c15b0c122ef25bcc1e303ca079c56d815b1581254e431833d0b4a254c3e04b6d8e0e07a40f181d903ca079c5c78a89191e2cec5778c8d10c2182419e85a50f8226144c38bcf0c0a322c38f8c870c5613f44ab41bf83c60794482866707ca1f4c4178b61037e078c5c781e502b22cea5b0c1e303ca1f6c3eb8540837f078c0f287d5037e2e525aec65f0ce2015402e84f2969f07a40f283e507de0a2c027801501252d066ee8d37090a3792499c35d0b9a2a0c41a8932966336ec068410d821a1022597c2c705152c963068cf6962307740f081db148a00ec5884afb869204642d9815495f30a8c10a4af78d961cba57ac615072e044c0da4af382e22bc630881b295d3215c435885a95cf1b446134ae5811e319a2acc2d101e9154e2a9855901a12b5624c847a95331b2c155825c952f0ca461d4a95a5b602aa548c4370a1610e2542c8990a1e146c3984a818eaa2f7253dc75b0d82201a538d39d085d29be23d850908f92926249941c946b1b043ab881d1009259e298812a928f000494f49418c82215a48fc00d11e1246e1fd89590bd623a633d852e91ab0a9c14b80ba8953005425448cf8f120d2c3c848bd86aa096a45dc6cd265922e61d6820b16824aba458c5090ebe0fb43af92cd11aa14b2457c5450aee14a2453c6c908f90f361fb83cc91030024943481b906e18c423d47858da20f5c1b58cc3197d070e1cf8361117a070a32ec4470d0e1ada327c2290d6d14fe13281f087930fac0f183dd03ce04d44538136878b0a9439743c18a662504291430f83c6079c1948134842707a40f180c483830704742421183d2078c26e80c483fb360c2f58d6c83f3202c29d82f30ee107062f58dda8333087463541939bb610f468940d3887a034a0c8c1e303ce2d3a0a0c7c50f1504569be819481a719b40f481e303ca199c0f38e1303f2004408a8a49146a29740a08109020e2a4453d856b0efe1e143b18a95152e0cf42d283830c1235e40698a9302ba065c9d188ae828307a40f1811514ba079c51a81e5149207e40088e1300020f746bc814101a62a44301859f026a06440cc81fd0382365c316817f03262a620fec1e903c629740f28159149107169f093d8833322e445d92e927c206641e4814283271ecc664419187820f0c32e414183d2078c52e81e514920604549815d1b2d04560fc80090022004c709800107d60f941f783dd03fa343c67e8da71b360c3c0108213022a19242ff860308e215c419a837b057a05040ac819112ed05060f181e7173a0f145cd4115800207e40098011001207f418782131a1e00841f283eb07de0f746cd8e130282064c0f18b611b4e19b4333859f0b4a11c42b88b9b17420dec08a856b0ef61ab443b876317462e7c4cf86d71035050600081f90026004400481fd061e084c68780211c26369c1f283eb07de0f746cd8cfd03c607640f281e70a7e1914327859f0282101c238857112220dec15e8115026e04d446788ab116221dc188934b10f20f540e280d9075606e41088d971b3a06040bf832901a6332464f453f800207e40098011001207f418782131a1e008444042139a1e00841f581e303ca0fbc0f38b2504862d740f281e3162207a4061853f165d064e0fc8011001207f4687830f00420f941f5801307de33f40f181d911022d841218e1704262db415d8da1060a03f45bc819303220cd41bd92f891030f941f583ef07ba366c0f181e702b2064c0c888ab115e04dc9a593e10ada07040a1862b066a07cc461891d085e36b42c38db302023682187c1e303ca079c55c8ad502b20c3a29fc09f1ad10c3e0f381e5157207e400881fd1c2600040f18d97030214fc301830e8a7f079c0f18af3078b034c09b430f83c6079400081f9002207f46cb8181110217b400983eb07ca199c0f383c50ec60c3c4168ae70ed62be21e2c53103fa079c0f28ab9032622c443c88af128e22ac9a588810a3a07e40088d9703c62b540008dbf0a7e1d64322864f0a5623a40e183c501b123a60f181e5030217ac0f38ad50cbe19c404e80a115e2161c2774881800207940f181f9002207f46cb817f0302079c56a8ab91c26369c336865f03d2199c6d9856315e6180c299819310ee267c47485f11102027c0508ae515e20914235809a91d31f4c3f78af911cf0e0c40b488183c6079400081f9002207f46cb81810bde05fc0f38ad50cbe07a41ee8d69018a030c27188e710b229ba0fec1f91c26) (q (ReplayFast.packedGroup 6 0x79c0f18ae113ca0cc419e8b870b7e2f1a06ec28d03d2078c25d81b88147036c0f181e5030607a41f286710cce0fbc051882f1bee03743a9815f177a2e5453687db1792071438f814303722dda0afc3ef0ce2078c33383e5014620bc06d81e5030637dc06e87531bca197c1ee880b1bda0d5c5c789d90faa057c5cb43578cbe078c1ee87d90fae27845df815f90ae1c6c45940dd97222ee43ec8bc28147078c1ee80a3075203740e28baf0e520e9460f40dd8752028c0f180dd16de057c5b940dd8752028c08580db03c607940c183e50cce079c1d586c706ae050c56e89e317860374418414383c61c7c4ee814317650d5e363884303c607940c18cff0cda0fac0f481d907ca079c4048609070620143ab87d11bda103438f8b8d15b229845d8839d05760cf43b383d506ae2dea206c3830c120fac0f481e303b20f940f38add172229a45e0839d05760cf43b383d516fe0d5e43b835687570ea432f83dd10b60e963ad83a510120c6a1d2c1e30ce20fbc3a983a487530f9433383a8843f119496c892a8147036c0f181e503060f94333821f01460ea63678cbe814712ec0f481e30ce20fbc1d48753038a03246b683ab14da028c5bb43ab83d2078c1f2866710620eac05189ad02850eae4eb886a8753078c1d2c3e50cce278c5e1837b82d220c20dcc0c90371037606e877516fe049c0838d968583026c7b4421f8976036c0f181e50306197c338866707de0f744048801043e1d4c6f4885b17721d6c40286cd1bba11842618ba71ada12d40258212843f202440084bb0fa6036c0f181e5030619b41f581e910861b1c6f888050eae37443e8821f1ada03240e282b11b9e141418b8b84843f078c0f2818301b637b40858cff03d20b0410f8a5b1722028c0e28b6a858307a40f18a6717720714454421f870618241f581e303b20f940f38621043e0b0427e83a5038a2b3c5ba85a50ece24241bd8b68874b0e0c30483eb03c607641f281e715ba2f042d2876712122dfc1bdd2e906af0c240818194858307a40f18a57038a29a210fc38307d607a40f183e5073a028c535876714b20c24081821f037722ac0c6c8f906c1042e06d81e303ca060c0f4867107de2c3c58d89c9148a042c58e875302862c843ec8df71002071438f81ba8217078c0f28b1b161e060c06d865f07ba042c0c68b210fb237dc40081bd90b61d6c18d418d83c607940c180db021637a44e483e50cce20bc41881690e122c8a085c1e503c6036c0c1818d02162c820ddcb0b01922c540dcc0a31ad9042e33383e5105e1b1c41881e503c627240f38aad01ba1dd45868b17024e042c6cb418d8e6a078c0f28b1b161e060c06d8de50cda0fac40487d90dae37dc584880110861b1c40286770eae1f446f68b1f0ece2c3464c86b481bb1e0c30f40db81ba05ac06d415f8ce20fbc38f875281bb036c0f181e501ba05845874139930e1f0a06ec16701b7078c0f2815f171e036c64580dd07560ea448281c5183103760f2815f1676078c5c78a0b0ce20fbc06d8c8b0ea6050c20683830c121c1c0f38aef01ba32342d2833d058207a4544813903b20634482862d1082269c4d4895718e213f415d8c870e4630620c6c67107de1d4c0f48a8903c62e3c0ec81c50e3e306464382bb0c5613f4485418b92fe1f0a0a1c3e50cce20bc435883081b7079c0af8aef01ba32342d2833d0582282c0f28b3b03d22a240f18b8f03b20f9433380db081a20bc41887570316050c1bd8c3f0f064c120c5ca0b03c62e3c0f283ab02d224120a1c18b0a0e0b1448583d5031a4ef40a1418b858a062a06dc2c50b4a0cf41c180db031706f40dd83d50b824ef41ab40db8706182428382c50b4a0cf448586550372237c2cb818b01b50376160815f1416079c57781e5167607a454481e3171e04e433683eb03b20f94333860501ba0ce4198833517a6319461f86ad0b7e322c48285070c5a0e9441887d10d6210343ca8c7f0c12168c4a843a583ce2bbc0f28b3b03c62e3c0ec87630efe1df4644840d0c06167c64842c182be282c0f18b8f027207941f2866710be21846838905081a1f9c33940dd82be0e9430282c103ce2bbc0f28b3b03d22a240f18b8f027207641f2866707de0f5499593d90b824ef4011938311a631fc41e8bd300421e04644881710621034355860908da088464581eb0a0e1b5c06e8bef00be0a2a41ec15f074a1814160883c874b282c0f18b8f03ca0eac1d289050b7e3192302c1e502be2cec0f18b8f07ca199c1bd8383187e1814206483d83ce2bbc0f28b3b03d22a240ec83d500461ac463f4023a77a17042d18022902f1d8c3bd840d0c12205a160c1e915120b041628bd30d5a322a407c1e306721ac45b141478cda0fac0f189a9134220fc3ca87d10ec61dec0a3480d8cda197c1f583dd0f522ba43e847b383c627840f2839b07422e0c2df890482cb0ce4160802107aa06fc2e081648c0b1df441845c583c607940ad89e10b7e24140f48a670a0e0ddc33681d908ee4c4c5c08bbd10021d8c7718817133a267c5e78957107a18122dfc66d0cbe0f743d58ae9262514161f583dd06550c6e3678804838b19c41f787210ea5051e40b8bbc8047008c282814702cb062c06e415f82be05920dfc021058207140a341698cbe0f743f388b315d105960f181e502c7059458d41398cbe078c1ee81e70fa6) (ReplayFast.packedGroup 6 0x4143ec87d51519041654587db1555036e2c88d7881470fec9dc40a1820a0b0c0f181e50306036c0b4835703d20f94333825f013634dc0868061168e2cdc05087d30fb220bc5a440a181460b0c0f181e50306036c0b4835703d2097c04d8d37021a01845a38623166e379413383e50cce37dc0e186cf197e028412d8257168a1ca45ae410d83c607940c180db058607a40b48357150e2a6c08681e907ca199c3e987d9105e2a72086c1e303ca060c06d816906ae0b0c0f489af1bca097c04d8d3704ca372c0e283e50cce06fa082c1c503c607940c180db1bca05a46ee8357014607a40868dcb194634dc0828df7063620243708963111e4a6c232806d097607a40f180a1022b35b402a80c4820b078c0f2818301b604346e58105058607140b483571bba197c1f583e50cce0fbc1ee87d3105e04540fd88590d9606ec1fe8a130b8e24f20fdc50519721f6c66341bb83c607940c180db02d20d5c0e282c3021a372c082866707ca1f4c41781bb17f22f640fd8680837707140f181e50306036c6f2880b25ba37b208ac7d30cbe0f746418bed140e2f4428281fb25de2162082c0db03c607940c18169058607141ab83e50cce079c08a810503762bb457e89bd067206fe6fb86cf06362d6c41841bb837e00840068d12820b07a40f281e71496041451b411581b6078c0f2818302d207a416183570146365c00b81bb037e292c5438a9b0bfe0ddc1cf8623022906ee16181e303ca060c06d816906ae028c0f38aed15fa2aec1cf85ff06720ddc0dd819486730f9433381e70fa61f644178afe837f086c0f481e700420104689410d858607140f181e50306036c6f2816906ae028c67f81e903b20f9433381e703d604344188ded063637dc40586e119062d2454e8aff17f2258c4b2839f06ee2d3c9bb88731baa10149af81f10b460ce40df410d83d60b0c0e281e303ca060c06d816906ae043418d8df706f637545a78bf517f21f645f6437b81b6078c0f28183038a043418d8df7058637940b48ddd06ae0dec20686e10a0b1c143ea87d7190110360f181e50306036c6f281691bba0d5c0e2810d06f61b7c39a831b0cbe0f7442b840d11924ddc202843b08c71a143e286b2881b07c410d83a887570a9410a43a98d0a1f1435a437b92c625949bb8873250a07d429882e506b31a143c8410d8586078c0f2818301b637940b48ddd06ae07a41f2866703ce202441786e112c625949bb887306b23754942840503e207d4298843b04360b9402481271a26365c012810d14950d663678ce4858707140f181e50306036c0b486710cce12bc1fb82c30d220d649828df686b3199c0b48671095e0b0c34881e5096a00540f4804f0122097c0f1818301b637946518dcb07ee07146ee83570cbe0f941ee87d3105e37441ac81f51192231494d89550dbe1a0436582491bd22164385870d0e12118c60d87d90dc10d6634882e505d61e442af8d9685870794338866702d212d4257801503d2013c048825f03c6060c06d8de51946372c0e2835707ca079c4188ded063637dc40586e112ca2584439895b26be365c49185310e2a048a0e2c1e303ca060c06d816906ae37746f283eb03d20f94338866707de0f740e2875b0eaa1d744178df71bda374449e880b0b8e32e425a8ca31b960c1c3b241c583c607940c180db07d60f941f783dd038a050e3af8142838b078c0f2818301b637c40b483571bca19b432f83eb03d20f94338866707ba20bc6fb8857038a37b43e8880b06b2331c25a8ca31b96374418382c286b3078c0f2818301b6379440583590fb61e5c64a435983c607940c180db1bca202c3cb8cea838b0f7406d81e303ca060c1f283eb07de1d640a1416983c607940c180db07d60f9433383ef07ba0fec02e86d1160e11ec12f847f02d207144188ded06b20dec1d2c75d02850dee0f181e50306036c0de8de886b3078c0f2818301b637944028df710161b844b2887312c64ddc0f281e70d021a246cf8dcb1baa4d7c2048d9717aa07d20e2cde90da20fec4568755037b1a5c6f84199832606620b4c6d108e631e40f181e50306036c26d810b854a376c3508dce8147028c08581bd02d20fec33383e506f505a633383e5037a20c408580a303c607940c180db0ce20d5c0e2816886af37746f281e903ca11fc5a084810136328c5a78dd4838b37044ed41bd8216028c32f83dd037a028c0f181e50306036c363880502bf1d7c1ee83e507d60fbc0a1c93d02023742085c3a90147036c0f181e50306197c1ee8df70216028c42c80dd81ba1f643eb8bbe81bb4aac5c740a383c607940c180db1bee3794085880b1bda028c36a865f0ce2199c1ee80dd02be2e3c4ec8b8b16d61f540a18b9682bf197c0f186710cce0f743ec87d713c22e945b88bbf0287215c39387290eaa1a043488c79095d03760f181e50306036c6fb8de50216202c6f680a30daa197c0f486710cce0f74146815f0fb21f5c4f08a67174a2efc06e885702862eb20afc28d03c607940c180db1bee3794085880b1bda028c36a865f03d219c433383dd171e276452d8b8b0faa03745cb8b8d10ae050e39287550d021a4423984ae8217078c0f2818301b637dc33383e5105e028c085865f07ba2ef45ca87db06ee2f2442c87070286057c1ac8dd0837324f42e38ddc82bf078c0f48a6d0a0e0b140ec92e68287)))) (q (q (ReplayFast.packedGroup 6 0xe540b2c615105d058e3a286b482c31a4c17f8204828f1b3c5d44143854a4072082c5fb0cae17e206ec32904310366307882c81430e2c3f5882c80c7080407840618fee18cc42c402790620e044164023867a1f02010c105004205ac010810502c2041401081e303ca059c587402183ca008459d810503c6058a010c10501421b4c0f1850516f2056c06e8147004e0f0c1ad87b302861694030839f170211b44cd93e106660414282815b03c607a45338b7901ba051c01383c301421b4c1ad806117020e7c236899f00462e744ce8bcf00422d8c3578cdb07e90186082850516f2056c06e8147004e1ecc0a185a503c607941d08905073a2dc40f48a6706ee0284369865f03b219c40b283f50a0e01843d886f9174a018c303818f12e6170449d895701b21234260809d08be2eb439484f2831f07a40f18a670a0e1d0a030c50700c209b498a896b0e8505960f189e10cbe0f74374872110b221f442d414783d2078c082850502b6299c05081e510ca21841fa8bbd0dda1bbc5d2809b00c633e206ec1e903c60414282815b14ce028432f81e507ba0af415d82c50f622dc41fa86e30dde0374390885910b61d6c40240dd83d2078c082850502b6299c16283f50142079415e87b10de22e9403186ef073e200406e8c291ac9009e0f181050a0a056c4f0837716f207640f283e50cce009c32286490b36167c2d285a3176e2ed40a18b9d101a203c4828c71028e1f4c5b0877b1059009e0f181050a0a056c4f08b7901421b4c0f2816506620cf419a8b8302862df42df8905031e0e7c5c0880116c211b44cf89951346070c3138bb70f5a009c2e283f4838707a40f181050a0a056c53381d912ae141c41f83f50f2a009a0c7c0a10cda0f9433384770efa29ec416416583d2078c082850502b6299c1bb8b7901421b4c0ec81e5120e4cac1ea8939179e008c2808165031e070c4858b810c0e20e4376840d07e9070e082850502b6078c5b18b9d01421b4c0e1873f0d5e0fd20e1c643013a078c082850502b627840f48a6701421b4c32f81e50ce20f7438384c7175a13cc27a845f0d8610c45db8627120a216442d875b100a0ce45d280630919063e0ec850506ee4cac2808c711342241c5e7887903d2078c082815b14ce0284369865f03ca0f740c780d90c86018403187b110721be4378839f07ea20640e187d301ba1c1c42c450183d2078c082850502b6299c1bb80a10da60794280850710720fd437887b100c2219a0c7c907121621e40c780d88a0b04140f18159171d1036162850711e50fd60f181e516a6056c5dc402783c60794082865f07ba215c4828b79014207a40f387450d5a1aac024840d07ea00840138a92881b078c0f28b2702b62d8a1facd2d1a5220d469243a58d7e2a020a1c105028632321cfc10503c607942a0415f84f6095a0a1c1e303ca18a2082c0a103c607940c181431a6e0414360815f0eb620141bd81e903ca0014001839e86f71d6c1c0415f83c607940c180a1028634dc08286c103d2057c1fe875f100a0dec04d86f50d010dee0af81050ebe0ff41bd439f81221be4049415f82be35e20dcc05108f5057e336865f0b260f741f281e303ca060c1f583ef127a02840828a35028634dc33381e702be158407d894b1b2d057e346844707e9050e0f181e50306041402f815f028619c433384b107ee0e7a0a1c1e303ca060c0af8ddd0142041451a83eb07ca0fbc1ee81b902860e920dccded0cda199c1fb83fd1baa158424181b914210e9608283810141057e0f181e50306028408283fb02be0e021cfc3eb07ca0fbc1ee814306f702843608805100e0ce636086f31a6906f640288010eb6307a0dcc3eb07ca0fbc1ee85310a664b8c49e4115873e23fc1b0410b8fca367a082c1e303ca060c082810b1b9d0416050865f07ba041442b8115054a099a08ac1e303ca060c6f481e303ca060c08281bc821704140f181e503061a7c6f8410583c607940c180a107d60f941f783dd020a0fe41d2940e820b078c0f28183020a042c19c41058142078c0f281830d8a197c1ee8de910b2041408a8b5d04b609ec0dc8ddd07f611ec56a86f703c607940c18dd51b960284362866d07d60f9433383ef07ba2a043408ded0eba24f42b08dd1060e14cc1768c528373078c0f2818301421b146f4865f07ba216408281150ce2117c0dc84f2822b078c0f28183014230a469b8df703d231e46ee837b098604521bdc0a103d207945508ccd190e2d343eb806100c6332c5fe86f9194904160f181e5030604146b681e303ca060c05086c51bd206e6220869b1b9d04160f181e5030637dc0dc865f07ba21646f48339014230a469b86c507d607a41f2866707de027415a8a811ba220b46f68105019e344c4c08dcb060e0bb41bd8ddd00ba2c1c23d8ad504be11fc37b8dd503ea1a04464875d26ee4b0449e437b813a197c338845f098613cc62887db18790d5e3ae85890a5d0ce60f181e5030637dc05086c504ba0014540825704f601546b684731bba0fac1f283ef07ba0ce42e3893d0eba4bfa19cc1e303ca060c6f68dcb07d607a41f28dd1060e0bb45be8a7d013e303a161c85704cf1afc3a2872c83f71d742c2852e838b138c45341c3858a1cfa0dcc3eb07ca0fbc1ee83fb07fa06e20dfc6bf25fd06ee3618051094211ea0b4c0f91b2d04363ac852c820b) (q (ReplayFast.packedGroup 6 0x120c7c64b818be600825bfc6c515012df614083de96f719b4333856115192de630786fa917722ec1844b77899a1364068849d0bb211ea5bac4511dfd18b61ee866707ca0dc43164b73893a17640b54b718b9246aa5b7c90d04152db6243840496d718e442c4b698d3e1a6c9364b6796ce1a6c34b90c296cf444c34f90be94d729ac3da499f85ca267a5b2c7c508c61ae416b92a696c71f143db498184ee34e2113c981044d2d8615286cb0bf52d763aa8b5c96bf1b349834b5d8f8a1e3a5adc27916b12d5e13c820a96ab1f143da4b538d9e09725a8c5cd08cd2d3e3e2820b02cf1e3c0b3878a903f1e3c3c5881f0ac52d362258752844f30d4600822726ba085c10482c7076a383c05d4b4b89d237fa5a4d351045208246ac8206968f383c0384b458d9e2d6a5a1c6cb19ad2d061d9885a967f13a41588d67187529f63668a7c8e131b243844b3d89023a4a59dc43b28252ce636692d2966f1a0c9184b2d8d0648ea593c68922952c8617791509637164449b4b0f877a1ca461247c1863a21923c9c7c10f2610fa57fc68523bd2bf62408cfa95df284c0fa4aed89ce13540684ae9898648f2572c685247d2b560fa8ab799f62322555c5ef03752a8e2c58a9989ca10e2549c5ef08f521e614a8878951b079c1f281e507d60c1c0934673998217bc3394879854221e2545d14f0d36447a544c3950ffd2a1e06f809294fb25042f185d70929203640686ac928311f44a0847a8e0b08443824a7b89ba08446574a6b8f720ee46124a69889e15e421b47059ae613743824a57a1161a348344a4f8d06479a525c36b04b9292633b86752659291e34186852371285634190809427223c4644a0b94161a2c3469144941745043489166940f09949bd49e58d0e3eaa4f1c843100d277633b867506720dbc48185ef165e0e5440249db8c3606ba4ecc2f323f9275e0d68389135f0e4c12d49a985aa063a4b0c6930d1e19dc33a85ef06720dbc23d827712c1269e02085c3008d25c61e182ab09c625c24d1d2db014d26163e48984934317bc23e499f901223d23fbc67509c60f0c155847d0fee1cca4cec0df012126261208046930f0c7c10c49858afa11ca4bfc67512fb0a8c5a58c148d4719d415886a31a0525d63508699231525ce02192fd008115c6299857092df10f4551496b8cae198c2764965a85e244a4b0cc9b1009257e299853520f12566695932e92af169c2b1495384e6096a4a8c63127e920366ff8233042a085c1ce880c9297066c092449580a2125406884cd08f10f9e331861307cd250626c8494927702446a280988eeb1dd47f644a1860e0e3c09240978942025ca03492383ca07a404848bb871e0e3445d892292731da40fc492387c60e3c1c680f30121242e2d3856a910b22144644909845a02ea483c21b03e5025e3188419012e198c27a49059c1e0c1a47fc38d070a2c1a47cc80b0fc123d60fa88f38dc2239e4aa88c491bf069c04c48c18cd212bc1f348bd877a1eda45dc0990a2a0242321c3ad0175125624a8642917313646da48a9889a010a436c86d0615227633b889c914b0e240d8489d8ae636ec295489b88fa29bc460487f863a302c10b487981760c7c43248778cae19642b5486d8cc619a42b5486790861ff2432c22f042d217e33b852c908319dc29548298a5620a4297483f897a24ca41cc1e703ca048a406c431101a20e241ec329042d20ee16580f28f671ecc7eb82eb1ff920e621886bb0a1a1c8c3a948298c1615aa40dc573089e10da40cc6791aa1205e34e8ffe828f013c0a3480f877a2162406c2cd0d751a9e33b83290d4d1fee30788288d4f085c35385890f711f961528c04812f18c420c80970a1e13d23edc1a70ac11ece17682f31fa11ec642187b68f5b17242334783854a03723c0cd1706524a3a3bec233008d18ae421862a8eef10f420347758d36405a3b3c44f0af610da3b2c8c903e51cfe2b085b302451ce6305861308f51cde0a980468e4f101c94884688c8b19147f6471f80a2133c24a84788e2b04fc015470d8d3a3fc2384c4db08f21c16656847c8a0317a428088b108f91bd630580d08de7013462f46ed81fa3fe2371c6e308e11ba610e85710dc710ec68b46ad88a210da2b4c25f117a0b8a2b3c5690cc2159a339c36f100d19564ad88c68c93171c94b462b8376014433b86750c5611ea322c1011fcd051e13e81468c87127c068462d8bea0082315c49f117518a64aa89128c4f09cc14c825880f71b1403d430b809a0c2a311c6931171025e02780968c3f0ebc634460788862d9a302c05d107517ee5a182188bf3126440d45d38d8e4c1a20bc559082d17165b282188b831a1c2e945bf80121cda2dec86112bd057e362815e8047169401145a38c12239a2cfc6c315a9166e34880190abe4c9a1e2c6cb0789165e3618a488a8300445af43f18d7e0fc2283cc09187514163678bd68a031b3443f44c180aa25d20bcc1e302f1123602a896e88ef1a2450a44738eb62292236c2a517fd103634f8e2e87eb0ff44ac416b8da205aa030c3b300c10f561c98ae48787015454c421180ae08421d0c63d1bd50a1e3478286873f0efc4a0439d8b5621b21adc51b0e710ce602c85bc866b18643bb43338da211ca198c5b727d50bfe30b889c857b18743fd42bb87f6226a0e1c2070002096a0c7c50f01e105ae02e847a82cf) (ReplayFast.packedGroup 6 0x100428f8e62880706bc52d81ad13ae1874542838f046b19d433d879080f307740f081db00f2100c5318b1713be00ec20e800700b2015452d8234883b076c20189df18e5100e03c8403009e33a42d68a848807107403c840300b216b45429327084600ec65645ad87fa001a201c41d00f2276c54283fd11e207840ed81dd14b6291420e89db08060ff420e80790262331c295852917fe1d742d68c1d262618cc3cc440380720d0c33180f110d20f6c165840294b704c40d786110a51276e99384230876276c588441d80f204c40f081db0cee19e4478852b27ce01640278235087600ec5888a63035a06bc1c78389072e184452c8a5b063629b4533876b0fb23b7a11ac1dd03c2076c11a8663035e291458b8515083a2a1211ac23524fe2a165428e631b6214ec75c4a85950a369429b8e72950b14cc29a8dbc846b07740f081db14c62c5c07883e3035901e6342807903ba076c6648235150a272400381dd03b62c5c5898b110802078452283e300ba013c02a8a9f1cbe351c078838d0722121428d87011cd12a1611a83e307ae0d0c0f081db07260e3c1c4839704162c1c3c8867b0eb21d543ab825b065608cc02c804f00aa04140d7866301e229645298a6714aa07b46484235999201e411a8a85153e06d40d6861d00b24c7c3c84a9f83ba07840ed8a4516222c5c5898b0d007210049578da51bfa0bac71e4a8583ba076c0278a851392001a542c34303b2332454f80bb076a048458f8a84953f09cc0738a9e950b013c11a8c29263e07840ed87910c3a0af40d88007067231c44d643798cfa254a11ac1d9199201e41a181dd03c2076c1828ccd046a02ec32183b507722c7c1bc8a4513922c4458b8b13161600e44788401040e2a146bb8e21051e39b258fc04f04f209521bcc1ad1c0a0de23ccc1dd03b62c645888b17163e2c4c59184010f3239da11ac271046a081a666c323044602ea665c36904b9332603c8cc783ba07840ed8cc7009e001c4e480851359331e5ff81dd03b612cc3628cad0a2a12c430d8619139223c444c82d90df932b60ee81e103b626b452280070c3632b203cc3f70d224c9c211843b1622186c0038079195b01640d74cab876e2e3a652c39301760b3c1688040993f077c0ed930d15a1326e1c781b48a9315240864ac783be07740f081db155a00b452247d583be07745608ac70faa2b22321c33f0c850a6e14d8d22855f0abc6af4c99801605246fd4c97824604a430b81b2992b1b3c4034bf985522fe2648cc912162429c2e390a4992345742e685cb22ad323e449863f27da0862598cb3109e92dc65b891b5217617348d04b7196e2172c2e390b896e32dc48624c3f8e7230fa646c50d0e464fba645c60d08d617da5e7c00104b123f65e788fc991342a440590ac935f01644d7817e990f320c8c3918d0a6e4102641cc832776411a641c53b0a6a46c2638c2d101060a2a111c22318e1320614586c504b931fe15e861d185206ca16cc2d901e131c614a821498d30ed416680ba98cb13946984c538af6055409a4bbf8d062efa628c6830e8a310637f86fb072a18544164c3f8b4e226a433c6c710cd30f630585a70c5e034261dc50f0869309e6139326986f15442f84c358906119a613c42317d614b2612c63709e5308e993841f0b4e30da60fc44b27221aca60dc3270f6d306613281f4981b0b1c60646738ce626825e5c303255d2dde26e89a09547066c49d4495809a1252534ca6915452d963428b648ce71b3c33949dd80b62dda4a0c051128125864b089dc888301542204b3987f62ce25afc3fb16bd2d0e0278b4292c301744b047f780ba1fda4b8c6c912e114063668500930f01544c34ba98d122f2a0a0c68502812e8e3508ba297371a145d44981802e260245bc3fd116d254e02789528fcb1b2c3f241638d06058a313c04f0c4d17e636185f89527016c54949a180b6268238fc0591735141e364871e898313042834c0f851a02aa606c18707760ad224ac4950bca2502137c44f04dd302e0db817e9813066c0bf4c0186920c1a24ac9410bb212525ffc3fb271d2ff61fc928697f30a6405d4bf58eae1b043458a7492fb130402a897c97df00149824bed903a1ff25eec68b267d2f2626d8434930f0a8c26089871791242613d8b58855b145c9d5423195f213041568231121125fe260897e96931a245a44bd98466085a220c6cf08812f5e0278cd697ab0fe45e24aa3a6162a8c0684bd3847a00341044b659bfe11445b24bd180aa096a4bfc05512fd2f2e0018b4897932be415182ad16512f1e02e827b04b61bfc37e849d01412f0e26e84388e0b015c38241418eaa05025e0c81d26212efe3a286b28fe311f43f8872a88831304151844115f209641b5823116052a4e3668a9293431b344d04bbd84f60ce25ddc697246d2ee61208352976f169c3dc473b8d964692156c325055a086235ec503087e1af439d4bb38a262eca5dac6b917670b5c3a94bb189c60fc25d7c6c911c12eb615883f097531d543e28788974f1d549774097812e06ea5d2d2490d2e49125d1c69b0d3e492a5d0d2330d36464a5cfd00f0d32407a5cec5cb247119ce339890297371b1413f836304b52e5e16a80f2972b18e44294b778d862dda5c9c7450d6d2e4610d93e8971f0d041954b8d877e216a5c5c75726092e1e40e8790970b260464b80ba9707))) (q (ReplayFast.packedGroup 6 0x6d20b9c2c703be07740f08a29016a170c0bb41398d8a01e401681df03ba07640f0817304fe0a0413a8643031604e4514418b82de275c9fb800b025104e603c83b702e609d40ec827f01760d14321827b005a077c0ee89b3156a2b140c5813300c602dc00381dd03be2af455f86530ca20f3c00f800b00622ae421984271b5610fc70082f3120204e20c5c1dd03be01e41db817304ea076413f80bb068200b41a289b30502001c01881c702ef0b6435d41738d8a1b4c03c83b7005a0f4c1e783cb03be07740ec801f04b205cc0bb80b5031a26cc55880630e3e190c05d8ab50682062c5574063876e075c32d8062831b02d41db8121068a0d0418e8163056905de369802d07a60f3c1e581df03ba07640f0801f145228bc1c481210c860d04518818b145905ce0ef81dd03c20b2c14b89ab145205bc0eb8bc50cae229203cc02d03be07840ed8a2b02ee05cc3628079031a1b4c0ef802d03ba076c556838903b20484321834506822b4456581af159a09140ef81db15be2b4436986510c9a0f3c12986d303be07740ed8aad0ca619441e983cf0c3a1bbc0d98add12061d0c416896d0ec64e8a0d7c3d3079e0f2c00f818b83da09ac0c588dc831b1b4c0ef802d03ba076c556838903c228ac1e983cf0796076400f805f01ce020c0908643159a0d04568826d159623740f6818b91a608820b9c1df005a07740ed8aad02ee0e240f08a2b03b205cc30e82bd10621fbc1b78adb036606c4073808501062d6c08781210c8605ac566834115a22b2c0f68dc91c061724703417383be00b40ee81db155a05dc1c489b515c206340b98ad7178a319a0b9c02d02ee076c0ef8ae1031a0774556838903c228ac0ec8173159a0b4463881210c86003462a8345193e188c34a8ec71aba121c739417388fe00b40bb81db03be2b840c6818b03ba2ab41c481e1145626d40ec825f0db609646ab82cb19a204843218ae7068a0d045688c9f1d422b2c7638173090607b43498a0a831b077c0ee81db155a0e240f08a2b03b201f40738085010604843218ad7159a0d0456882030db62b2c0f68e0c831700b40ed81df15c20774556838903c228ac4da81d90cea19ec36886cb049a09445668acf03162b5c36d8ea11d8605cc06f80e71b0e0484321828f068a0d0464f878b042a38d20b9cd57090639a4007842302e64fda0c5c515010a186c25a4177805a06bc0f081db03be28ac0ee8aad03b22b4c11a8177031a062c15e8ae1048e1b2c1248859159a196c31993ef15b62b743ec86d71d9d091e01681db03be06340ee8aad035e078451581d904b600ec1c98c71067e1a2462a418b831a00b40d781e103b6077c51581dd155a0764367825b00760e4c6388345067e0d0400692af049e077c0ed8adf0fa6194432683cf0796062a0c6c17703c200b40ed81df145607640ee8aad035e08d456986510c9a0f3c1e586d30d8a30a412d803b068a0cfc56f818d0fa6091c0c5cae1193e062a0c6c1db03be2b4456f81e1145633440ee8aad0ca219341e7818d04a72b8464f893f2746266a0c6c3930c3a31fc19a882d0cde06d40c38ae7025218cc61b417783c200b40ed81df145607640ee8aad035e2b4c329865107a60f3c57181770da61b14614825b00760e4c1a2833f15be2b440c682530c3a1bbc4168add0ec61d0c49487c284a7076c0ef834515be0cfc328864d079e0f2c5708c9f0fae062a0c6c1df03ba076c55683930da62b4c32683cb078e1f4c1238ae1100224fc578899502ae0632123c1df03ba076c55683930da6194c1e983cb078e187437781b315ba055c3a188fd06c105de0ef81db005a2b8c0ec81dd155a078451581af046a2b4c123825b00760e4c6388345067e0d040068c55255e19dc0bb87ff049f1874418417783be07740ed8aad057a2b8464f8176848f07840ed81df14560b2c0ee8aad0d9e1b2c12482bd159a2b843eb8ecf0db61b5c56b8add0a2a1d4a11ac25d04aa19d436282d1072631c405d833f18a906be0ef81dd03b62ab41ed83b5075a0ee4567825d16a62b4c57186c50d960af457087d71db21c643888ad9254e2b720bbc7d71dbd00b60a4802c825b1b543ec8ece80f30b4416582588077097412d82cb072602ea016c12d005900ce42c87b4805b04c41a181dd03b6007c03c85b3005a2ffc0198039007605dc4e48b19162223c40038059009e08d412381af049e0b64356840104a6195c331842709de2c5216cc51b05b110060ed81dd03b2094c2138b150a1e4d5c39684f084a736ac07b8dd8848f19d412986cb17ee1ada11ac04f03ba076c58c8651048e0b4444c8b0b031e145428d8433162a2c4c58e84270e2639fc6a684850d7906be0ee81db163219445848257059633440788433162a145428d842716262c746bd8e7f0db2130c35e41778c2e05dc02780e70106001c090867d04b505de0d781b500b20e24003867d135d00ce0ee81e103b626b452280070c2e016402781ae805b07840ed800f001a0024019802d158e294c17f8af50c2e2954536866f0e82326c1c4871f14b22c1c25981ed14be1b6c7064079826207840ed80790002003c0048035005a2b1c5318a6514ba100c11a8a850a5614a433d8e0502ee26ba11ac1e103b6298c563800f046a18440868400846b0024000866f19360e4c1c48397046a096a200c1e103b6186c3088a5f14ce) (q (ReplayFast.packedGroup 6 0x324149846b0da22ffc0058d9901ee064a0fec3ff0ce2199c66780c905260fec02e8007001607f46cc80f91bf107f61ff86710cce333c1f283ef01920a4c1fd805d000e002414586f70016078c12f847f03ca07f423580210302091410a821b03e2232444781691a8636849448dd083fb1b4402e83e507de0fec00380090516002c0fe821107ea23446cb421187f60174003800b03c60794108817f048a300a108cd9701f637820fec1fd01fe03f472541fd8da2017423e83fb17ca078c0f381fc81930a4c1fd83ff0ce2199c667847f03c60f941f781e704d611ac1b0828b0dee1bc406480fd17ca03fc72581fd8a4e04da0ccc0ff1c95032636880c90327372c1fa8e09020237e2064c25f05a6032469b8dd1033235b40808d1903fa22344898191032610120ccc1e903c60844246819881931b4402e825f03d2078c0f283f502fe091406481fd0202350c1e38d7483fb0fac1f283ef07ba35540fe83c79a322234462891303e22e4420242d38da20b4a1b0c29300ba0fec9c941999b9e344c0cc8dca85a7344c1fa8d1f0202346a149c3ff051f19c43338da3095d09ae010824b07f64e4c135426d8eb6219a135c02104960ffc3388667199e0f941f7828b0dee078c0f2818100420ffc1f283dd17fe00741b882bb0eae1d7c5bd424d802e0932129c7af10ad02960f481e3014909361818838849309240b4c0fd02d109266d080f71ba1091e338865f09ea0ffc336845d03d2078c7488d251b1e10f4052cb99048e29dc0528a5c848f07a40f1889e846b197c0f481e30ce2030c06282b109d908860f481e712e5080e2aa855b01a107863448bd283bf1a1c35c41d9802e1a240ec41dd91f623da0c7c18f04320eec05d41db89064a520ecc1ef1606082a0d9c5b10fa106be6688048835b16d4989418f842e0b2410c418d905634142a4882e83170b5407a41758d124e220b9c5a70c2a03420b7c3b7027504e628484b10966186437e412d825a43a45ce922e825b04b492185cd21d504b62e485c721e9038e1fd8c76816b1a3c1034085835a002c64b407982ea001a031c393010600ec33181b28077020c44c402d83be07840ed802d0076017402c804f00aa018c03c8a2b010a143c0c793fb07c606cc32b84ef086204da042c1db03be078451582d915ba000456c808527f6198c28a81b315ae0e4c1cb8acd0e021b646c38ea1097e10d4745408583b6077c0f08a2b05b22b7401e85c31bf60f8c5668af103662b6c30d861d15ae1c0423086d91d4101e6031803b00aa013c02c805d000200b40ef81e1076e34840eb86570cb618d431f93f903664fdc1f1839701e229044008043147a28e451987d919623ab42308a3680c700ec02a804f00b2017401681df03ba07840ed8aad14520edc69081d705b22b2432b865b0c6a18fc56180f127f62b0455e870f05961cc46c68ea5097e11847478abb089212c201dc02d0ca60f4c1e3864703be07740f08079027200ec4d98a2900c6021404e80df016a02dc07180e5123e23c409689031566181455e800f006200bc42e84b315722abc5648abb0e320a4c47288e3124e25a42648c9308c22b0c560875302fa0f0a042c06303ba077c0f0802d007628a44d9813900f204cc55f817317c6001c007800d00622ae40c5816f0a2a143c55d8ae7157a10cc042418b83ba077c0f08a2902fa0d8c437818b0a1e33443028b8904b1062e0ee81df15722afc55e8c790866109c2598d4d1d1639fc2428aba82e7077c0ee86570c6a190431f8185157a31e41b78363105e1f546ca8ead097e10e474d416f81e22264165825480c707740ef81e1005a00ec51489b300f205bc06f80e700c505be03c813303ba077c0f0802d007628a44d98139076e04b469081d705b2018c564863f15860b441658007157a1c3c5588731001a3b0c6ad82651c2104b60ee81df157e078451489b3016a02dc48f88f10c0a2af4007803109662ae42198abb010b109c6a68e8b090a39fa01dc079076e0764096816f010a00ec005818b035a02d41c48234807705bc0968079076e00b40ec808500760e240d681b3192e195c32180e303ad021603c816f026604b41db802d03be037c073808503ae018c31a863f07f60ff44de89c3138a26fc23085211d3905be0968079005a07640b781730076020c12d867d000d00ee1db8235059602d42e18007008e19f41a0803a82e701e409681d9076e05bc11a80b505960024018802f05b203c4331866f07c200ec33a86b6825b04e403c802d03be07844d5812d031a06bc51e820311e222040078172840701e401681df03c226ac0d781330406003c00580090e8206b44eb86170c3a0e3c33a867b147614a43c88a84840700b40ef81e11356001a0d7c1710c221d04003418d805a01e41db812d03be07844d58139000e003c004818b02e205cc51e418b83ae195c3a0417383be0784517833902de0af45198b07148212cc3ec8a370db63b3a096c079076e00b40ec812d001205ca096c13900f20edc01681d9025a05ce0208341194904b60ef81e107262bcc51e800d001619bc597828b035a0f5430e890305a605bc51b8a41147e04b45194139805a077c0f08079076e04e461486c504ba096c13f82c703b202ec1a0834502e6062c4d58af3067e04cc5e28041036a003c17f861d0f1a14a45428a3a831702d444c86631932) (ReplayFast.packedGroup 6 0x1c2228fc0210aa5146e0108de689930084673428380420a0a25ac0211bdd11f601088d488c300845f54449804222c221fc0211651109e0108b02883b008430f4415804231b2207c0211965100e01086068803008465743ef804217121f5c0210bf501ee010807a80e30084038433780420cda186c02106190bc601082f085d3008417442bf80420afa134c02104d107de01081f681ab008406a40d18042034205dc02101750f96299929487bb161c1e743d382921df21e7c021087218c4548852b113a1bd21e5c4990d1a111c20d41c580ae07121e4c0870ab10d8602b85f8861f071c3d18293826e0d0c0aa428f88924b92135c1f504a3284c68c424d87ee1a4447042498d824c1a123c75d25dd08d6443893484271a3424c88370002107a0fec4990d861bea0f4c5c708cd05d6006817483cf1a2c5e041e580ae358a0f1c00b02490706298929483330a9463e41938d16232a0c8c043043610ec238415d90162a7206dc75b0f71034e4648e5c816b09ec05a40c98d96367a032c21d03e5008603280db1c860f941ee80c900420f3c1b88dd101fe392c0e092cc8193034c03280c91b42092407d85eb1c95032603280db1c86034c02e86d10cbe07a40f183e50ce20f740ae8e4b0bd617a41e583711c7e097412d80c908f21a8470e848d054a13d20b4c01917fd057628e806501b6390c336865f1af2164c187816881b7034c03281e303ce036c26d8e51026e164434b8e5681b7019406d8e3f01a62b9c02e83fb000e103c21a40db80ca34f472b80d300ba1b4457380c904b20f2415286971ca1034e03280db1a86013c0f481e502ba390c06980931246328c0c940d39a86002400a8d1b01a638fa0aec06501b6350c02783f9032235440fe824881b701940f181e702ba374402c80db03f905760ae865f0cce055c11a85f282d31a8470e415d80ca0f3c6e8815d032206620aec1e703c601941238e1d03d212346ba813506520f3c6e88e470cbe19c4721824d09de12fc0ae80cf1a36092400583cb042605a2123c065041a091a0aec1e903c607945268a6102ba2a82123c3c90d42390a06dc13700ca06442c480db1c85034e3368671084a034a11ac0650322390c0f181e7026e07062c480db8d3a395a069c45d01a5019603280db0322079c0f181370b1210046be836101fa376c04e8e970a3a197c33883dd079e07042f684ef10ae11b434b8e9082d307a40f3804280cb036c6bc83610b1201941198215054a0a3a032c0db03220f4c1f5841506c2078c6bc85890a4a149c0b4865f0ce2000411a84ef07fa19b40f283e50cce0fbc22e82930962100c00e8a8d0d0a1a0436785f70d962f940bf8753031a0a2c1288065048e39e434b8e6e848f064428e843d048e1a5c13544038d124d44340864f0e3a100a149c011052505a62f58169002209220b4c5eb083a002c0b4441d87fa19b4338845d083a007454686850575107634482290d021adc3648402882b0fac06d81e303ca079c09b85890a4a049414944038ce20fbc5f2875287d70f4c1f283dd00420f3c1b8836101b64b342c4875f0a5a1b3c1fe866d0cbe0fac1f2866707de0f74982838125321a242b58a49060e354442d883905160a945e7440187d607a40f183dd03ce12349a642138cda07a433881e7042611721e9c0db0796079c0f181370b120a4a1e7c1e303ca01640c043cb83ca079c2a78924852703e414943c7893210421b0c0db07d6078c1ee81e71af22f3409a42d3882a14b2149c69d1b850a3e34c869d1da9036e06d8425049a0c3c06d842502020a3a126c66d0cbe078c0f393c481b7040406d4211888e328206dce850792036c1fc81e503ce084416980f91b660934003812510721e1c5c5805905250936169824d1d7a197c1f581e903c60f941f783dd000200440058d551a3e12346c180cf078e2fd442b836105250f1e1ee83eb07ca0fbc6aa8e091cca07a433886671d620a2c25c848704ca29ca1b0c1fd0d2e3ad426d846c85a70b4c07c8db285a719b4333856103ca079c092801716f508461fc83eb07ca0fbc1ee80f901fa36cc108893c8527197c316428f9c5a1a84742426b9a52162468f42538a9a21a2052c7b70e361aca032c0a503d207946978d8900ca2282125c75b04431b049c34213846601020fec65f03c60794333818102fe0dbc2f8419383260fec1fb828e8327079c0f1813707ca0fbc6e2828b0dce1bdc0c9824b00ba008411081fc8327084c00380c90326092400c8dd501fa38fa0c9c3e507de371414586f70dce079c0f1813703ca06040bf836f0326088629386808327032432f86671cca064c2f84213819203fc07d81011b4238fc6e8821180324dc20fec65f0cce092c02c8b8083270f941f78bfa81930a4c368805d07f60ffc3388667199e197c0f481e307ca0fbc1ee81e7019207f40c9802118f2091409a80c317fe002414586f70de20f2427a872d17ca1fcc12941938192097c23f819304420324149805d08d6084c0fe86d107fe19c43338ccf03c60f941f781e70016002414586f70de2084415d826b048a1cbc6dc86971826370a135c6d100ba197c0f181e50cce0fbc1ee825d02fe0ad43f8872b0bea1d7442b421180ba084c36883fb0d021b4402e865f07ca0fbc1ee821107ea17a43ae837110ae097439582b4842303ec07c8e4a83270ffc3388667199e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56e080868524460bb413281f5118e256c462898f1192223c46192db0cea03e440588f50ee21db423f84890b3a25fc23d84790a7a400c2dd84bb1292033c47c88b500d202a41bb815a85631ed415881010d0e48623dac2b109961ed407c868720ce1a74350921d02f646123dac68707ba482a265c6770bd6282c29742b18d0e0ac408082c509960ac407c868320d61a74350922902f64622075c2150cf2002c0a480ea89970ac434384cb07ba1a0c90740eba6c201044d380eb13b1132e34382b102020b16341921e85631a1c51687b511924a6c07c8101058a0ac425f8469134a16ec26590690de63eaa265c6790cee14bc2c4869d20de046c7d642b181f2132c33c869d0d321a84158918f20823fa42c4886900a6071c5ed42b18cf21a9c8028a2f20de48ac02981c7003e046c3518d030562135c0c580c289970404801869d0d321a849129221152e461a162ca2d0f6a23144aa88c92536223c33c80f9020228c451b906902362794132848500da269436f8467058a188438584ca946f28c451686850f6a231c4ad845f0cee1c6c9099001147225fc8c14a31945a1ed4464929b111e117c33b80f9020228c438d9065146e1bcc7d44a3985da1a7c90a858910d24f5c2988c9d242d28de33c8265090a34647968a3380b22f12518c67920d2483408d89e504ca12144d28d19097637fc7974a2d8d1228b2517c67920de3cc48028053178928b6343845f0cee03e40809033227e1c6c89e869d0d42451c0bd911c8f6b1a1407c81010f6a0bb4343845f0cee41b4911871b24261a74350922d02f646323dac6d308be1a1433c867501f207d40f9825f04ca1a1c3da8f59009a2f8c12d825907e63bc41b1821d20824ae4515c29501751ed634381eb0cf228ac008804d17c6066c2a09361263a24ec28a83e307d212bc18387b494571a1c33c867500b2096c12c8bc5075e0d8c774821d1f0a4ae414a9334945316242c3923694274a6c9794a0b8cee19d42f5805b0ca614b24f1c8891a31277e08d8f7c879f19dc1e7852e93bb210c363872c82b7056c0ca49db90b2216c15a81470b6513ee1a68242899713ec26541978c120e0c0cb49d9859603c24ebc4471006377c3b38637099a147c06884970835272631884f293870dc41d78258935f20ac1ca8cba90bf0ef442b4317a0aa0c5c83d435b8a8e26bc29486630cae10c442f84a9084614b4000800f0cf61d7c3ae847b12d613bc155835a937f1a84876435b8cc610c432b896b09de26f41ad80f50e5a0f6c42b49bd914a030a4dac0f7207d26ce34f91e090bf151c42f49af90be106a4d6c687256e19741a78dd31bbd26ae2d480d0884f0eb4213499b871602ea39fc3fd07ee000c39f812a932b0ff41fd86330be125ce31f8637026d25b633c86b70d660b244b4c34f01752546597890292830e1c49fc36b017524f63ac85510a5524a622a8ca0924f1a1c20d47cd8f9a0342492c5870a51248e0aa80d1068618dc09e4901928e4d8247ec51101a10f2628a83c88fd31d742c0852e804f009c3f480d891f70e141d780ba91ef040407f90ca80f70a94365825d11ae0eb403d48e380b2181a46ec10101fe434a46ac7452769234e985881b01a215fc54c48d18da2268448185ef06de06f2458c50f031522a61f183d704b6095436582b4914b01540e881c7018209746028370914729bc2c3854909ba136429487390c9922863418b92913f16d428580d0913b45fc34e91729137071c09a48998c76164a43cd07302024152433cdaf230d20e631d81348fe31a848f044d389a603421bec37d03e905be0b781d68fdf344489947d98d3e47b23ebc0f9211d1f563ea82eb13b11f5682d82ed21291f0e3a286fa8f6b184c0954799829602ea3c8c74f0df9168e52185a28f0f071c0bf430987c60fa4184477d8032153c010417b87fa1d74194858910d204ec09e852f022e05ea042c631087101ce0008149193201cc0204077800205240918077072602123a1c1c7026d1c9e21e84bf0e4d1d063a091ac8bfb065429cc5390c4217f23a0c10122f11c7624184648e374d8c4518587066e1d9c31886f51522175406840db8652164406d4719977e371c1f8471386c626ba06dc439086e086410b86b101b62c3c3dd4711829204da117c22b045e02ea387c75b0d8e278a384c5090e03114c20f46678c6e107c28486668deb14ac4a8852e8dcf1d642a680208db70ff43af83808db30fe40048175047a2cd436b430d8d0e107c252830c8daf1144022457b87c20d1c64b41a78c7e02dc28781d707ae0f641ed83b701e603c49a1804f034d157685a869f21c9113608090c6834f143c07980f1089a0fe496881a6889b143c079800b17fe13ba0d3c149001611340d38123024a1574183444d8292002c2bd80d1089a30ec4544021804214aa35ec0030d0119c628385d701a10f7633b83dd114500860108c268cdf00845a3466d80422fe2333c0211845080e010820282e700840b9465f804231a2329c021187d1946010889a8c9f008461e46438042190a0ecc02103b119360108b30831f00840c7464780423292137c02104dd125601084948c5b0084534462380422ea230fc021170918760108b488c0f00845b04605804227722fdc021168517160108bd68b67008443c45ad80422bb22b5c02114f9154e01089408a03008428045498042) (q (ReplayFast.packedGroup 6 0x1a0c8a6880b0562244c9799285126214c44c8852d0b7623e2158c675125e25544c784650dba1f7c25d87350e1620cc395914e84db0f741368689206909b6344816d8d3a1a8481e86a7205d050e02c8679000e056c16f80f107ba1a1407c810101fa0bb4173814302da41e40cac69d0d42426c353904c82db016424183dd0cf219dc5e281950a5a21a42dd846712562224954890f00da07c4202802502da1a747a7419584d60164241805f09960ffc33b85310a9604742049295122616ec446892f0a5e06140c0806f08ca16241b18133073e17fc310882d032a22ac4a685cf04da12cc37b86d30b7a2fa2136cbe718dd09ae02c92ed0bda0dbc08e818482870164341867504be09640f68265090619e43ea9247178a050c7a5416da0f22f1479c4143887a1014488891311061a844978029148e4f94067897f028503c60ad86850cf203e4080826b04da14e407882ed211e495c08d8fc709060164162816d04ca1a0c933416d8d06499c57e8e931192164472e926f23621a5c471926a81e304040ad826d0a721a8c078816d01f20ac44648afd0d0614f2158c0590cea07cc0fa821b043a097c1588a388a7b19e429e416d89062adc33a81f303ea086c10e825f04ca05b4158c217063a064602c825b04b20da41b18a2a82db1a0c8d640f18d4614e40ad86790202064408d80f1029205b20c8c6a30a7209b40ad867901f2040477a8be31eba120c56a82650d06422a078c6a30a7209b40ad86850cf2040408d80f102db3bac2418cfb11920ac2078c11b03d60ffc0058bc526c205b42988dbb0ac2198c0cf81230f02269c07881908f030f8c1f483068d4714e4136826b02b619e407c810120fe046c7de86a314663cf20b6c00b02920494094819d02da0c1c19f81348d471a8c34192528d47099424389e503ea10ec46484351a2e223c92c8d190d2e404427492548a7309b4135815b0d0a19e407c81010a72495c83f922f05da1a0c92986a31e7a10f44f2811b1f791a8e33c8be301d61a848d0453982b614e424084830d0619e407c81010a7b422c08d8fc28a731a0c0ad867901f2040429c923b2116046c29e84bb097e12f480a92650d4628b229ec6a1235a03ac7a1843d19e503ae11980ea8a7314f4350826d03d6056c342867901f2040407e85388bfb099427f81f511ea13e446488131022223c9bb929b00de4a142fe84668a7b09b40f5815b0d0a19e407c810101fa14f429cd0731d0e3a0c244923f02363ec427ec26503ea23d446488131022223c9bb929b00de01b494289a508ce065427e85388a7b03e4080853d208e1a6434e8a3c8a7b09b434281010d3a1e04176926f0a7a46c23c0c69d0d3209b40ad8679020210a41328781023628ea3c0c6f31f1510a627f81f508521efa29ec69d0d32056c136867902020ca408d8a37147509b6135810104da1e0429e8b270d12458434e86a1145e458a3c0c68922ad14f608080f90f02056c241853c8f0319e434489df207114f6344810104da056c8b08e930b22458c34f88e3224512561b783c284db04041368699164d09b6080826d0d361a24891426d82021a5c344878122c509ae07c81010d1228c413590392296282c34b869b22c61e04891426b94621a2402d815b0d0a19e433b867501f2040413692b9092a258434b89490a7a2f1445a826b247e2cb491e848704ca0a7447a88091016490c2f782bf1009258624a826d0d06056c342867502022584382880d0f024064934926f1e92033c243826505da2bbc0364961892a017c51886890d06056c3428101247e2cb4244848704ca23d44058961248512561368a310cf203e40808a410d2e1254839811b1f61125633a87670f0212547e44a4194621a2402d815b0d0a19e407c8101148109b6518868900b6056c342867901f204041368a390d3629064a4853d178a046c45a826b1f6128e68238c5f1f1509b6518868302b61a14080826d0d2e1a6c8ca91ad236246cc243826505da345c21d84fe84db28c4344805b02b61a1433c80f90202252429e8bc5116a09ac91f8b2d0bbe48f42438265248223d4404880b248617bc1364a318d06016c0ad86850cf203e4080869d0d321a845188a39208e46b48d88bc502360bb478b8f8b147f10f44f2c48713c928e608080f902b61a7434c86a11462016c33c8a391476046c51ed0910f06423251dc1011f8a1e0c7e44a398d061a1433c80f9020228dc194909124d249bc5e2848704ca0bb47a4843d09fd28de341821717b2086c51b848704ca31ac21e88d71e8928de46b926494631a248b19161145f1e0c8914a2d8d4246b2158c6890d061a1408082b11e1a3bac60c8f4284d719d4382854918be405c7e2868324ca121c132826a9417016c33c8b270a924b448b049e584ca13fa442c88503e525268398549211922d679985491e891ed602d85ef18f5167606d90908a7b12242a4926b05da4582244d14b05da48fa162d08f178a3d1a158cf0d05da3d1a0adc6890562016c3da80f90202056c52b84890589056e158805b0f6a03e4080815b227e40e4244c01927cd056e158805b0f6a0404343815b230e1a8434d920d0a9248820adc7b502020ac402d867901f241a45e28f2f0d0a488c17686d302363eac13281f51192223c244815b244d12267d5805b0cf22f1479786750bde2a4c537847f097234640cf89012005) (ReplayFast.packedGroup 6 0x447b58483019e43dc3828fdc89fb03ac08080fd09f916f69f38129024a0e3c18383d9067e04d409d863b00aa075a2b4c00b178a05240948125071e0c1c1ec8347067e01049a181350b1a02bc0eb4539843a2dd429c453d820203ac07e80e50d4242ea29cc21b043a364c77f44cb820203ac34280fd220a0bb417184cb08e210ec27ec6a10d3e43ac68b91068997086c10e8eff00160524023845109431a8487542e7894242da072c0e50b120f7407580fd05ce1a84250c69f21e50c4621e869d13ca3dca173c3dd01d603f485b869d2185039634183dd05c603ac342867701fa14ac2a280e50016004418882e7218242f477c90b71ec20bb451f431187ba03ac07e84a081cb19dc29585450a5e182c34183dd01d603f407283110943427435090a2862319dc29585450a5e182c1ee82e301d61a1407e8311218242f477c90b705da03c421e90b913ca1a642ee8f61217e141c06843118cee14ac2a282e787ba03ac34280fd05ce0bb435090f085cf19dc29585310a5e182c1ee82e301d603f435090ed1dfa03c410e90e917561a6c2ee848721de03442838f6681cb0524388863502de0344072845900850b8e34380eb020203f486e83dd21b21a7435090e50d4e42d2162c05d0a010ac60a4800b0a5a14ac09481250b060e3c3088307068e12d2135c4a1025106561ee90b70d4e43ca0b6c80b02b7121c0a1c26511e903c633b852f0a5616ec298929681d703c4265815b07fe1a1433b80f907ba050c075819520e205b42b693d70a5e14ac41485af04d6422484281eb011a2854369880b0ff610ac621416d81f203c426580eb032a0f74838816d01f203ac0ca80f109961a24342808d210a0f7483881430cea1b4c1629089101601644d782b118b50b169eb82b18b121a7484341958cf228cc07580f1099606542c482b1058a1a747a042c5856203c407580f904d60ac407580f102da056c158843d01e206542c480eb0286132c33c89e50d3a046c7e042b181e20654075814307ba132c0ad868514520ac491c92ed0de614c47d78b37090e10243448919229221cc16242b187ba132c91a8677056214c429685bb05c61a248a442e3966e202c16288c5118e263c4ad87dd0f2e1db2162c67903ea099408d8fae832b03ac0a180f107ba132c0ad86850cee4f5c2958531032a48d491c82b1966e202c3b8895b118e2454204847f090e3ebc3448541119a45220cac68501e203ac9eb86770a5614c40a1815b09961a7435082b102da065421e8407122a256c3b8880b24c61a9c8d541959e821a9c78a416d89961a74350868324ba1a9c8d140eb832a050c078815b0cf203e434e86a105c6120429c80eb209e1a24895842904ca046c7c940eb82b603c407c8143032a0b8c29c84810cf219d434492b901d6046c27e816c81d74ae4240869d0d3219d427e92b90d12120433c903d22d603ac157829d1e1e02ec610819d122624bc23384650b760b12171c6890d421a7433a831105c6120c1738683237645a495c84fd89fa10a2188c6830d3a19e4188811b212d0c4633c86a10d4e046c82442e38d421a743418f8d0d4e3f2a0cac14301e20f740ad819505c61a24188869f1f721a0c29c8fb28623120c1ee869f062215a4173c6770b120b9c434431187ba14e418b915311923062171c19501e20f740a1815b01f20b8c33a86830d123ecc83a9197229a120c07592b91e6a13f40fa88c9111e34644bf900a85c7065434280f107ba050c0ad867501f203f429c8311062e232417186892572454c27e81f485c7056c078831712c62324240814307ba1a1433a8689257213f40fa86e122a203c41ee815b05c624ac48792850a624bb4405915489fb097c0c842e382b603c418b897911da12041ee8195028619dc33a80f901fa119c23285bb0a5a14c43b7877110c61e7c404880b05c60d544028fbb22aa3a6c2fe43178cee4ddc509431189023e1c8cd8e271c4a1a2427e911e832b19e44cc80f902b603c41ee86790a7a065429c831102360c5a188c679062216f229cc6770b1214e443445bd8cf216f2188c3110d2e046c82188d720ed16f608d907a8ad31a0c924453d8cf203c41ee80f90b7a050c02681950ad2056c026814301e219dc33a92f3123221cc477853c8ad319d44958931255223ac29ec56903e9065633c80f107ba03e408d868320e9050e07883dd0d0a19e407c8143032a1a2429e85cf05da046c83c45cf8cf20f742dec11b206914f67bd82ed1f6d065634481948a731204173c5310a5e0b862dd9294832b050c078868501f20b8417682e70de60652173cf5f0d3a1a847e7817b1f210b860a180f101f20b847aa869d0d423e040bd8f7685c31bcc0b642df925e11a2135c4cb0d3a1a8434482e1206d050e0a180f107ba132c34280f90d1209ac16f90370d3a1a84170d15b02f6448216fc68501e2132c1ee81430d1209ac07c82ed210a0ac634e86a124c205ec8d3426ba46a0bb48a441c18a5616ec0e0414382b6120c17080f10d0a03e40a1826a84db016497685ed06720dbc17f818484d7016433c800707ba09b400b826b22a20b7c29888690d3a45b2135c0590cf2001c135801707ba19dc15882df0a621dac29688690b76119c498869d13221f848b742df802e19e433b8409252a244c2dd892f0a5a14bc232869d023a1624162c4bf12023f92158c67722aa))) (q (ReplayFast.packedGroup 6 0xdac3ff8b53077a01c2016c7570d1620743c4811706961b0436987630fa6079c37e851310f60fec002800307f20fdc1fe87a9077205f41d08641077e18d44028b25096203442f9805f0b2a16e42da87c702ae1d0c0b8813b112e02443a387970176007c01683730c02065c5068a1d142e287c4e3864b0c06189427c810907a225ea300c9cf13aa27444e589cd10c2180440a862509f21e6a31ac3b903ce21ec1fd83fd02fa0efc360868b103a1bf43ab8789022e0d2c1c2884482fb1b0440e87570ffe23b4306863502fa17ca1dcc7570d1620743c481e70d821bf4289887b07f20ff43d481170d8220743ab813d07721ffc3a7864287730ee43d586ab0f221d1442d47a98b56284c47687a91129284e306862f01a121ee3608bdc908b1d3c05d47918d821a2c40e8757108a18cc3ff864304ea1e42422c34b0d1623b451a83b9108a190c195874f045a1ada2ebc6310bae133406840238046169443d4a0b90e2277e2f080d083c3115c72281e1047a046402443258baa152c294431f864a0c7c05d49db80122ff24d3c4990d1a0f1c2d784228fcf1a3424c88370bf2269a085c7e7021527663ae852e934f33149ef850b0405193653d805d119a167c2fc88370796136c305864c8e7b014439e441d8d1e30a420e9404931f0dbc387497f89060f924b3c30325590f26155805504b20f24063496187c209f40c8440383364c72075c4d9099a006410180eb0806108a4a6c25b1002186468047f9838a1fe41e14667888e199a48ac1491229232e1fe875d11951b9e34886e692932224487806f081206244b3491b84ca347248ac0010085241e0b781368613081c102801706111b9682c905f0a66414a2d1c6190dca20ba0cbc5a3032d23e600d861c91df16a42d58bbe861b005418645258922034208bc7570d162e1a033c3290f7204ec08b806685af1f1433a84630d720b5c12140f381e6149416a821491db1d5c3608bec8e171d7438548eb8032038a466c4cd1d110d861b080570a3e134441b48b58d0e1df2332c19b0cc922c6243826519e21022455c0570a0121c6297852d10c715fc414c54701a1199e34384370cce10d240cc75f0ef90b4e348854d0eb2106c1699326902710f421784690ada16ec20385310a5120460a481348fc33a6420447df92022fcc1c481b48fbb04ec03387b889a7139426945258a1e14923dfc62f0bed1e7e17e80ba8f2f21c407985150dfd038602580e08f0308dc103476f8ebe0ff4975476b8cd2459203ac23300e91c7631a93ec8e171614384c52f0def14ac21c8a910c62182c6dd80d081031b14040456b80a215aa379c3bd13b5190e1c286428d7709c405d83b3077a0972354c5b50fa11a8e35c8b4d0d6918ee16483e907b61b3c21f46218d0e003c3568e4514a237fc2d386130c6e1c240684609888e161421b45ff8d12188c34045fd80a2140215bc609056d16c62d88bb680eb08541fb8457001e10840228515000e02c403a89d88b9f377c40184470c6e03aa2bac75d0a5a14ac2e8857501a115a631d863f123514f60c381810712319a29cc4871841149605c883a89b7136c200447189861c721e9c33f06560f5c1834317802e2604104820b059e02ea188c01717950ac633e867905610b8e02c86c504f602d4158c25b04b2082c62e82c911f506e63368902832b31743368c7c827f120c67940eb8032107c993850904050396094833f04d502be34480eb01f202bc07e810120520f7481280e5205a1a9c350902081cb03f407580af01f2040481483dd0d3a4092057c1950d0604fc1ee82e301d61a1433c80fd015e43c485190ed05da27942e740af8cee19e434280eb01ca04fc1718683015e1a9c07e869d215e445c783910f05da354418840af80162f140a482b10466010402385450a961464057858301a10656072843b07a604fc0ca868301ca1a9c1ee82e301d61a1407e84710a7214f4171813f01e20f7407580fd214643a42fe8c0721e90656341813f07ba039410682e301d61a1433b80fd037214b415884710a7215a485181950bfa43d42f490e9062e14944648907042917f6075868501fa43c417186791016056c2e7cd511ecd15a607e868501d60b8c09f867703720ac407286a70a79149634b82a521dd06e634280e505c61a0c95c813f0d4e374c2bb858308760f7410680eb0cea03f4298854b0a4a03440dc82170d7604c43a48d910ad206542dec69721dd15a617180eb01fa10f434c8f028373086c11984710a7206e429ec43d0d3a3c1a0dcd0a3175611fc24384811ece06e487445398a7210f487882ed214514e677b82ed1e0913f606188b10195132e6af8323077604d2238d0ed087a3c02057c1490a5e1c44057863502dd04fe07282e301d61a1408080fd220a429c176813f21d611c434190a70cf24404265843d1dfe0f4e00583d2899727946a88f6a88e343ac354821706521a74883413fa14e04fc10d8217042a11c421d84cb13ca20647b54471843610d421b839d0d06323435d413fa14e07cc464813f0876345c883847109971a0c880447195fa1a5c87b8bc9220504fe85381f311924ddc46188830cf219d423884050a6215a409f8efe81cb0b8c07586850cf219d408080fd01ca441485390bb05da132c298853d21d614e40f988c31192220c9bb85691dfe13f421d8405027f00a4015813f0b7a) (q (ReplayFast.packedGroup 6 0x7fc34e90e90d3e42e434b90fb04de03e4813426f8fa636dc308860b024a000430341ff8d3a43a434f90b91b6e182c34b90fb053a172415780bb0fca1a74874869721f64c2c000866721b61d9c08080f921ee409c2c39363124a1ab449e8a99086e24dc13781ff08760494095834905ca1a7c85c861d01e6429498089e5058105be2c88d3d02de02f43884acd86522f620e0c481038108ae073822b00812b2e08091ae959303e48254ac78d4241523ebc1010fad26ae31789aa958b467434c91c095871a8483d4ac181f6418255fc1cd018915ce2b985ac92bf257c8c248538c7a214a55ec101220d2aee7ef84bf21f92ae608091b2956b0ed409e4ab38d364772558d17701fe42ca557c5c70b9a4332546c6a123c5277e3ae852d0ca627623d7c63d0f5d07063ae81c091d3161c149484182aa0d0c96a46ff8b2204f22e5ca8d283915d63ae85750bba14b22cfc8e92839138626785ca82cb0e2c0b242138a1a145c10941fd802a026206cc68d0d8607f42cf80d90dfd134626884e08deb1bfc37d80d9872a03622a3c5870032153c420842284d32b9c134816a88f31b2423c847b099e1272222c67b0e5d0ba62a3886305d2282c37a843285270a4c09e440b90761444205844513be14a2556ca9f0a9e18343188c1c907718343098528905f145441d4335866a20bc1c88be09547405c80d883520312a8683a907d101641e254fc54f0a5121de29785290eb221da007c00f000d2a5e24d805b11d614f2546c67b0a5920a62d38828950b10fc12c8c0507b60a2a52cd017019e3d122b2c0151399154e32b865b0cb218bc31b855314b112a606886870a8e12a2284c6630cd21594221c4430a12106a53ec34b1ba514262848e8894ef4cb40be92ce8af3162c2bc4a73888e1a1c46d4a6d919a16ac06886371005193e22382d28797136c1e54585965e2d4a292c4970a4911d657385d702d510c6361805b0c0a11e21e5c58502f90f1e36183cb09322334327859f08ea000421883c683271d640c942cba6c2014c27b80c505963042534c8030ece16b2533c27b17c10b8643485890a620b844ec4a2d926a28b20e0c585038207ea515c9030d9e1c4c5154a658eba1df2524ca91149210da531c21d1425270e0d289c28f5f1ebc65a4a6181ee416252fc0fd21752976243840492cb03f4880440592ca101252dc6890bf517465ac9046893b17742e84493893a124c0684a5981a212e4317847494af127447e4a5581f6040407f90228f031e0405d4a5381fe1132528c0ff213d23f621a84390b1a23f2526c0ff21a9292622780d0948f11fc68c47198e3219b4427c7cb0482058a38cc267109e21446e3871901760d3c4504a45876a0eb41ed83d7190209524d3c6c512f90d8602b8499134e167c2118cd506c21592521c39d068a1aa421b499f8f22267c5cd4a4189021b82012c02503e125a63ab88210f150b3e167896893af003410345f580ae07940e284e30c1a13dc06581d30be9257e8c885c7230d23ee47d895f13ae48fa47dd20d01f64192153c297054e01c447d8bd0947f18f442b4a3d947a1a7c34d8fcc947b3e4c34b8f8e8dd71bac7c9869d1f0d1bae350869f1f71078e0a481e2810b16340424081810202ea2e1c4e30dd502c60008047008202c416585c294774a142408cf090bb217465b84389473016c28046eb8cea015415582590dd61cba51bc43d17e128c600489cc945f00445514a2d92324bca4cdc3af1335287e1a388fa942f09f402788a8810f021c9c246f9872a1be4597406195ee018250ac51501dd284e243826504a214fa506c6bf0d060e9a4ebc53b20e508be117821493ab1a4c9ba49d1809a30224e6c3fb2735272e537847b093a0342270c4e101a1271e2228573086d172e26f80d08b930d346a04397872e47e42e691e4872f17242e591ee849f0e5c127497ba5720a8405d46b38d722ecc35948db976a1aca44bc9c304b517462e880d082df164469e8711029218fc0b7489598a604f2430c04b16a6051c23e4845865204f240fc0190a9e3282013c60f004d029633a80a48d771b445e344f98ec613e21e4c6cb0791168613b86ba8a07140c2d048158d7e3142312c65b0c490ac600282b08f8f1a1c4eb407b8fca01ea338c5e30ce11eae1fd8bae8c3f005c30f473d87f61cf2201c01108051ea63aa8b5485c71a3c17145cf8d0e173a0fec68d03f91e6e3628cdc8f2f1b1c63247938c62322a113c00d044d1e463428b5c884f0d04213474789d210d2320c6411719189e365862682f313040bc46ab8eae207a30fc2230c3d18e63e287550d0a1e241c88b5c87371ee431c87b686eb0a54040403d8a3200f45cb435f87ee236a18cc2651cb90b7616583f3056907761cd837505ba0c640ee835e86330b7418c464b87760ed409a46358c6e18e439546258cd20c9c2c946038a1a13ca300d05d020242322f9c6a123b916e608091608b4316843c941e7818a13ac0f345798af203422cac10120b913e637285370a7647321e8c69b1e4d0dce350907682230dcc8ef8111225d0ee627189a0867b0d0409d4023867a008a1d0c0fd21850dce1b982eb05da41e21b9cb2120690ba617492cc83cf135c0684197877a0ebc3ff402d805a21ea0bec6391681045e40286330ffd04261d78070805b1d5c40e81170d161e241a5802d000a0e3436082750176) (ReplayFast.packedGroup 6 0x12ec449843b11d204fc6a88f6e917b11fc50647c380964e92236c46d0fd61f0c23688b70d3a22f23f5cadd220d1f3634c911288db087c0e081ff0f260cdc88390dd08da20348808eff08823f7434b91030c0e0eac027821b14263daa14ec745053a0a943f592f52576095c13f80ba88db441486682ed220e1a5c881874525ea0a74360868325721d9c3e880bb02c6209410d86fb03e611fc55b421fa15e429c46f820f214207fc3e690b10382234c64490a909022bac46b82a50d962174236872d09761cd410f4aeba15e1a5c855465d8cba235a469c1c115d642ac413c8d3053a1afc3a2868325720abc2c380bb1076209c37d4aeb8d2e42ba46fd0a7215e0b0410747cda15e0cdc107c69d2145070627287cd0382139410790bb0eba182485b80c91605070627287cd09ca427485a81ff15d6431410790bb0eba289c85e8481038242dc58590c1101642cc17688f502b6097c7b0804f0ed214c429d9021002214ac29685810bee0fb446f4769a50a1da43b84b0b8eba0ff434292ef16052bae27287cd15d52c0e34c90be95d7139410790bb07fa42cc56cc0af10f91a961fb800e89cb139410786a50d421fd48cc476ba1a21d1c7ec45a387ee22cc4c1855f0c72168c5cd46a589ca083c35086a50ed61fd4875476b8eba0322352c69b12da182488140a58c42111c05244e589ca113435284e5041e2b64130876b03fe171c1fc810101f6237481183e51aa2120c7b14ad98ed629ae34287c50eaa0fe45d38a6a8e4b1d541378d3d0b221c943d44a6b9a7a16445354ad78a6619224dfc5350c91139610789bf21ba1fcc27249bf8d4a26fc1078ad7214e1284884910107f2433456c8755220a0bb4405815b1ed603e46a8902895b30fe434d8a3b220523ce13288f303e12b5e10787f30d421d741fe90c912da28ee05792ee937f083c0ff89bf0942289e1fe875d281d26fe34186c507f229d43ae90cd01f234f468b9029097610ec6a8813f1ed5267e2a8886892db1a6c35090ee8fe71d7438d47ed80222ff2352c6a50ed6083c1fc869b10fa11cc56d476b8d42466238cc0050a0a1b043ad868314ea210c3a288d504ce0aac15482990ed625b438c934e8d4b083c3f684a10fe61a6c88184738b22345c352847292ef1a6c88147f387f221f23f6c20f0db60cdc4df84e503fe1ebe24082e0838307040ff479d8902267c2988a3b26fe202417281408f271a141fc8b8a8c9f1a141fe93070aa2043c3f68b9a89cb1a8486c420f89ca430c107864f21762b5c07d85cf2041193e27290c315ae139410790b3088e207c2aec0f920411396107869f21aa2af4350933121e5110e2a383f70b0e2ab49b1441b888e1a1c2a6864f10061e4c20d42f188860bc21e9c3f70d1a4bea107c55d041e2b4c3f9820e84c735441318bc4862b0fc465b82668627120c67d426382924fec48a42618202435a107c7af07a642bc861910715b207fc88c90c31be62d9c36584e5221e120486a879d0eb2445c40582ed02b623d47b9825f04c2098c02783f3135e096c1b883e1070a0e24599820f065630e2107c2ed06260c541078a2712ed1e760578a748b1740b45208d5104ca3dca272c58b26c64b5427484e515d50f4e34f90bb0f5e2c0c56b909d03fe2d9c2c590bd090242cc38d876726c6161c3ac931309a643041e9883b05da312c3ce8c4696071a7c85d8ad70f5e2c0a584c6cb07fa2b42581d09d160642f40ff8481218a42cc38d936325aa161c33d87590c7e22940eb90c114920f5c1ec880b05da20ec0c6830718992c0e5718ad695eb228459d8a0c95c71b149b192d515c618fc575d3ed15d52bce0278aec8d171a2c5f24aef81f240a2576c00926412bae9b192d50b0e0e7c31f8a9104ce13ca571d363114a4b522c5c3fd037e162c3ac83b5171e06b2570c5870b912b7e1fc8d5095bb1a748754adb8202434256cc6a121e515ce2b9843695af1a7485b4ad583e6086c6c948bd815e43223d7c7af117a2b4e08090d4917b1ebc3f9c69f0f99147e10d851e8fd71d1434186c10fe61fac57582668f9b040485947af8f5e441c3e1c8b7015e43523d7c6970d3e42fc85d87c321651c5605788b68cbb0a942c5c2670f5e0fc228fc43b114101de000804f029201dc091812927ee095a18fc135194e04ea16bc13b04361c5210cc7c50eaa1a1c6ef82d7183e0cec2c5822d0432147c31c42d79006377c31b84470d22085432e86b9191a14343e6851f094e106a10cc31f017622f410c41df8466114445041ad914206b40b140a587ee1d543e288b305ae077c1ec8341068e0e6c3db80a50282042c42c47f5888e345a36cc01b0ccd05be0b78bd48167003411e8dff0db24d4c36b80b305b1069e5ea8811034e24523f2c8c90a7d07fe0ff810121951bde30c84b083ff07fc37b90f70fca1a9e3ae83fd10d20ca435389d90f7a1a0431987f527e92b460578680959f086c41e40e5803203920ffd0fd03fe1a7487447e5a1ee07fc87485890d3a43f237bc6f721711f0e057876e8def07fc35090e88b931d6437b88be8ae715cc21a43cf8b0e1c220ffd0f70b0e43dc0ff870b21f907fe87b81ff0cf61c220ffc69f21721a5c87d88d3153224dc1e78a7510361ab415781d7107623a42a5892503fe183c3e190f885831d6438d41ff8ebe432c87f87d3020a1c2c0ff90fc84df1a1453a41ff8fa6)))) (q (q (ReplayFast.packedGroup 6 0x37fc48a89a902ed1ca634f90908c571a7c92c45fd81fa03fc36083f90d061ca2167c8a1059e2efa2a4c409252211c226ec0ff0db9112634f915287971a7c8b143b98d42452a0fdc3cb0bde2684549844903f613741dc85490aa71a84250c69b24790f2e0fd88ab0aa615240fd86cd0e0a12820fdc1fb0bfa15242a981fb0c561b341fd83cb0d4202bc4d3462b841a18ac86649a7a60e1d924bbd307117f1a7c912431984ca094418c4729a60e17a634f91f683f71a8432681fa85cf1a6c8f941fb8aa615244d3872905ce136c4bb81fb0bd222fa173c6cd07f60834057930705cd1ca62a4855314c6136c394897694c715242a986db21d5269e2a98549219a4324394c5e925e11526350854881174d8404589008c572a4c24f85ef15562684366814706de240c3c28953197e1ca415a45498a920f2c34f869b0202477431591e08f6b2a4c3da808f0671266e86484db21a125e626d88d18d3644da400c01926c11be634d928a8a931a842a4464d8bde2a4c1b7890306721be446883bd100115ae326856a8a9304042a9899b0aa615242f78a9306de240c19c81870df207244684549a19215244bc499b80b6432426d89798d3643421e4c4e3079207922c2cb5304b60b1c15a83d70b0918ae1fd85d30d9a22cc315456b8ad625e24c2c0ff229525e6292847491fb452c26d869b22c123ce91188b32449237e5e28f448ce30f640eb462b8c562614338485d9f4a22cc7d14827922a2f123fcc0fd1e491fde44188c300c9154e35085528fd703f48f847318d3642320bbc1770089154e07f855285bb0b7412c464d8cd2198426d864d14e629b46ef45e380222732107c6cd07f6083a2bfcbc520c90d8602b87e706c1018603087308ad713642f18c78895b3e748f891cd14c63c921e5c7670ad507ee2568c070ebe17a436681fb0afe0f2a2a9c69b0aa61b7426d876b81fa47ca3b2c69f24811b7607e91d88aa70fec36692990bd21d7c36d8d9f180e12b436e84db0aa607ec1e5ca770c2a20141e587fc8dbb301c34f80fd0b124782107c7f70ff21a020e0c055055631f20adc48318d501d634380750432377c2e786671006142400080150af2181c0998da8828707040a1846d0f061b74107815b0e2b1a640809102841f07040a187830dba434434c90c882871dac41381430fd5056e08090ea8287209c0ad81c10e2a07fc107814321e6446495c86992226032415286cb055e19741d58759221e086c21f9117009e202c3b28f7282871c543b5820f104e056c0e081ff2572217406482a50d960abc32e83ab0eb210fc027869d21ea43c48768f6705da202c242814290bb209c2c5420f841e209e0ad81c100ea1dac38a8ddf0b9e199c4018001002a181c099850d08362af407c869720551dae0e0815b0e2a209c3b5420f841e42ba413c07503fe377c33388030c6e000400a8607172a435c86a8efb1ec6434441a81330a1a36a42798fd9083636dc28780cf155e2a9a099caf9182a13540c5813309191c5638a815b0eb61b3c6cf47158dfe1c543b587eb957a040456e47158dfe1c543b5d0c90d3a435237fc1c10dba07040ad86cf19ca25f4286c9ad1bbe199c401850d000218dc30384f28dbb03741948d3d0dfe18fc9f946a793360e063a286fc82b71a9c0ad8381038204043c1869921a11a9e0ad83810382040406d90c88703056c1c0869d15a50a76341807b053a2fba226c365045d0e060ad86a72332056c226815b07020704413880d15a61a5c3f586cb0c0e0a9446b83ab009e217410d872d0d5e04048678efb0dba1daa406c233180620342288dff0d0a323435b48d38e8e2cfc3578d02904f056c1c081c115a60fe4a07865d0fd71a5c56d438182b60704367897d07f24a641c0880d0202433c7ec8efb0fd6435434b90d08fd7181c1d5804f04361b765098f6287030e0434b8ad287030fe41c08adb053b1b3c14e46a7a13e056e0ad86a70382036c87586990f06440a353c15b038211b62c486a6843f21743964201809e08020adc15b0fd6056c10f90e50d3a436210fc15b08da087c0e081ff0dba43cc413910f0902234c7ef93991256243c6108f0704660eac3e648d389821f32413c1ff21e6070434c911308320a944138f73180604fc21e8f06904f12ec5d68aba8dbb1b7434e83fd219243b434b90ef054a300c77e84c11fb60eac10d8a1301f23d9c6a890248dbb0ff4a07865d0b171a742de415b88da087c0e0815b220e437436e91010b16181c15283ab0982013c601821b1fba3dac5098efe8dbb441c1fc940f0cba162e34b91028583134c47e415b838211b410f815b21ca1b7488781ff22320fe457e896312f20b0488b880b03f2162a36ec3f9134e503c32e8fdf03fe444c261881b07f2161c9b192e50d5a323c21d88e9027e35447b9415b838211b410f81ff02b6439c36e90df0582438c405869721c2181c1d5804f04363d943b2c48511e51b760e08697104e43820adc1c107f211b410f81ff11a60b0434b88df09021d9442e815b0c0e0a941d586cb009e2bf4396821b1192258c39a853f0dba3dd44058f7082b7444488a90d110160bb43b4815b0a763dbc6a8902a8ecb085c46b821b222243441768afd0ec9237e88690cf22160bb430383ab009e086c7b681f309062ada469c1c108da1a5c1fc940f0cba269c40d81ff0b0e4d8c9728ae30d5a) (q (ReplayFast.packedGroup 6 0xe4c0608185086a10e42ed844a8a6b1a0c29a47378016090439b49a98d422aca3b2c6a10ec9022604484ad00e20dbc1e1826d020203e439849778d42218608080f920e51b96080886086ff0dfc15683a8811312b4038836f07861b3c04483f70d0e14d69838a7681131a8404444f98dca13e429a91f4922b36048f941cd91564792044c4ad0672240c038836f0786014c48a8ab307f2001c00e8089039a06140bf85db0182292421a844b889626aa48ac4ad00e20dbc1e189030d9e2acc0298dff13b603043898e0a91db4d8408e890090d7337c3efc9010c2e1f7a430c0f920fd216e676844707ee014c0e38a690bb614f44808617124d201610686a117410b2e0e382ca839b014c2f381cd03011bb637687fda0fe03e48f246ed81f6040482b44ad8d4212b434387fd0ede1d7c0fd82e910b6050c07b86ec8ffb1a84256885b03f6050c07e80f723b2173c82c46098b9e1282256c6a10c120cdc304807110b607ec0a184ad01fa2c6c2f4460983f6050c30487fd0ebe0ff440281bf01fa298a402c0fd15651ff642d81fb0dba050a0bec7fd02fa2012304c1fb028603f403881fb10b6475c304869f126e28a458d92588c1307ec42d869b24aa1d7c304426f8eae09ba42dc1fb109303fc0a1481d828e24fc430464b84da3cca085c3f90ba501c635080710c96042a3f5d241103241ea325c1fb0202192c174869f01f205de3fa81768e33173c83f464b82021a1c1fb869f01f2192c3ad85d30ddb1a6c91e88b520ed192e920907b08e71d7c45a41778b9e4242038c071021607ec0bb814308e61a84136900907f202bc34f887d203111ce080810a80e307ec0bb814300e2042c239826d02024e9c0088a250fd511ce038810b03f605dc0a184730d9e0dbc48183391602051c4a9826d04be040405780f90e3207d472e82e50d4209b4367804d00be1bb4325866502923cca38cc8c90d424ddc38c801113a20eec05d8a25029648ec9a0894a8e33422c57e90728ddb1c6477a46478bda4f5c3b78589146916160e489d088e707ec0bb814302160404367826d0b09115600893d080e3042c07c8070834f2f546ff8451122a26a46c94071821607ec0bb814300e209b435086cf020202bc7d88a750eb6069a038c455021607ec0bb8143020202bc03886ec84db0164136407183f605dc0a186cf041a11cc03886470fd71a84906464787f225da038c20d03f605dc0a1847312060ce412f80590d9e191c32586a100e1192e1fc8bd5260e1a7c7a4407180e23cca323c21d04a101c600581491932192c120864700e2048a376c6cf015e083423981010b0b1614315c6a1245d1616057810107f24c1c3154251890609440f8450b8d4241c222ac10b03f605dc0a1869f0d42040405786cf08aa22dc1fc9307212111ce2f6876f032d115602c907304db0ff413643bd8d361a84908426d84da001a085c1fb02ee050c536810b077a1a842c2833906de1154239850b0bd116161b7805907fa1d7c2f6886b0636093c0c24473a3e21fac8ed44558672097c481836f00b211cc285869f23c20fe443592070b0a11548e9458581f614cc830928517aa246479588731cb9142e12f86c70eb6367c230826f0f3a4722239c33906de476c1fc886b08c21a7c8ff44618d8e1d6c4218a890dd9115622389ad0e4610d2219c4730ba50ef6350810b03f605dc0a1820d0d9e01641b78903067216140cb82c704fa17b415a83d907760ef44e88433089f4f048ec443387f22bb494c802704861ffc33b875b0d461aa46e986b7191a10ca085c6a110b61a0c3b7810b156e17a21ead29308c90b3e34186c1103a1ea4476846308c21bea085c1fb02ee050c42d87450d061b0402c836f12060ce438f82a9059e042c3cb844b089e03442ed8823030a1bec0cf83d482171a0c3a28b0112060aa419c871f059e2a9c21d86c10a16235442491df15764724085845508a61bec25380d09577097c07d857120aa086c10e8c991e412a9e360802d103a32c437d450b8a1613bc2f3863f17bd216e3508aa6832f01641b78903181a0ce208bc81d0eae1b041b78903022e1ffc0cb885a946b28d40be88ec956f1a0c360875b14ea1b6c8ec4aa78d061b0453b875b14ea2aca53bc69f0d36480a0cbc6c10eae20740cb4a6d8d4229b40fd869b23d2475c34f847323d929b60fd869b23d2475c1fc85d30fb122ae07d905685e3130c23241778d420bc40bb81fb1155269e34d91e8915703f43af88ab0d36269c38d875f07fa06fc45a8a63a392476c525c48113670b844d949a78ebe1c6c8ee48ab8ebe03f438d91d68ea31a7c91b46098e3648ca178c6a101fa22aa174c6db0ebe367c3438609088e1b1c178854d0a8626b41748751254e200a455c1fb02ee1d7c38d87f981ee41523f5c75f0e351c668398af31eb91c3e3368a4b01751bb6421875b0d8e1c3c3ff860f106105de350817689bb1b3c3ad8683037e1af438c417781fe05dc36e83f909b91b5e0048dff0d5a1b5c31b80e909e5137607e80f71aa241620bbc0ff0dda03fc26e817703f61b7431087eb273e1dac24283190ff11dae07e91e48bfb1a6c93244dd81fe05dc1ce80fd0bd112b634d876a873b1d6c1e9417782ee13720d3c69f1f9105de07e80ff1ff217f407b80fd01fe0fe40ab84ad20b21b3c94c84511bfe1ab40bb839d034d05de5ea800b08a2) (ReplayFast.packedGroup 6 0x35606a8113066e087c0598689004e10943cd86a30bf61c8c3ae8759096619544e48a291f8249747a092610ece2a449b180cf090e202c07787fb09a5272634f89c88cab47bc07e85870ece4d8c0ff84d3064a19523cdc113004e472c2c3876726c6134c07e80f903fe0c9483347238d1217ec37bc6cb0e8a09ec3cd930b09f71bdc37e4113804e044c8f4870b09f5044e013821f0e46044a3fdca9d0ff618544924113822621024e4c027043e1c8c9b191750e1646a43b385870d2e469426980fd01f207fc1929044908303f40ff47d98e16404a10fd331043d195607c90888c7f03f48ba44cd80ba2f521e7c4cd260507e632a81f8843f009c31f84db1082087c8ba870b0fb1087e31f870b079e19ec19b8587043e10da420c63f09b6009c420870b01f2272c84380f90c7e136c01388411392272c34f90449397161c54c89ca93932104471863e908318fc26d89da8c7f210400088930c7d05b6176816c8c7f161c1fc8a9126c613cc4e4863e912700042c383cf15224b949b1867b09b21aec2f58893093918fe492863f17b621da517c70b14ed287e3ae8680941703f45b349d78d2e44e24a6c6a90d6921065ff802707f21c2c003884100b2276a491c0fd108347a427dc69723d913961779128851f40bc176904c81ab03542c38a9909f50a1e25d843b027d009e19b870b004e0a1c53b845f050e009c07e820d02262d9a06ac28f0b0e2a44972936309f6271c06a8da90c7e110c4918136804f1c2c570802709ca0a1c22f8587153213ec9b184bb25ca10ec4a644e595c2139407c80fd050e117c34f8587153213ec83789cb21c9139627280278d7e009a272c4e510820a1a4e5c3251491210607e869f25ca4d8c21d84bb027e33cc240910f18563f2a3f9c745135907be17b81ee89cb0cdc27246a387f24bba272cae109c919c634f869b22d5139622f87f309ca0a1c106845f0e3619ec0138113028603f453b4027a6c61d9c2c3868307f21d14269883b141a205437d8395004e249227dd36325ca161c14789c701aa241c22188410ce20552272c45f0fe61394143820d08be161c1ee876715224d8c35684f30c7e4b5409b931306860cac1ed84fb0d45139622f87f309ca272c14349d58d3e44e24e5c58725ca4d8c6ef843b0976253634f91ff19ea474a272c45f0fe60a1c34f82870b0e083422f8ddf01fa03e427292e526c62a64524843b09760c9484b8cf520dd228e4058a408f3f1e7c10548938b6e241a438c7590d150a4e09f8fcc80e701cc4eb42878e16117c149872310e20cdc14348718b0e4b949b18767088e45c407e80f9216a4104089832509a50a1e6bf845f05261c8c344828725ca4d8c25d88710226111c8c590b522e2463c499919090e30f3c33d8ae10ece4d8c2c38ddf09a6462441d8892850f117c149872301661a241ff88710b0e2a441e792e526c62b84089867b09e636a44e4863f124a21dc09b801715f6082435788a3050e12c462048a3a2f203f485e487188be0a4c39186890b0e0f3c9b1876715c219ec269883b10e2224e3a288150df6183c4924871a2f203f407c90bd064a4122391c0b30d1208a4617861d002e1c2c10a881b25724d8c57088e90fa2224c39186b481670fe400680b3000d0a4e19b829289f30ff4556440b8eaa102a20fc3ff09f109a6134841e81b3126406c432f809a28ba0eec32f03b903ce28780f28af70d342bd46bb91464d8a1b0c6770d7508663468360814b086405248638a86218a19ac619066920362f58a968ed31b0c4e5459f8bd6167a115c0090455064e1fe81928e8f0ff44ea460387f22dfa158c003056117561c98c708b930b2450f407183d601c22acd1eb0eaa47b22a3c6cf1299102e3448b4e80631b2c018440780b20d7a149d33105250d6e301880285ff26b453992a707d21f42149c29308be0f3c3ae835b0226050c07e82fe86b7161c21b843b087212ec3b385c905260ff42698407223646048b8917d027e3e0c6a88b7d207e45e4179853b06b5101e2c387670872134c41d85c908be03f407c81430baa0c944929051208241348178531102a0bb4824835b90161da217fc35b22f50a4e998881b08be0ff417f81430b0e0f3c21c84371522036c356867b097610ec10f8c8f1392101c14989251aa214c42059007027e3d4a10fc2a50756235c357821e880f161c21b843b087212ec548845f07fa323c4e48293124a3544298840b0a8e101c489892f01fa48142388fa68a8f03f48ea440b950624ac487840701fa077e0ef91d085ff117c1fe8059000e238c2c383cf08722a4495c867b09e627240c881cb03020bfc49241839416175443840d58b0e0a3c4e3840b0a8e23a431f80d482271c6c3ae858715224d8c6ef89c909e624940e5887725aa04dc1a1811306560eb40c144e98d2e48221adc69722fd035606a85d506b5077e34b91d2818f1a5c7ff407f83be2032018c3f911e213a43a3805505562bdc06382590a2e00c403f855894c713547444a2580aa2d4a4edc0fd02851f7e2f692ed0a6b23b43ef44ad81ee4172225c0530d4902269b0884880e31a8403884ad01120dbc1e1826d0a6a12841fc844b281e1d6c5b4444b86721fb422589508a6b040429a49ab8c821ffa29ac6a100e212b4044833912060dbc1e186cf15660fe43f6844b0a6a2cba225c33912060dbc36780530e26))) (q (ReplayFast.packedGroup 6 0x10e4089c607016f000433340758166007405b86670002132c33380151bbe200c22f81ab026e01d40898af914c6062c0e3848c8227377c40186370b9e1a1c223801d07f23f5425b835b09e60bac49381450a121dcc3bf87c50ef6503c0898aa318c6405462786d518c101d622f8137097606ac00e814300ea04cc80c90171266406a09bc68707f21b3c220887d04de143205bc09d01661a1c223845f003a173c6ef84350c6e0d6c27981450a121f1407c90910d2e4232059c0b708be007405980310d9611bc8c38fed13b604dc00e918708be02bc07c83a51f164c2c67d80cf1192258c22691ad09f6097c0f8851f1be913ee3a284fb14191136067844c826f11fc24184811f1646b405ec281141902ce00e80bd08be06ac0599187235e3fb44ed8767026e139e34b91b2826f00742c88d171a7a0c3c21d84bb0fda04da272c5f10c2205fa05ec45f003a02cc8c391af0986276c07c83a51f1604fc34b843b1a2e46ca059c45f0356276c05e80b2850f345c1438d3c89ab12ec09f40bd87d602f2265c0f906be411a237c45f08a3238c4ed40b7803a117c0d58f17016e276a221c4fd042910e607c801d0b9e411a1d2c01d07f2046c8234337a11a0e9484842c1803a0fe408d908a84970b045064155874a46ba05ec24b003a238c19b80bd0872055480b8af915fa086c3f24439866e007434b80db00b24064118caf90546071c27e40bd803a238c02c901524ca2be4151821b017a232434b81f124d2097c118836304a90cde47183f91aa2007407c83368497007405b88e307f2027407c83eb0496120457e8963015e10e408d844302aa2964226ca1304ca086c36f8df50e6a4fa2221c481003a1a5c178892b1112246c06d8fc88873007419b43eb80b20f76362871f06ea25ec1f54337a11a1a5c2ce424b803a499434b80db24d102de00e88e31e8a1a5c06d8f48816700748c3801d11c6488406d8697244900fe01f81ab0092114434f8d1723d9012631080b3035600fc05b814304960f74024805917aa344400e807101f6418c2e381db0d3e107c53590608093012419b43dd84960fe45f1805917aa38a2125c01d239a00741fc8be31f3a120c02c8bd51bfe12ec232892b121e102420f824b0bd100fe059803e80930164863403f816e050c02c8bd5007e01249ac433797aa4efa01fc1ab003a45dc00e81ab016e43344718337007e47da19bc1ab003a1a5c8f9433182024682125c3f90eaa180c34292ef16c908ae1fc824a835704040d5822b00b22f5400e80f90d5a164439441ab816e06aa192c47d144908ae024822b02020c9208bc36f12060ce43678117165e1c4c41089aa864b007402c8bd5051303e4823422b8092007405b81af820242ea0d5c0b3028505be00e8101230d055600e88e31f8900fe68b883d065200fc6184137827e3e2a03fc01d2246238c8b04049809201fa07ac18903c5030605d82a11abd02de05b8b4b01fe03f405b801d23e6012434d9176817f012c3068611150d012635684511bfe01245ec40bd803a0c4c7e140b98d1e09ec10540b781fa01fc07f801d22ee02dc0ab801d01ee05bc82c40b7803a17a203fc6ad08a237fc03f8bd90466300c09886d7035d026e1b582a5089900de07e9176806b1a5c8d74027899608ac05d401d8b0e009c5e18037003a00d40ff40378662161c0138743087210dc54884e70b6e0c940684035804e1c2c00e8587126e248a00ec035004e161c49b8a2f003900d6013870b0662007410680350b0e24dc5054035804e1c2c2c383f9038e014c9b087430f460d0c19583db076a0eb406580c308de135407a401d806a009c1fc936f01720074013870b0b0e24dc51e9363050e4b9201ac3310172007422f8337004e1c2c2c383f90e361d9c9b1867b00aa229496a813711d20d0c3e18572803b0ffc013870b0b0e24dc21c84e7006a16b43b392b9149220ec59e8037017a02fc00e815511d2132c06080b7042a08b405d81ab01360a248ff869723f502fe2c38037004e10e42738a49126e10dc21d870b07f21f0c2a589250b76262c7d286971f4102f62c38035006e009c3b3843909ce292459e883b086e10ec384867b07ba0fe40038bfd017a02fc47482150a961abc49285bb0c1e262c37d8f9e806f117c01a85ad004e161c3b384e4806b161c21b8439004e0fe42218007006e00d410a80c1026d110e2c384370872009c05e80bf026e00fc10a40b98662117c01383f90172149c00d93cf000e110c32a455d81fa157232ac587004e10e44e380bd11d1149e05c8331004e1c2c2c389370a4e16b62c38027087218743b39351002e03044744573948a0caa293d18b0d2e463a05cc331004e161c49b870b08be02e43b381df08be009c2c384e5a6c616b44ed8325864a0c3a20dc0f920810cc62c386ac85d312047cf42d3a7622e0a10fc1a3030901261198c03026201220c1c01316ad02e617480271036298c2238ddf0172087c0c1852705a50a3e1f8885f11a9087e20d80b9804e206c05c417d851e0bac27240b994c6111c6ef880310c6249c05c857282272e54429843881ab1d7c9eb85ed25da1b04485882302f902e625382fe809302e40244027804e03541ee8587043e02cc3b3889315224b9445c849d01a2241c492854b15f60cc410440d58bd6016c94086ba804f035401389c90fb103be9eb85ed1469) (q (ReplayFast.packedGroup 6 0xaba180c3010cd50abe157810107f2354401181151f790abe08082ae85e3051c00889030672066c15082950cde1e6409142af9f62051c00889cd01fa161c0a18295120508be3138586804f05243e0802680d31db407e8101015e08bc1fc80f5171601a408ac0af07f221f41f78401014f017414a8cc10ece161c23a85d706ca14142a340698046017c3e986ff1e7a404492b890306720dbc47180cf05da0a34150829504be19bc92a81f501da230c4648a7925b6223c05580a700d2131c1bb8114845f43ac906900901de240c19c922f054a097c241923d05e2033449589e30c9503d6266803e8137029c246806880ef0a9410a817910fe1b3c157843f013608bc03b825706024c02066c1490016120c2618471027e24ac21d8889121e010c20480cd0a6203d4035476d81fa1dae13682c50285152624185488983120c4a444a5805600bc03384a508da019c9e740578d3247ea017c02b09820074130802b0982015c22f802e8e870ff43ac88ac8e4701f48a745ed8886453a2c1c0fd21e514f61fe93d725da17b40e3853d0b0615dc476886b10d9098639182608e7f1a74930402f803a00bc4ed4729977648ca02bc4c100ae00ac00e8729028603f430691d68e53007401740578056015c00e872904c309848f04729803a1c8e34e869723b9015e02b801d01fa08b238ed21900464732220c1012261087e2ed82bf043d00ae220802a8e371a6434e922a8e171a748fb47098d324882380c69924a91b7634e91ec85470a8c8ee45818d321602316c69923d1183634c869d24bd16760ce818484c31a64901422d84c208b22c5c44322c100ae015858b0b3a234c3068143185a1dac01186d68c1b29ec2cec58b005616740a184c1185a188436e439781fa0e5a2dec0fd23c1162e2ce802b109109862c587cc846303fc130422d8b7a43ca015c02b00a608b408d8bc504610f1e1e3913288df1a648f9430f88de452a151c69723c108b633e897c825704ac305873e81271834049408580464952015c02b05460fbc260822d185a021452a87012795021602a8363010900ae015859d098230b40a1830f27961aec07c9073212641fc41f909089db0404316430f94aa00ae2ce80550546130460b81c712d6030c28784ed0cb218c431b802b01be0c3a380c7fd00461aea36bd1f30d771a5c8fb46ad8d2e4182351c69720f5195634e90608ca7037c00480408a1b0fec286465181f203f4814462d81fe43420fcc1f926bd188634e869924d917e64a686b68bd304042cbc0f92119160634e92028ad704048f044f3a7864f22265c1011581110e3838442891b062460541378ad604da221c07d06b6007497b41bb80b2007436881bb09e616da1e3c02322ad08b657c822d0b0d08c602c823080570164015818685ff200c4668ddf0f8e1fd43b383c705fd0f2e554915283570ff46a8407d8d3244dc1e5869903561a6489b846f01f240ec0bd84ca805f4f3c02c807d038e1234221802f15f106ee2db85eb037513ce02e86c50e3e0fd42f5941d0b2e319c0c0856909e912a636885b6894b0ff49dc430d80b21b442e540218eba00540108543061a27642f084a9094a1c02186c58109e60c32221c2a3088501f60e383fd26c230cc246850f00fa13b42f089008b9717ac4ef45b9802a31ca2dbc5eb07ea507453784f50cae15a431b880d030212e40cd88768b5b0dd42c3459f84e609622cec6d112f915162a28b2e8b0f4ae406045478a8e1d5c64a43db965e0a2c19983db06e115ce0a8857d0e85084e41b85f901b2084c27a45458da201741eb83e3056a3012077c7b50c99035e5738c790bca149206ac0ef01a9022e49089351232204a02bc3fd2772022c06b805680cf1624194883d1656019a29ec3fd0fbd14d62c480dd06ae1c7442244d18ca614ba02bc05707fa17ac0e3853d0a6a172a045c3fd0bd6022c4a340678eba1624033886881af015c1fe85eb0a6a251c45785290a5a067c33d86508117022c0d0859f01ae15dc268452780b62f1228fc69d225514363618a8089fb117446d42d786520b5c41e44f388a620a2272c17b0871132e34e916a88df1a6489b86990b7110e63ae83290b121f721e5c0fd21550e9634887590ef90d6e3f780f9020240e2160c69d227106d6080912283571a84893418b80b21a92040c66d010105de2498478828b0fec5e24133893a02ce2a28574810b2fcc0e3808509c901fe0ce817e80eb0404011c45f003a0fe401180fd01f2050c81c80591aa20d7c7be913f050e01d400e8023079501d600e802308be03f40a1912300fe019606d869722c500ae1b181b50301008e01180f900ea007434f8176804701d400e83f9016600c407c802320063f546a8869f1ea20a1c80c402380ea117c0d580b301f2051410e80fd028602bc099869f03160fe436588b3015e03e400e8d171a7a18b421d84bb027e33cc23f848100462df41604023843a3f1c7e182ed0e8a019437d88c3118e2024441895b0eda008c015418b8d96117c00e83f921224c2c6a88fc904a2284c12f84fb24d104ce03a845f035602cc07c8145043a1b2c00e83f920d235447d580cf117e1e5468b813308760bb44428028828b00741fc8f2f1dea3544775869f050e3d22099c01d07f223ca059c07501f200741fc8b690d3648848468d171a7a354421d84bb027e3f1203ac0b300ea) (ReplayFast.packedGroup 6 0x1fe7fa91e300b2181c8ee80cd23ae171c13080dd051a0a540568587036e0d8c03f40cd80b2101c8e48ff507f6178c5e28f991e42033424383dd23b5033606786d125720fbc0c8828d052a097c2c38d190e26222c0db89a281831974151400f80ee003c07e8fdb01f23f4c080900902f6403c02c86070d2e4032013c3f70b71003e01380cd00ee03e406080fd0286045c38b80f907fa01640078bc50c0e15fc83b8f5b09060b84351411787fa28cc83840f38e8a1afc506890d254a13ec09c865b051d0336060802701fa050c05780f907fa01dc06680f31aa2016408b81a90c0e01647da835f2422072c1ee92448397120c48d8c59089906a60d4870700b205ec1ee8ba48353130c0ac869702f63ee20acc9a527c6246a08bc05902f6181c08b40f381f203f40a1805901e641ec3038158819b0164838817b0c0e1ca2013c0c100ee03f40808861028648bc0d48059080e181c5e2920d247a19f406680271f6106a603b81011e660304917806901fa050c43080af00b2101c303920d09e211d491e81a91f62068c08d923b0cfa120434b896119e6283c92081cb08761f1435941a9819e11c434b892d24824b6c60780dc804f258401340a586ea02920d1c011009e1b141ba828118520cbc4e1893a82b31a5c83b410d8eb213440864113854a066446b83ab084e0cca060c0c100ee03f407c8113012e178c81241138bc6218204bc0970da201442db941d0bd605e40cc808f0301030603b81130181045629a822c822704041fd86d10e8622cc920807b0d2e48f2079c43910c1030608080fd00ee0174060835f02263d9c0798fb0822701a403b80fd02020174060835f02260fec5e280af0576056403d811482b302bc15d810101fa1d74799920d21d60fbc95c883d05420a5410d80bb14261c7c91d411580ba1b443b0811506ea03b402e83ef0b5a0a8447f871f10aa3bf487890f321de033c176883514fd04562db90f121da05b486c411380ba43d492180f387ba031e02e86d10bd629bca0e85b7097205e430d8180818301ec07c80fd10c206ec812407b8d92017415283ab00f64aec54240a58f82030203bc5d900ee029400e829c814b136c0634077834606a42ec801d01e601dc0278607079d01de01f801d0bb23c948f283f900d23e7406780770e3a120c05291f311c61b2c9858105155e105c54d84b30cba503a052d1e50906033c26184710d2e24b449591f725b6222419d80a912363464035815923e2097c320814280ef0074089807723e6029435d40f3834606a42ec83f903be03cc0278d510c0e360407d80db0d5903ce01f85d9003a01a408a84b701fe050c47191e901e63e8225bc0690bb20454383869701b600fc00e91ed1f4a03ce2e380cf0906262c21d8437086a16346d484b701e617c454d44019f36284c8f34115807e3c8c77381150b8e120c1f286971e5229ac79541df8346176420080ff0286238c06d81de880317642e7811300ee029427480fb0d59068e2ec801d09b6068c1e7c54723e5068e2ec83cf00ba0fbc200829509b216cc07f81a3133516ce20084d907de0a5402e83cf0d2e036c07f81a321a913a607d80ff0a0a417208ac03f022a3c9a0d4c5d900d206a400e91f901fe050c47180db09d248120d4c40109b20fbc14a805d079e00748fc80fb01fe418c86b87670b0e03441b181a90b6517662ec864b00ea0074080845124a9192e03a85d9003a040434b80db24b1190636281908bb304042ec840109b20fbc14a805d079e136c00e80fd0346440a2ecc697080213641f7829500ba0f3c00e80fd01b6441c0d1c7670b0e03440d183630b6717640c245098ff24322063c0db018e3fea24cc05b17a9123634b90d4835b08cc0d68bd8858b0e2449d41cb89122414246413789322a4a08bcf370d2e3cea053ca8f1a310196032916080ef00742e786871bbe200c2848c2480d301a405381cb022e47641fe8ff5225e47243b581371e4208047cc82c523ae09b407b9055019a01dc8ee4137858a475c09b8f9907fa03dc6a89054826f1d7c36d91db145a224448d4117a3923fd409b91d70c82192c79080ff2192240c1528117028e16cc130411792060a948ee82a106721d5c7cc81170a9214c433787908c971d5c89780ff2192240c19c82a504be03ec82a82f11f32045c56782508c83475c36791df0a66190479080ff2192240c19c836f054a0a8414a91dd0a923e640a38201050216cc05d867f12b22192320c53323ae03fc864833904be03ec82a82f11f32120c3f08d18839701a405381cb23b21b3c2ebc75f1b3d072e03480a701fe432402c80fb06be415209bc0ef24e1029e0348137003a029c0e5829d9ff20a7408a8ffa853b1a5c06d8ffe8397029c01f801d039647341e38f250bae47cc30383ab053a013c10d91f114263e722ebc01d0a8f036c35d41cb814e045406d86cf04de029c07f814300b2240c19c836f05420a5495c87670b0e28ac3e8821f072a19040e580d10ffe19dc60f40a788020fbc06d80a68a0b101c0a1411591c62122034c06902291336080914a822b0454080876d2295045600e811506ef04041e342ff89b60bfa034c377022a01a41bb84c7803a03e4080802320fd0dde0348376891b13c44fb847595d2402221fca0714590dde3b6886080d301a42e780690eda040420382af81fa43aa034c76d00d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf141b48a3e8043022c1f581b7026601ec007808b0262037425f802102b2015a010c4250d3209840108fa0826701ec099813083bf139413041338116016409986070c5a003a0e5c28d152904c6007813100f6022c1f588e3097e1a648fd80dd02b233b47d041bd80b2240c1ba871f12f504c609881b791c6022a0bcc05b0c0d04c6007807b01161a648f991e900b60d7c6c040c782f218b203dc07b0116003c0de80c682271d14167407b80f6022c0078131036e1d641fe80af02264bbc05780f9042612fc34c869d039624f408785510ada16ec234892d123a10bc0ef843d09ca3d320efc75907fa077c38d42138eb20ff4348877d0a9a1a6497680f90d3a1a04365875907fa42640efd40f0351072e2729098836f01ec098875907fa022c00780af036e1a0436584e50c1906de3ac82ba83531f143ac87890c720632098c07b0116003c02c82130c0e12fc08080f902621a640db4131897e016408080f907ee04c431087550d1606a40ac8d0b039506de91081df036d084e045805900f6003c30380af020218843aa82bb0e01025e2b682d680f701ec04b808b001e06f6212869d11c613945cf407b801e025c045807b01f21a6425f83fd00b2181c0038067037a084c0bd811b042a1a7421e8292842b0164303871a84271a747a641bd80b2181c1af817b8d3a4262089c1570ed501ee007808b00f6025c07c811305da05ec1fe80590d3206f4109811b0c0e3efc90d843d13ca0f7492d4213880e022a0dec607210505ee779805902f6181c7a086971e7d044e07c908502f61cfa010c6870041036649c896e812f003c0458097018f040402c86070225025e045800f012e03e408080c701b21a640de88e303bf42347a282f1034602ac93241bd897e238c0dbcfc51e8a01640ac81de81b301643038708818f040403d808b001e01643038700812f0fdc0458d0b00f6022c07c8101012e003c25f810101f2022c02c8131039605643038059001e1a640ef4097880e41fa03bc53100ed01ee045800f01b201ec2128097084a031c02d83dc832309140c341138d32405a03dc19105da0364045805b001e03e408081b700f60fec0de8699022506f63688961045d044e08d908c80f7040407c805b022610f40de869900f6077e1ee9264837b279434c807b1f89044e02d83fb1dea044c34c88de836f044c38441918116016c007810102261a64935417982f22aac32641798c9a2a4c24f89a10bde1b340a3890306de1e1441881bc81b3022c06c81338bd623ac0dd816b02f2203206cc00f01b204042b2869900f6405a06cc00f084a022c02d819101b2040409980f90353101c8454133801e022c099810103520bb402d856501f202bc0db81cb880e3d720dbc26503ea232444786991a3211fc1348019022642320d4c4070fad0646549849b0c9904ce02d8131820203e41af8ef481b30364109411d8a0e04cc4ef40e5a3a247a4055c4bf087a33d2045c00f0156022c0a1805d0d32044c868408b8116003c05580e501fe3fe4236881681cb02ac007805d0226038e34c8ffa8117038c00780ab0262039407b8699023a12fc0c881a9036e072c045888708da10f415284bf042a181c46b821b062a013c01480cf05d233ca0e5c46d0d3a474a0dbc0f70d32047425f8191035206dc23684bf0116221c21e82a507fa072c10a8d51043600a4067869d1f49072e07b8654836f0ff48298d511f2e056436d91ce832311b409cc69d1e5504761fe8f2323d2472c82b86cb054a08546a8821b1f3610045098a4f0ede197434040e58262003c05580f7023a06440d481b70d9612fc07b813907fa16e46cf865d01ca416c0ac8f56836f1b2c2eb41a9884a11b41304191a3d2039482b41399dde1a640728f26826302ac00780ff023a47cc3c1870a823b1a6400740d98e8a0362071c0ab001e038c02e8607022f109429a8260822b1a6482e40e3801e02ac02e80ff0c0e11ba06ec6991e4d036e34c902a819b1b2434040c181fa040457740ad8cea19ec3be40ab801e03f40a1842501560174303811481570174303871480d304045ff902900ce1a5c816406587fa21c2007c0c100d2003c032912f00b2181c2f684cd01530ff45e24069801e01940348fe3015a452406080591e16455489786070e4617b42618407227a04048a583fd1aa23dec067848308e224b4495893125b622244c880a90156346403581b7051a097c0c48255030205ec1aa85bb079502b6032800f015a452c06086d100ba17ac53783f50226038c2f684f50ad218dc0c0811d0a5103060078065256902b600780651a1901fe98584fa80cb003c00e806522662944471913701b6275a032c01d001e019426d837680cb0074007810100c901de00880cc801f01fc1fe8077001e3fd403480dd022e41546a883fd1f3202b402c8bc51e42181c8eb8d2702b203048ed40ad9f32478c8eb90c90b9a11b413082a50756235c10d80e5239230d449592a90a7e02b2072c6070002235c1d582a50d960e942a780e50262367c6508a0509f21abc222411787fa03dc8648059000e019c02c860704c1037603f83fd001e01dc03480dd1aa2045c47580c1018d045e02e853502260a8a06ec07f001e01dc82a80f72192025c03d81ba819b252c600898c81830ff451380c1281d01fe03b800f00d2476493880fb00fe4152056c31523b5) (q (ReplayFast.packedGroup 6 0x2002075c0552641021e04e80a90da60a8404385cf0ec203245d14087813a02a404380eb025a04042a98695130207bc00c81e1032a2102096c69b0be607848f28695130207bc00c81e1032a23da075c0870d2a00640818211016e03ac2aa855b025a0404109411fa82a060c13c8237023e24ea096c1ef13020a8c4d3408784061b4c150809d010e07bc34a801908be1a8434d82c10b9e040491f8f33247a260440585fb10563ec424280cf032a04140968aa5142a32e20cac66d0d9601640ca825d059f09c41b480ba8583027404386950032173c79091d923ba26042e385fb1f321214067846724e224ac02c8889032a097c03641e183de1a544c0866d0d96103c20a805d02f2168426f8732810f10840ba808703c10a8e365866d09a606542d087328543157c2cd831113060c0c35883350f190a7634f86a124a1080e35085cf151a040492140eb803208442ad88cd01d6080a10fc3e1043d0a5600e871c85270ffc16940b9800202e2134c01d078d07660f781d884ab07ac03a424b80b6172a119c3fd25a102fe00480be845f00444a5422d8056448a10ac4a5001d00be017800e8093117c02441ef847607ba015c02b001d084e00e8718836f013c16e41178d96045a06ec533252d02a605481b70426455c06e800f11fa448a109c1b7015203748a5845f078d06de0db800f18e907f634681fc836f03746868215036e1b2c1fc88b3042506de06e8d0d036e085608088d0836f06dc109c10113a906de0db83f9086506de06e8d0d036e02a410983f90d3e117c07f8101028644ec2e3821502360d6a10ac101042a345c69e843b225a13547bc42159f02451c4bf916c84271a7c2e780fb0fea40f2101c57925c107f6253855b19890056362801483bf03fc2824077835a01da0dbc0dd020244bc4bc913083471e946ef41938346064a0d6c363142d037606e80a9001e06b20dace991a31035e32c84df01ad06b635081b4802b1a3400a804f095630a4140842303fa1c0c30b83891059068e26f87450d061b240b188a10b6a227c2498b790ed1064e63c828f02f718cc46a41798032124424b8139840624a4068413387fa1b243ae8681026615d4334849108f104ce2a1841308f1045e1fe81168263137c63c41178eb2265a08ac06901cb1d7451d40e38ebe0f4a063c6cf0e1d02a6063801d001e02a48978a8b0eba2c22054c0c7003a003c05440c780fa031c3ae83fd14760376350800f223503661f8826709be330c42b40c7801e01a2058c07d151502a6224911e80d31a8428f406789b613ec010c3df0ece092a007c02100ce01a489880c701523f84007807d054a300c78480ab0d3a02c2063c0a90042019c007912d00fa03243ae82c0816344d45139138815300840339133001e008403e88e314a1019e010806700d3003c01080d900f9019e007845100f900860108067016201a40c980dc814b12b4868406980d2003c0718020812f4efc8e640698042019c03480fd0286016438f80a480d3019c007802107f601a404b8193018d025e08080f90e0e0fec04b80a901ca1a7419b40e587f6031e06381be81bb2b340d640c784662f640d687a702c502a61fd852680d3019c010805d018e02a40dd80fd01f201a481540c780ba0dd408080970e3e161a033c02101ba02c4063800f07fa10940728059000e019c13040e5822e003a063c0b1001e0084063845107fa03f407c814300b202a4003869900ce05ea06dc4bf1349031e058800f0042109402e86d101b216dc02e80a901b203f407c80da816302c4010800f018e1a6406e91f2818f02c40078021018e03fc0a188e301c71a6434e8acd2405037611983aa818f0fec02e80d901f62f1408a40b181620084007810108a22b3431040b181b2031a04bc3fb01fa03e404b8a31205208cc60181490161036602e8606818f008400780c702020fec02d8bc50d32165a063c02102020fec02e809781fa03e45e29028811738a47ce407b94c2433202bc0150956205417a402180f6008402b800f0d3a1e0c7ff4057801e01ec07180218116003c04b84bf00ae01ec01080c7087a04fc34e84190f063e92063c78302710086045800f004201ec063408b801e01ec045842503be003c03d802100ae025c06e84bf01b210f4072813f0d3247cc7d080fb03464172072c43d097e04c401686990a6203948f94131887a12fc34c91f3240214cc072ca710a421c9a04bc0570da6003c03d808b012e03940988133149e232a099c6dd02631afc02d8a390b9604c4a0e40e58116025c02b800f00f618b4212805b0d86172c13040978116238c02b802100f6022c007809701ca05e4099858082f31604316843d00b61a648f99201146e244444182d70ada15f42c783c10b761da2072c00f01b31a648e8409781ba003a02bc08b004201ec007809711c6015a063c69d0f06474a02bc0dd00ae117c34c80e4812f003c045807b012e05e434e878323d9025e04b807b001e1a648f486850d3a480c3aa82ba812f008403d808b001e031c04b80dd084a036425d8d270da20fd206cc4250d3209848f491d10eba17ac21e852d0a5e14c42b68a70812f11bc06e8425012e131469391d1240247ec90280d90a66202c82e88b10bc63e8204bc0dd0b021a648e89201087a28dc299891114e2220c04b41338a1a18b2098c05903320a94378825d0e5a) (ReplayFast.packedGroup 6 0x1a7c05a801d015a08340ea812d05ae1bac0bc9251249e3cec24180cf02b9075600e86cb03a9074600b8bfe82bf260405a801d002e015c1718207032a0ef40af80b8823f005c13c804f0b8a047c49d867b0a5a14ac30887be82bf016400e84a880f301e4085cb59021e24f408583930c5e2bc4308873d0bed04b61fe875d27b502e600e820d0d361a845d08ba303723ed203cc3fd002e043c03c810a816b1a2405c8017016a015414f89810d421a6c34f80ad01d60ac4920923d0542296c36581ef0112074205ac0b5017303d409640b58172260434d801700ae02d48e6922103de06549ca40b58172260434d869f015a005c02b812d07f202d479291f323f23fe48fb8a5b09b607bc5d38f9d23ca065433682570112033c2418aaf020a21440768a9b04ce12ca05ac0b90d3602d42fd820703c902d605c812d07f2260434d869f015a005c5ff800700b202d4104823105461b2c3368257059e057a151d26d24ca164459e4231a4aa4964365866d059e095a096c0b913021a8434d801723b248f40f78195055d02e602b80b9025a294a05ac3f9002e02d4003412d802e01649908981002e015c15183bc817302b400b82b107f22ffc0038059025a02d613d86c5121202d405c8be5121a1d843578d16825b1a7c0568101025a0a84526412d91ee08c40968ad711b9081e0278279002e1504201832f05aa20bc103867504b109c602c866d04e10b3e68b859110a20c9c6c587ba857f005c1fc93708413005c17b857b0411074623e80bb03a2032a159c05904ee0d8c45442b18d121a849388981002e0b4c151c1ef0329032e02a80cb0186143c20b427184ba0b3c12c42578cda1b2c1b880bb04e2095a150c303002e102a058c0b11761098e41686fc8443052c44d4219850e47da0e2c745121906e624182e0815b02b40dc8689167106e634480ad0ebe00741fe80570d421a6c3b78221100a484492284810d36007434f86a105c2492a085c55112cd02b634481b9015a1a7c350869b23ee476408591f2837302b40dc868907f61a6c350869f16be086426d8a7683731a2434d86a10d3e02b402b8981038a0fe443e81ef14ee06e413141c5a3c2477426e81c4853f09ec05a82b1000d098e07f90d50ba6434211bc03f1e45080e24c803e83b30fe49b041c583de1a2400b8203038a042407f89dd03b24322108c8a10d52058a0bdd1cb09b64742056c101015a1a7c34d926d0d1207bc4c081b902bf03f488340ad815a0fe456c412ba432136c91040ad802e1a240f786cf130202b4484827b016a022415880bb260e0dac0af40ad8d1226040f7805702561d5c5ac8303040609c44a08317064a1a840568673042104ae344898103de05ec04480bb025608dc02e80c7174508de3448089015a02ea095c36b0d9e005c3ad8cd9108e201c6f187ff049e04aa101c311046e08f4181875703de1a243e2820312d2210c60d80ba84071d5c3c887c50aae25a405d88470f521edc31284fc83b31d2c15f41c590861d6c3638de308c2082a084c1ef0d12005c1d781d90b92042410340b183de1a2400b82b3053e0a0c3cf405780ae11cc02b8019038a01c41fb820d0d0e199c10185d3016107160e283f700ae1a8434a869f0d36173c10cd1dd0ba647820e2c5cf0389057e0af866d174502b65d1836b0d9e212c154872d015a1d2427786570c6232fa108c101055d071635081c50d2a015c081869f02021faa0efc6a1020212820eac0fd12d9071602b86a107ee1a542e981010c1105ee4c081ef011211f405d836b144904e664c820682330a0c3c040ad8cda1cca043c3f711e1015e02b80870d2a299400e84070d3e1a842de90f2810f00641fb88f100ae00743438a65010e2e8c40f845303fa04e42a78a05015a00743a28635153e1de40bd408780ae00740b480a90a9e281423f868714ca391410680870d3e1a848078f3b23c20c6437580fd08aa050a043c01d02f1015e02b808712120a82043c0570d2a260400c83f703de022405d8119038a015c0f580870bfa47c40f78695130200640ca8964838b015c34a898103de022405d801907ee071408cc0b503fa1b14533827b0432243409c86af079a4e1c08c876103aa304a0e2c05703d6021c0e2408984e208dc184405782d2015c0ef80190cce154a02bc08900ae157c2d1801904221d92044c6a100ae157c00c82110b461a7c2b5405783be015c044862a84270fc431e82668113015c0ef8103042501de10c813880af1a840ef86870d96022400c83f7041a199c478826324864024799821d23b212240f980fd1192231c0a1888f12b601dc91d81fd0e8a015c38f882d0dfa1bec7d8825f148d01de8ec8489247e4024405891b0ee201dc7d8426387ee0064478845708420a8c13142d78d421d42169c6a10df10a8e28a88268273006409c42198946114c20841e581fa440a0e2c5cf0d4204048ed41798d3e1a84924412d820203fc86740898152021c00c85cf011208648af914d00fa07140f2817901fe17948544089803202a404483f726c2276a044c0a907ee02248994087810e04b400c83f711e207bc16986951302083400c86a10eea402405b82110aaa156c15142d380320fdc33388f10d424e82160c3690392061a096c01907ee02a49dc812c8407083434f806922a504b62e7812d02861a844c241e187ee4d82096c0a907ee))) (q (ReplayFast.packedGroup 6 0x36419b824103250cde154868300ba020413f8049160d0cd62708ae6865f099c1d9808104820c92161c3b305850c960b187cb05850c8e0078987005d051602e8144863f465c1328f86862f45e41328f82862b2f1478b4311802607ea185c443224d0c261b2893e860745d431f81010ed6468217cc321063d0ac607e917e82fb05f415842f7a2e60bd60809194850745ec08080fd0ed646ba01dc08d005600243298041015200ec0388c8713f227044e7817d020e40fa092c153024a175402042118bfe1d6c108421986460a0a0f3c01d03ce00aa108c5ff04521d5c0b18ce30421079e34782268227210c08940bf81f245d2025c0df0096071c48b821903ce135c05f830a80eb004c03a82f500e2004c08080fd0ed60c3a17ac01300e202a422f82ab1206276a178c38111b22832161c2130585088602c86cb055607041e18d4b180a0da416880bb06420882174c10122e9016e26f805b0bca229a173c10123010b8e07e90b685ab03e48bb42cf920606ba107c2ab041e17d2158d35522ed06be55880fd035d06a62a886850c9e06a2059c5750166152c068849d0fd1068e46686d11b3e068c53942a381f6414211cc40d1589082621d8bbe83cb257445141cd8d7e13ea0cac8e7114501ce009912e80a30144039411d8e8a1afc47786350b2503361c482a0814749a40df926c81171a1406640738d920472024c2990d4d004e04580130092136c00e80a300e60652024c073014608c403980a30026012434987ab0479028e07c808b81160ac4009408b9352004c02486930f56013e34f87f08027022c1fc8049009e0074009869300e61a7c34d833702024184051905c8117022c027801300e61a8411e82310d7e04b4430404f802601cc0279057039a004c039804f0a15073600e86e4832b0404398404f80e6013c00e81950026012434f869b02024244392908c809f004c0398209032a01cc4bb804f002601cc350906509020b84118404f832a01cc0278976832b01cc00986a120aa1a7c039804920c21a6c392905c811701cc563801380e6004c00e81cd0026065400986d901f2022a0cac01d0545004e00986a103c9004e07c86a1032a01cc227804907fa1d64009823923b5004e02480130dce292c8e44219809a037c2758abe832b1a840ca81e581f2475a0cac0f903ca1a840ca80730431065603986a1032a03e4227419581f21a840ca80490eb20ff411cc1bf156506560ca86a101f23e648e491e323b608e44df91d88473120c4d9419786de2fcc0cb416184ee05820cac0fb01f2006c02486a10dce476206bc1c104ee0652060c23905f1013e00d86e700930304039804901ae013c26d869b0b29030606b804f09b6007402480730e61013e06080d7009e3212060c0d7009201cc16780c105aa1a6c080801d2116423416ec68f0ded0b5636c80d681830b3c08086d300e6035c00e8049059e00fc1fc8f5d20fe423c77a84850d12022436c84b30d3e1a6c848908d10fa1b2c018909301da3f5440580cf153a26bc02c80c0859f035c024807320ae3d5c36c90530d3e0a1c830423b847a0b3c11840d78d12035c28e807300921a8443c421984da071206bc0730092035c11e42098d4241d206bc073009208243658073009202b4118404980921cf407d804901ae136c00e80f905cd035e07d804907f61a7c35082d50aa648fc9208fb123b2060c66c82ef2476490c40580d7241a14ec24382078f42081a06bd243247e060c91d880b081e105406b847f04be43ac3708c592511035e34483fb019a035c3b041838d120fec066874506c1035e20a8277081e1b4413880d704761f2c2e0852482631774098404980e60b540e680fb0432013c00982d500e60b740248bfd0d12060c62488ba85bb296c2a9421981f60b7416a869f05c603e410c8f9c85c71a8498b42dd81f61a8416a80f9239a1b648ec42d58d3e1a6c35080f90d12042a167c6cb01590ac634d84db003a01cc48a42a380e630ac03d42a180962672045c073003a022c34f80fb043247320e6c0f90399079635081e484af03e411e41c58a1203e40e242478d3e1a8490a423d8d360dca118c69f1585082e31488a284131a8483941e180360782103c53b0ee10796039844e83ab08f41bf8174838b03f481241b980a60d9c1c9878682bf04049d3415d8696058a09cc6a1089d047e00d86e6816b1d9c218860514ad028e35f88e080f72954328807a80e71a2405180b507fa047c44080a3016a0ff45e2823d00e5047e05a83fd002e23c40518017047a04e205cc6c9015902c695392b115cd02b61fe8a1e814702d400e80570d3e1a840f286a10d361a7c05a801d014647748f08689119604b48ed86c90f5e475a051c0ad016a0ff400b80af014602c43e1801d0d421a7c1fe93610172232c2c140b1816a00741fe86c30d021d740588ba2814702d405680a3002e0ff43e19361023e1a8400e81791f6606e4918411f8d421a7c00e8841090203f417090f2814702b400b80a2815b1a2405a869f0d361a8408581ef0159042e00e83fd23c2091c8ee40ad815a02d40af810b038a0744044811f02ba07520e2c0b5003a02b400b827b0d8a289c10581c517450756350869f016a007480781d5025905760e8815f016a02b44c0818d02161a8434f801d00ae0224076815d03cb0ef490a86cb0259057602b84b30d42) (q (ReplayFast.packedGroup 6 0x89c01981af000a19f403d80450c4e19b466580ba808b01ec01983fd044e0fdc002867d00120cdc03180bb01ce254c139840304b2025414b836108fe0dc40228049012e10ec2618cf280f70ff411380c50359018e1fe822700660cdc01d80050cfa0da412e83b5077605fc4e8818703424d641e284e6807700cc1fe822707f200141fd814700f602a41b8803b00c613c40d783370606065c0ab890306720dbc26185bb04be09cc5048469017624ac95483b5140207740fa4063828e189c063403b80f600cc1fe82270cfe0fa401d83210f960e6c3db807d0de60b3a01dc14f00f602a41fe83f70012023c1a08345067e011c020809f0076040c43a812308b6185c03185610ec6030c06681ed13fe253c4dd40cd936e253c4f540c39372253c4f8403b8012011c1fe83f70cf200ec2b385af0d5500ee004804101d200cc1fe822707ee19fc33c878f190e00ec4fc89e703da27b204fc009008203a402383fd07ee19fc33c800516020ce41b786650baa06142ed82d10f1e00ea047c14f07d20f6401983fd044e0fdc1fc8009027604d444c88390cc216ac2d381d7096a08bc28d8347190e05f44fc407d8cfe0c843e587b080f701f40a7807a80fb001433e80cd0b3e207203dc03307fa089c0028653018618ec40e8321113606ba01cc07d223d00ce1fc80330072012c038912f00fa0f0c31383090242053c03d80c28097041c15580cd011e053c0614039806600e404f804b011f037c33f8107019a0c840a787cb011e203c3db410781be001433e89bd25190316002867d07c20334602404b806600e402583fb13b5012e2b9804a813f0ff41fc807102020ee203dc6530b7e19fc42186b10f6d00e601980df07fa089c01c80c3029e054404f80c5038e01ea062c3fd07f20014062813d0c6e164a061c0df07fa089c32985bf011e375c09d803d013f030c195408f800a074c047403981be0ff411383f9000a052432985bf007216a444c8593011f25cc06240338066023c08083fd07f21d9204bc15f012d024607c8230811f0fe4027404987fa0fec376403d829e0cf201cd34319561c42019c67f00660f5c1ec832700720c1c1828811077e2d8a01cc67d00660fcc019832706d60ff401c803d009201ec00281c906d205fa024c36b00660c9c01c803d050202a4002867d07f6023c04180490cc618440d08143012209741d8817113f626c44f989e1013e1eca048c3d710560ff41fb856705524fbc1d686a107fa0fdc1fc88fa80930c9c1eb8005078a0b040d8403d87fa0fdc33f8009029204a409185b10fb500e633f86790f8a05040b386ef02e500ce002867d007200f40198105180a02ea019c03d06d60ff41fb8679000a19f41fd8009009202ec1c6838f072200cc04c8091011a03a40838638809300e41b5867f000a19f40048321029e1f2c1a3813b0f6e16645b5874504b202a41a3804708760b941fe83f707f2097c02481250a620df43508d6f241901261fe83f9009204e2082c321029e0412083c61312ae158c25787a90cb20e0442c403382920ff41fb867f0cf2001433e83fb00120f8418081a5072209ac048809901d2184c2b084af0cb21f242be8381006504163e58bb880930ff41fc8976807b08fc004803901ce011413983f7000a0fec16d80950122145c30d874f095d00e61b583f70cf2001433e83fb001200e41f180e7058e0b241668045012a024430d85110752098c2574039807a0dac05483fd044e0fe433c80050cfa0fec00480bb056a06b413e8a17028604141c4838b070a0244088817113f60d0c4e98a23007201244e2866b0d42041c550417186d60ff41fd839682230ff411380bb142e0e141c5814081270fa41fe83f70cfe19e41a3851b0cca1e2c30a8956807b19fc00487cb06421ee42be836b0f6e0ff411383e9056a1c840a7813505f20e6c196879507f219e400f8111078a024c0b8860f0c1600f2088c14f0012044412080408223053c196867f07f219e40028009003e03a406881a1030a091404c86130c3200f60f188cf011a0d4c01e86a1022227d44ff850313f9024e00283c50342024a1e2c3fd0cfe0fec2f889950c5e1ef21d6c9f91422287450d86d50fa90336002867d001211f413e80cd04b50d0e4fd89e903da27ba150c4812359048609083430682194a090c3ad0012048405d838705410ede1a483470ca5030e00283b5076e030a1d9c69d23510ebe2ef91b2844f19e4113802a8757136c01f43a58fa211da1ccc229185e4d4432f85f8801f003c1c9c68f03850dfe347827b0d8a2dba0c7c18f112908161128e0f04090dde00b861c86e30dc4322437584520eaa0e1c229044609ec36281c3185e0dce321820486e300747f5870d003a3fac3ae83fd1fce1a6451d8fee86d7004c03880a886cb00748bb4361875e0b2415a402d8a6200b4643402185020082121c34f04850c7634182f0829b15dc0a6890680c309145738c790de2018210cc31d04310d5601581ae867703e48b9433589260cd2168c5af0ac50a9602982a505a2352a04dc8c311924b6c447809a85fb10ec6fa419d904a0a1417e819d07310cde565917a854b13dc6778d4a832701740c9427f84b6097413f866c82e71d543e287910282118c1cd87b908b205ca0ccc0fd2189064e1918199054a338412e40d980ba036442783370666301419740d980ba) (ReplayFast.packedGroup 6 0x30c03a800f02260112024c05300ea025a007c05300ea003c0de80d500ea003c02381bd22e21b04070826f0082014c34183f9260e45fc34b917b0e8a136c3cb803b12fe16ec9ac8767261601641b7804901a1014e5de80750d061b0401780e7084a041402983fb14724c1c1d741058d0600bc073807522ee1dbc06140e780ea0384007836480eb004c03881fb00ea09a434180e70ede0ee2073c01300e207ec03a826906d61a0c18786470a7901d6009807103f611041b58071002601d424a88d081c3039c8b940d59f06025e008935880a702bc080800f00a61a648d7869d09ba46ca029c00f084a1b043b7802d815a020a007c6c101aa0fe4007875b15a1003e06a801d008e041404b8053020a011c08380d5001e00ec00e802d01c2045c25d811109060f52088c01d0221045e1fc8917086a146416540e18076095400e802d01520b74070411182023e2a070c371003a04040704107816a0352082c0d5016a014c06a800f008e080c1fc887b003a00ec12a8683020a04041348f8b1e2e46cc00b81ef03b20dc406787670fa21a5c60f91af039a2efc12f82fc820b0354007804702dd014e06a8aab002230ac263400f820a0074015822b0d1e2fd41fc8047133208a4617800f1486014c5bb829b0d6a307c25886f1043e08141cc4105803a00ac1bb801d005608ac3478bf50d8204141028703104a0e62082c01d00560a140f38219042e08940c740d581ce02bc0178377015e0352017c02b07fa00ba06ac861008e0ff43b7824901a9039e080826d2329038e00893d2808f0fdc09b868d008e00bc07180e7020a00ec083811702220fdc3468047005e04dc08280e7073a1b048b9826f135a111c3a684350b9e10dc42d8c2482230414073839d07ee1a34023802f254604443f99172822f095417a411181ce041408383f70d1a011c01781370076095407182f4820f0414073839d07ee1a34023802f0152447c029835f06164a8c3f940e781ce0416023805700e2038c1ad40e787ee1a34023802f073a038c07380e98d3a46ca073c3f70d1a011c017839d0202011205bc3f708964d8400c8eec805f0924017404781c6011c0fe801b0d1a07bc03b85e701ce067408c81cf030e02dc023868d003607bc07381fd00ee067408c81cf109a0fdc1bd80e904ce047455a40e991f20fdc1bd808281cf0d9c1b68118808f23e4009804681c3461c7c58549235d037e67186b4819b007402740c7842a40fa062c253022e007408f802f0105030e34c917a817f1a748e3409fa0860bac8b940338076120c019841d1f1500de01b90ba813345dc07c81af012b004482340938d3246ba045c3fb0115023e1558af681072e8c11c404d8d8e1cba022c69d22fd00466768455009a00440478045012600ac9f3861e808b023c02285e308aa066c0268011045e1994041827304fa0a0405d833f05f6226c1f388c10ac1020e332822f008a178c20185410106184c25794050d8a20bc153833f1135024e047819b0022052c0498363017609cc313840301c206dc33e811a8127052c047819b009a1e1c50b80bb06f23542047c3690b09020e20185150a8101f602b87e7007501ee365805918fa096c1b1866c80c7002410040418082466c9bc91b122fa0ff434e8699238a03948df4041a2fa007408091b0806b136c01a403b85d2468402082e900764682025c1c105560a92020c041230901260cf81848077007401d9192808b00245f1403ba2ea0cc48ba803b07fa03f40228a3303fd011601d82e92342011400883fd22ea03f499d81fe808b0ecc7c480450092469c3ae83fd1e2a10f48ba82ed0d3227948d281bf234501268ba80f9133e4112022d1210d1200748c986990d3a46a439d80ac808300748c986870766299401dc0bf208900ce15091a0801319e433e85c500660ff41138009008a0f641f4803b035e053c0238665076e0d1c1a582b500822fdc2cc4047a6b200f61449176807701140a7803b00660ff41138049008a0024025803d008e4d641fe83f70cca08bc17d85af0c161582025c03307fa089c0258371008a0fdc1fc86790cfa0fec004918700fa10ec4c4403b80660ff4113804b06e2011401d83f707f219e433e83fb0012018c0a7895f007a011c21d807b00fb46548d084bf19e611fc24091ad05020e9a03dc101195245d201ec045029e012c02483d9069e0d1c1a0803d0cca023c049808d0209012e01d804a80c700ec0258049008a0cb401d803300be007c054807d138a018c0818665045e066c1a5848f13a6288451185a507060ada031c03300760114054807d00920ff4113807b00c60a04041815d0685020e1ec834f0682024c09d406387fa089c019807b00760114054807d0092018c1f483d90cfe19e4041809506860d3c28d81650f1502561fe83f70cfe19e40028009068e0d2c020804701d2025404c81a1057a0b443c4409587ee19fc33c80050cfa0fec65e84af0c261e22041c9c50e0e0cb41f483d9003e091404189f303ee190c1a589e91406288415c83a30b4a0a4424588e480f70ff41fb807a810719fc33c87cf02cd01f61fe822707ee19fc33c835106920d340a983430502059c03dcc870ace2862031c0050cfa0024614825b160a06140d08083029e0ff411383f70cfe19e40208043069e0d1c1688167190e2862024c03307fa089c0d7404587fa)))) (q (q (ReplayFast.packedGroup 6 0x11e2058c035010217ac03a805d06be4f52024c0df00ea00d404085eb009242cc05780b88093037c03a8049028a01f41e48035010216ec00e837100ba0d7c280808f005a1b4405880d9132602cc0568669099e1a2423c80a90a261cac41987e306ba45e4788843d01d5037e01a80810bd601d400e938c810300d402e8075003a1b444ef808102564e3406cc69d056102c69bb80fd22e645c46108f1081030174368847b006a01241af802d14de12e41f68677107619840a2801d08ba043430d873913be06040c2812f06c608cc093830714fa0d1c35c407d806a007403a86d1010602b405780c322e501260d58035810201d48bb808100ea0a240408075006a3e2c00881ae806b020403a8035208e017401691ad0092121c1af91868093020403a9177010201d401a904700ba0fec18a808100ea01f41b88049045a00b48d682651a3202bc446888f118a244c4b1853f0dbe086c39a80b10d6e46cc21d85df16da0bfc068407d810201d4368820f235e1c1434c91948093020403a803503a2411a01ac08100ea0b52016c08100ea01248bb808100ea012452f808100ea012401691b300fa00d48ca407d810201d402480e9005b00b40408075009202d48ca402d81b2020403a8049005a08b4368917701de143402082ed0f2a1b4c02e845f07f602bc07c9047062a01f48c3843d020e1d1412f809b08fe13fa06cc081009201d4049404980ca012204dc6d10dea05aa024c68300ba140400e80750da20aec3ae808301b21d14098817700920a3c477852908d61bd2016c0750da21a3c04d801d00ca060c016409b810201d402e829f002f005c01e40758da201d4191408181360202050c22501bd026e28e80750055020604d80e3021204a4080851d00ba1b441fd9359035e00445e280ef06d20d8c788811f22e61a6434e843d22f645fc10788b306e201040758bf122f2028448c808104be091443981f10436048a08fc10107f601749ac8bc50a3a06bc008812901c6042426d8a7b02420dc434b80b522fe45e468b843b01d5026e1998b070252038c08481010a3a01741fd9359035e00445e2811f09b6026c44e411f82421a648b98a7b016a151204dcf111f060ccc1468b0704be017426d820f22e60dc421e80cf01d6026c8bc81f1023e1d14341821b0f961ad2095d0c316ce1a7426d90b6825304048b8805d06be4d62071c10101c645cc061811d8202147434480fb207e04464c081ef023606ba084c51d0152083c0738038812f14740f5809706a903ae3698f83062e3c4424381b516d9028602c825b06c60ce407580a1003a092c2f5810d232e0c7404140a181d6028426d82f6814303ac3a083fb00b2096c5b9940f021202843aa80b501050426341805904b60da412c86fd0e9e0ad453d82f681d7016412d836304b20ce434c80eb022245ec09081091591044619c805904b60d8c075869d07f6041c8bf91790a1a0c72083c05904b60d8c19c8101015e46b48d98ba7063903ae34c869d283a092c2f5810d11b246ec08e91c0817f2ae48bf4095812a3e2a047d181011e04441fe80bf1f2a2f8c0cc40bf81d64644088801d233e041c01d848305c202fa047c111020e00ec00e919f1e3a023c0759190820f041c8c08101236a00748cf85eb06ae02fa092c4db0345019e35f806682470f64192412180560cda06cc6c901b101de00c8076823f1b2c13f411d8d060e0208dc6cb04e104662f48914822f00740954113801e2542060c0130ce1003600680c0820b027405440f3919603ca033c68300cd03b634181cc811f03b421e8105011e3e52082c43d022604148de8281117a33ca082c4810209044e21e84bb097e0dc40e082ab04be0a048de8481080a1cd457b408f827e12ec25f83710556023c1f891bc811f070412f8a5d0e6a023a088c2e72369041e86280fd230103ae08391b501d6041c02c835f054646d2083c01d233e02fc00e919f0eba0324076410588be3084489869d125e471c23382e1236a2dc407d801120a103b634c91c281d703fc86240e781ce31d49d780ea81cf02a4071c01d26b20afc0d740b98d321a7485f80b9218503868a5801323290356018913681a3007443340b19192258c0f881f50dbe086c176873507520102044c01d004645da03ac2230d12017436881c30452064c0588075185e0dcc583407584521ad46708ce30991000613d86c50d1e1d141c082f106fe0f841c5800104fd012640a8cd3177e22841a781b2808f00ec24180470076120c02486770cf6119c2dd846509761d7c3ae8759233e020c5a890b700b2014c46a83f10e3e0e7c0c882f080a701640209173233e19dc33d803b0906017c1ff9197096626bc0b6880b223e0224029825f04ee1b84138896303de4ddc9b4904280a7017c0e081751fd63c4c07680cf1539012601d84830092017c0688053232a01d434086cb05c2020a03ac67500e9034601d84830092503a03ac48300921a04057917280a7119c2dd87ad03d242dc8cf805906720dbc18d8185072a093c5a2895080930ff4023d1950f5a07a485b80e1233d01169c680e322e500be116801d223d003e0298101001e109434186c1008a00bc3118211260e0982022c00f00ea1a0c360804707f64c1c0224047808e01d48b880491f06003c029803b0906034402083e50d3a1a642dd917f131e45ea068c075001e) (q (ReplayFast.packedGroup 6 0x23c39a84bb0099006e0008015006e0fdc00d9370806b002c00a80010125005600a8027800206ba00ac03507ee00540138039003603ec47882b3008a046c08081ef207d01160058101018500e602f800b084a00e4054844b009500d60809171005a00ec0138041001600044bf869d0b76171c0478197001e0ce41b78062804f03ec00a8041006a01140138dcc806b002c016803b00d211fc01a806b0d322834032406b89020a4c008904880d314cc005802d00760f9420485c712261a64047892f00ca4e6424a837080cb3e3c008904a80a7014c7c1401583d600b4424801506de0ce400781eb0016000434e86990506018e23080be808f240c19c82c7001e07ac0dc80970515011682080111f090056005802d007607ac00a84bb097e0dc407f814300161a64000802589ee0aac0904015801600b401d8041011e009402281eb01fe050c005869d0d3200b401d808f0b8e07ac07d810108d224ac44480630d8a1c7c0239171018e45fc346801503fa088418e87451f0620b41b8825f014d018e08080fb1b5e0fdc0f5805300c60dc44788019018d018e016803b22f205647c140538022031a022c5c70a6610f43bb83c1122610b416f4025805a00ec04785c70082009402280dd12fe3c640318f8c808b00b40f5884902020122012c02d0076023c2e3804103d6002c0128371097e03fc0808469125624c40a1890f12860114024cf11031645c2022cbf10856148a012c02d0076171c0f5800b01fe03ec0808699008a25fc012804780020482022c1eb005a050c05b9170804b01240e0400b805a0114005814301fe011a005c0470016039c00583f900b2001c023802d007600fc029806500323544068829300d201ac19c808f020207a47889179062e0092035c02d0076014c00583f900ca354402c800700320344149804700d20f94020803f04be01ac047810103d23c448bc80259f0624ac950888925520094036406b8f26002a034c059008e0114016803b0b76171c047833906de16740894065a6b2011a029c00b07f201640038047001e023c9ac800b07f200646a8802d0016034401d80470b8e00fc022800100a625fc4c58041020210ec301917f0d2e048498580ed11422efc13a824280a73734023c045001600b4044803a808b002c1fc800103d60114073904726e606ba022c0fb005f000416a400b85ee00060058001003a45cc07e80f9216e101c821400b80020074059801d000245cc17183fd00b22f14000801d00a616ec8c180451f0e00bc298852d0cee002c789402f805a00ec2418001003a102494880468017014c2dd8357003a00048c1802d008a3e1c2968047003a00040228f8700d20dc4067826d22e6002c8c1802d0076120c49588891a3201ac041825f031200ba029c26d00b2007400091730016460c0228f87005a00ec241806906e20ff461a81db125614c44448869178a020c78980cf1a3201ac12f80af03124bbc017c0f300a5002e00e8001230601147c3802d007601a41b8851d0eb2043c2dd8c351256222407e90b704da01e40178065232e0c7c21f891b05ca3c4c00584c0808b000400e804480d30074000918307fa00b403480b100ea027c05c87c3011e00ec00e9197063e020402081a9010502e600e80012086000400e833a813f007400091730002007488f80550466027a03ac001003a01d2058c01d0002460c0348a270105027e00e800127a501a61e182ab00d201f636d8a270586099a034c1c107860e1c00e8001232e01f40c6808f005a00ec034851d005e097c04080410eb228b443981f505ca027c2a883588103120400e880b11ea0bb48b9407d803a0004034938b0ed501a60e0825f0002007413d8279232e3e1c034808f00eb09b49c64069805a00ec3658001003a011c3a3892b03ca0102024c2811f0500d6016803b090200d47bb827b052500d613c82812249000600e802d00761a6401a8001010625d451387af236d000603486cb0d3a0ff4016803b0e86010403a80490d1204b445b808f000246ec03e837101b602ac4958f1b12ba05d412f88a280fb00b401d891f03823c6c12f820b0a7101d61fe8075022a446a03ac0690d3a0ff4016803b00ea01f43ae8a2725de02bc3d7917880fb45fc07e80f92186004482740758d961d0c02080690d3a0074016803b00ea45fc37582ed090601f41b8939901fa24ac3b592a9121e023c0fa81f302da097c10d8af5237501f617681c104be10a203ac069005a00ec513829305c101a601a869d07fa45c4072918e80931b2c00e86890bf604b43754035818a010434e801d006a0124041904f22fe1b2c34388190a9e023c662847f00fa01a403a80fd2376430c0fe874500ee178431a8a9e80fb00d434e8049209e0074343808322fe26040f7811b074101d640582ed11ea03f413290c300221baa024c0350d321d7445a80c9209500d634c80350eba03e4064917a806b1a74040402d80ba01d401a804900fa02e434e802d0266413c040c0f922fd00b603a802d00920202016c035005a17ac0248075016200d401685eb009201d42ae402d81721a74024807500ba00d4280808f005a1b4423d810d13be11fc02091bb22fe413c405853b05de081a05cc04900ea00d400e80b38676410a058c9b52165020620d9170809300d404085eb028a01f41e4813100ba02c4024847f029a) (ReplayFast.packedGroup 6 0x1d14012848901fa43ac1109009004e11fc241809b245d009e00b81f51192223c9bf806f1a3214c40c481e31e65009600b87ab08c60ea4917843b0436056a00ec01702da48fc57287ab0f3a48ba00dc057000100660008311002607041e182ab12e2138c1e4838700c200ca00bc001002600741fe86a1002e00640128027005e1b2c0e083c305561a041c3801b005a01c48eb85c312e2138c1e48033a51a0f6a016c0730001006e00086a10032004c00e912f005a0ff4012802f0d961a04343801a805b00941fe940e8037000403886a1002e0064013802f0382097c1fe80250d961a0402a801d239200b48ed8bc5003500be0008019003a26a2016c00100e21a8400b8019004e070412f83fd004a1b2c34082ab078600748f18aff23923c8403e8e5d032a476a013c01d1fe9009600c80010d361a8434f86770215006e8f18aff03f2415200cc001041a007407c80fd015e006402b801b010625b45138027061a201200dc01700021a8434f801d07fa1b2c056900f21e601545e281c10556004415240198002007411d401780361d7400c801700020ff451380251476009e34d86a1003a0ef43d79244804b006c3ae80190002007402b80c904ad006e00c8001003a006c12380570121006e0008013020a006434f801d0d422e8c3658743249e02741b5829d002e117c1fe80f901fa08c40a1805900222f147dc8f3b02da0874128817904be1c7c18e401980021a8434f801d23c2005c000869b0d421a7c00e858902161a1c34191c901e2476a00bc019002e1b44000809d06d61a84012875d015a0c345138d9f0036004c08286a1003a21a429889a915fe476c8e481c5101601444588f98804b00640668000803700748f14019800202741b5869b0d4200741fe8019053a03949264019802e0174368800100260414350869f003a1d0c07c80fd015e02b45d1924f046243cc0988169002217ac1238fb9115e05b43b48178802f0004350801d07fa201416b875d25de02bc8eb4015803a02148f9400f801e0054000801d0d36046200ac0170006005407b80fb0dae06ec24680a4802f000400b81df1351005e513800d001e005c27981bb0389005e00a80010da20fec00b88b314ed005e000869b0002004c046831100ba1b444d78015003a003c054800323f6480490291f305e6202c29b8c5714ee04942b3401581f2000a007c0030da21c1400080f91351002e07d80038016000c300400d8d420002005c69b0001000e000801d04790006006800100160e4c00b8c2f00060ca4005800104520e4c0068223002a17e400787528007000c102401780160dd400040158002002c111822902c2161a007c6690a2e0e92006c689001708540004007858a225a001c6890142338c156847680030034013800b000200b401d8003097612fc25e802506e1000e006800b00020064003801f001a009c001802d007603ec080935900a6446c024813f090610ec23287371b2624ac03d821b25522512003c0030202002c016803b000e0dc425f800d004e000c00a8f11002e1b2c007856f22fe09348b8843d01f604fc029400f801a02a4005802d00760dc425f80270006005400086cb01f6014c0ac9179001e023c2e3869d08d202fc496824d123a45c421e842e800f00340018c75001a009c0018015001600040168047000e006634c8120800f071c02c86cb07860aac0e0871306d2032ca028d6b09ee189c2ea886f09d602ec0c093e7000e34142f8867f0c16233a006c00d002f0114001400d823a000e000800300b206ba001c00122ee00540058425005a00ec001800d07ee005c11686a51e2e23c41b884bf01f206bc04a81590bbe1a648d681552365005e000802d00760a7c07e91ad217602647c58485002e062c78b4017800200b407e90bb01323e2c00a800b007607841b893991256222468c80f904be1742006c0030002002c016803b230e006414f91ad001a3c5c34c80ab235e06bc04c8016801b00040d78015001a0004005801b0566046c0ea862080370054349800b0002035c0494019800600048bb8015001600b401d822d0032009c07c9047012a00440a4802f0036024a017c371097e04fc34e843b2366118c16c8042803700540058001005a00ec1e182ab038212541b1825f0d3a46cc3ce832f235900660009177035e002c0008f17087a00b401d80f9208e02540088699027e46bc25f801780960dc2001c00122ee00540058003015e1a648d78ba701d1005600081af002e0054000800b084a00b401d9177006a03e482380950032006c8c34017802e016400a8001006d005e00a80010066461c017803906e2002c016803b097e040c1fb8041002a000400b822d084a177c34c91af22ee1b2c17681af062a02540678159235a041c0fe825f00ee07d410981cb118500e600a80010066021c8c3402f802a00040179046806700540008033007900be00a802e80670054000800b0126040c00a8001006602540d74033802a00040058425005a00ec00dc4830bbe46cc02080150002005c116917705da002c016803b035e08841b884bf273233cc495843b087a4aa456a8f16802f0054000802d006a006c8c380330d12005c01c891308120444641403980820054000801b230e00b40198035001600ec497895527320dc402a82ab03820a7c12f8279235a228c36f8f8b134a))) (q (ReplayFast.packedGroup 5 0x4c0548031000a162a00ec00d0037005c00284f28023002410680008013005c006800510c2002400b869b000a004426d81188023004c00284c68013001408080170511001e84880f923ed001600b800506ee00aa002c00500360004009869b0012001c08b845f0529001e000869b0036001c26d8d84800f000434d801b000e04040bd4007803a000400380710d3e004c00d810101fe050c008805917aa47542e391d30062000478f8f971fe608740678d3d1a2e12ec21d8469046a00a200ec0010d36006c6c24009800a2b7c00b80050002004c004801d09b600947de80231f39009600b8005003a00c436584db00120004003869f0d360fe400d802524b240640d384831e920c6410e80a324d2094433b825f00fd009600b80310d96136c003800107f20a1c80888b324ae345c0d391e508763cf4176821d0fee311200ec0170012001400380010d36007407a8f44803b005c000869b1f8a087400e925514f61dd4509926523e603f405a9102803b0004009845f002900260008005000e004c00d80ff0012136c0a1805917aa006600084db0d9600c400c81010d3e0fe49858067281e097c00e80250ab20a1c18980d31e55009600b810100e21d8c3b08d17050e10ec11b821d0ae100761fc885d1f4a3b9c29986e880330404038869f07f2006442e8f9b1f4e2b5c7cf40198d3e006400e8f23050e3caa00ec487043a14fc50988c919f63fda00cd1ff050e479a004c101000a001c000869b001229ec02e8bd509da3e847938ffb016a087450991fa80130404000869b23d2040400080050d3629dc1438fa0800f000434d8013003602a401887ed14f6450c0608f7f050e4562002c00100261a8400e8d0d000e001400c825f000201c400e86a10d96009407f90c9002201ec7cc83e104ca0c748ed400780020b4c00e400580020074350869b2516000400e869f0d4215ac00c825f03821b2c3b1800100e20074350801b0eaa00948e491e315fe1f14459808b0d7a00148eb825b18fa171c14c80271f3200440048006804f09944c5820923b50066000801d0d42006c6b7800100e20074350869b004a013c8ee91e30d96009c8eb83fb00ba00644598ff523be03fc864801100b63e645e28f21043a284c2b891db08762dcc5df87c90669009e2e3802723be25fc1f280dd1f3211fc05e91da804f1e743e291db177e058c21d821b131631ac7cc847f01790096080801d802e000434f86a10d36006c8ec80e1247a490400e8fb100220aba00ec01700e2483402f801d04be0994596923b0e8a283401287ab08c614440764025802e1b2c18e871f055d007600b80712486004c00e8b2d2476) (q (ReplayFast.packedGroup 3 0x1400584cb002e001c005c69f0001000e0058001000600441e88003000226a401f80f5001d000e000820d0012005c0008013001a006c01884db075602a479180031e49002e0008013041a003400d869b0012002c06a80a88017000410680090d36001400a800d003e000c005800f23d1002e00a800d0036136c455400380020834004869f000a006c1ff80030032002a001c00100e2006c07d801707f2418c00190610d9622cc20f86490042416a00ac00d0036005426d8005001d005600b800100460874006801b07f2004c10680050d361a7c0049059002a47dc36588b323ea107c17986e28047005c006801b0002) (ReplayFast.packedGroup 1 0x17000a000c0038001041a00248e640058202000c00380fb000a414a003c01d0fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42691 : (runProg 6 (evenMask 217) (s42691,get4 s42691 0) p42691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h75 h85 h89 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s42691 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3154,Z7128,(R u65 Z20 65)⟩,⟨Z927,Z4484,(R Z7727 u89 89),Z927⟩,⟨Z1723,Z5487,Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z6365,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z286,Z3351,Z7267,Z286⟩,⟨(R u85 Z1131 85),Z4839,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1930,Z5720,Z1930,Z1930⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6572,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3613,Z7469,(R u9 (R u1 Z426 1) 9)⟩,⟨Z1352,Z5028,Z1352,Z1352⟩,⟨(R u48 Z2045 48),Z5926,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2784,Z6788,Z2784,Z2784⟩⟩,⟨⟨(R Z666 u73 73),Z3860,(R Z7587 u89 89),(R Z666 u73 73)⟩,⟨(R u32 Z1534 32),Z5248,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2227,Z6140,Z2227,Z2227⟩,⟨Z2989,Z6957,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z158,Z3191,Z7189,Z158⟩,⟨(R Z1015 u52 52),Z4700,Z7750,(R Z1015 u52 52)⟩,⟨Z1762,Z5555,Z1762,Z1762⟩,⟨(R u48 Z2403 48),Z6409,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z309,Z3432,Z7401,Z309⟩,⟨(R u85 Z1185 85),Z4878,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1960,Z5785,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6609,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z505,Z3651,Z7493,Z505⟩,⟨(R u75 Z1396 75),Z5071,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u9 Z2096 9),Z6004,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2822,(R Z6830 u89 89),Z2822,Z2822⟩⟩,⟨⟨Z706,Z3879,Z7605,Z706⟩,⟨(R u32 Z1576 32),Z5274,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),(R Z6190 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3009,(R Z6988 u89 89),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3235,Z7217,(R Z188 u67 67)⟩,⟨(R u116 Z1035 116),Z4749,Z7780,(R u116 Z1035 116)⟩,⟨(R Z1844 u52 52),Z5610,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2437 112),(R Z6496 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z346,Z3488,Z7420,Z346⟩,⟨(R u32 Z1218 32),Z4916,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1992,Z5813,Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6652,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z585,Z3697,Z7526,Z585⟩,⟨(R u96 Z1444 96),Z5146,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2162,Z6052,Z2162,Z2162⟩,⟨(R Z2865 u52 52),Z6861,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z747 u11 11),Z4096,Z7628,(R Z747 u11 11)⟩,⟨(R u32 Z1627 32),Z5307,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2306,Z6224,Z2306,Z2306⟩,⟨(R Z3077 u52 52),Z7014,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨Z261,(R u48 (R u32 Z3280 32) 48),(R Z7246 u89 89),Z261⟩,⟨Z1108,Z4776,Z7815,Z1108⟩,⟨Z1873,Z5649,Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z6540,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z382,Z3533,Z7449,Z382⟩,⟨(R u9 Z1260 9),Z4935,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2018,Z5858,Z2018,Z2018⟩,⟨(R (R Z2759 u50 50) u53 53),Z6708,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u9 Z625 9),Z3814,Z7548,(R u9 Z625 9)⟩,⟨(R Z1490 u21 21),Z5198,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2183,Z6094,Z2183,Z2183⟩,⟨(R Z2942 u89 89),Z6933,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4236,(R Z7703 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5423,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2334,Z6322,Z2334,Z2334⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7084 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3158,Z7138,(R u65 Z62 65)⟩,⟨(R Z933 u81 81),Z4524,(R Z7732 u89 89),(R Z933 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5505,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6374,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z290,Z3372,Z7271,Z290⟩,⟨Z1141,Z4854,Z1141,Z1141⟩,⟨Z1944,Z5733,Z1944,Z1944⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6576,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z472,Z3618,Z7473,Z472⟩,⟨(R Z1356 u89 89),Z5058,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2058 112),Z5954,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2792 51),(R Z6795 u89 89),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z671,Z3864,Z7592,Z671⟩,⟨(R u96 Z1548 96),Z5257,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2231 75),Z6150,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2993,Z6963,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3205,Z7195,(R (R Z164 u2 2) u3 3)⟩,⟨(R u116 Z1019 116),Z4733,Z7761,(R u116 Z1019 116)⟩,⟨(R u51 Z1771 51),Z5571,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2408 48),Z6416,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3439,Z7406,(R (R Z322 u3 3) u5 5)⟩,⟨(R u85 Z1189 85),Z4900,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1968,Z5794,Z1968,Z1968⟩,⟨(R u116 Z2670 116),Z6620,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R Z509 u73 73),Z3660,Z7498,(R Z509 u73 73)⟩,⟨(R u75 Z1406 75),Z5092,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2131 u73 73),Z6022,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2833,(R Z6836 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z716,Z3886,Z7610,Z716⟩,⟨(R u32 Z1580 32),Z5283,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6196,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3031,Z6992,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3251,Z7222,(R Z192 u67 67)⟩,⟨(R u85 Z1072 85),Z4758,Z7789,(R u85 Z1072 85)⟩,⟨Z1848,Z5621,Z1848,Z1848⟩,⟨(R u48 Z2461 48),(R Z6504 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3495,(R Z7435 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1232 96),Z4920,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2001,Z5819,Z2001,Z2001⟩,⟨(R u113 Z2719 113),Z6678,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u75 Z593 75),Z3715,Z7531,(R u75 Z593 75)⟩,⟨(R u96 Z1451 96),Z5163,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2168,Z6062,Z2168,Z2168⟩,⟨(R u116 Z2872 116),Z6867,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u75 Z762 75),Z4124,(R Z7688 u89 89),(R u75 Z762 75)⟩,⟨(R u32 Z1632 32),Z5312,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2313,Z6293,Z2313,Z2313⟩,⟨(R u116 Z3086 116),Z7020,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R u112 (R u96 Z3306 96) 112),Z7250,(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1116 u21 21),Z4780,Z7825,(R Z1116 u21 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5662,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2481 112),Z6549,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z392,Z3555,Z7453,Z392⟩,⟨Z1314,Z4992,Z1314,Z1314⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨Z2771,Z6721,Z2771,Z2771⟩⟩,⟨⟨Z634,Z3826,Z7559,Z634⟩,⟨(R u85 Z1506 85),Z5222,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2187,Z6102,Z2187,Z2187⟩,⟨Z2962,Z6938,Z2962,Z2962⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4296,(R Z7708 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5452,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,Z6334,Z2338,Z2338⟩,⟨Z3137,Z7097,Z3137,Z3137⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3175,Z7145,(R u65 Z66 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4596,Z7737,(R (R Z957 u3 3) u17 17)⟩,⟨Z1753,Z5520,Z1753,Z1753⟩,⟨(R u112 Z2378 112),Z6385,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z294,Z3380,Z7276,Z294⟩,⟨(R Z1170 u21 21),Z4861,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1951,Z5746,Z1951,Z1951⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z497,Z3633,Z7483,Z497⟩,⟨Z1360,Z5063,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z5964,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2796,(R Z6807 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z692,Z3870,Z7596,Z692⟩,⟨(R u96 Z1558 96),Z5264,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2235 75),Z6156,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z2997,Z6968,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z180,Z3210,(R Z7204 u89 89),Z180⟩,⟨(R u116 Z1024 116),Z4738,Z7771,(R u116 Z1024 116)⟩,⟨Z1796,Z5582,Z1796,Z1796⟩,⟨(R u112 Z2429 112),Z6432,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z329,Z3455,Z7410,Z329⟩,⟨Z1193,Z4906,Z1193,Z1193⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨(R u116 Z2674 116),Z6634,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u75 Z548 75),Z3666,(R Z7514 u89 89),(R u75 Z548 75)⟩,⟨(R u32 Z1419 32),Z5117,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨(R Z2838 u115 115),Z6846,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z720,Z4032,Z7615,Z720⟩,⟨(R u96 Z1601 96),Z5289,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2280 112),Z6205,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3041,Z7002,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3255,Z7226,(R u65 Z227 65)⟩,⟨(R u85 Z1083 85),Z4767,Z7796,(R u85 Z1083 85)⟩,⟨(R u116 Z1854 116),Z5631,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2467 48),(R Z6518 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z356,Z3505,(R Z7440 u89 89),Z356⟩,⟨(R u96 Z1241 96),Z4924,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z5833,Z2007,Z2007⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6688,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R u75 Z600 75),Z3758,Z7536,(R u75 Z600 75)⟩,⟨(R u96 Z1458 96),Z5178,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2172,Z6072,Z2172,Z2172⟩,⟨(R u116 Z2885 116),Z6894,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u75 Z767 75),Z4168,(R Z7693 u89 89),(R u75 Z767 75)⟩,⟨(R u32 Z1638 32),Z5364,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2326,(R Z6306 u89 89),Z2326,Z2326⟩,⟨Z3101,(R Z7042 u89 89),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z275,Z3326,Z7257,Z275⟩,⟨(R u85 Z1122 85),Z4803,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1906,Z5686,Z1906,Z1906⟩,⟨(R u112 Z2485 112),Z6556,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z403,Z3564,Z7458,Z403⟩,⟨Z1325,Z5013,Z1325,Z1325⟩,⟨Z2026,Z5870,Z2026,Z2026⟩,⟨Z2776,Z6754,Z2776,Z2776⟩⟩,⟨⟨Z648,Z3830,(R Z7578 u89 89),Z648⟩,⟨(R Z1515 u89 89),Z5230,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2211 u11 11),Z6114,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6943,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4360,(R Z7713 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5464,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2342,Z6342,Z2342,Z2342⟩,⟨Z3143,Z7105,Z3143,Z3143⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3182,Z7156,(R u65 Z70 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4656,Z7741,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1758,Z5537,Z1758,Z1758⟩,⟨(R u112 Z2388 112),Z6398,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z298,Z3394,Z7288,Z298⟩,⟨(R u85 Z1178 85),Z4867,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6596,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z501,Z3641,Z7488,Z501⟩,⟨(R Z1381 u11 11),Z5067,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2074 112),Z5980,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2807,Z6813,Z2807,Z2807⟩⟩,⟨⟨Z697,Z3875,Z7601,Z697⟩,⟨Z1570,Z5269,Z1570,Z1570⟩,⟨(R u48 Z2248 48),Z6178,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3005,(R Z6983 u89 89),Z3005,Z3005⟩⟩⟩,⟨⟨⟨Z184,Z3225,Z7208,Z184⟩,⟨Z1029,Z4743,Z7775,Z1029⟩,⟨(R (R Z1817 u67 67) u115 115),Z5596,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z6444,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z336,Z3462,Z7415,Z336⟩,⟨(R u32 Z1206 32),Z4911,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1976,Z5809,Z1976,Z1976⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6641,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3675,(R Z7520 u89 89),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5140,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2150,Z6044,Z2150,Z2150⟩,⟨Z2844,Z6853,Z2844,Z2844⟩⟩,⟨⟨Z738,Z4064,Z7624,Z738⟩,⟨(R u96 Z1605 96),Z5303,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2287 112),Z6218,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3049 u115 115),Z7007,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3261,(R Z7241 u89 89),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z4771,Z7801,(R u85 (R Z1091 u81 81) 85)⟩,⟨(R u116 Z1863 116),Z5637,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2473 112),(R Z6528 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z3527,Z7444,Z377⟩,⟨(R u96 Z1247 96),Z4929,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z5848,Z2014,Z2014⟩,⟨Z2750,Z6697,Z2750,Z2750⟩⟩,⟨⟨(R u9 Z619 9),Z3763,Z7542,(R u9 Z619 9)⟩,⟨Z1479,Z5186,Z1479,Z1479⟩,⟨Z2179,Z6084,Z2179,Z2179⟩,⟨(R u113 Z2927 113),Z6907,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z777,Z4212,(R Z7698 u89 89),Z777⟩,⟨(R u96 Z1644 96),Z5388,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2330,Z6313,Z2330,Z2330⟩,⟨Z3115,(R Z7071 u89 89),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z282,Z3335,Z7262,Z282⟩,⟨(R u85 Z1127 85),Z4827,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1920,Z5704,Z1920,Z1920⟩,⟨(R u113 Z2509 113),Z6562,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3589,Z7463,(R u9 (R u1 Z414 1) 9)⟩,⟨Z1348,Z5019,Z1348,Z1348⟩,⟨(R u48 Z2035 48),Z5879,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z6780,Z2780,Z2780⟩⟩,⟨⟨Z658,Z3848,(R Z7583 u89 89),Z658⟩,⟨(R u32 Z1530 32),Z5237,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2223,Z6132,Z2223,Z2223⟩,⟨Z2982,(R Z6948 u89 89),Z2982,Z2982⟩⟩,⟨⟨Z921,Z4444,(R Z7717 u89 89),Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2346,(R Z6358 u89 89),Z2346,Z2346⟩,⟨Z3150,(R Z7121 u89 89),Z3150,Z3150⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3155,Z7130,(R u65 Z23 65)⟩,⟨(R Z930 u81 81),Z4496,(R Z7728 u89 89),(R Z930 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5493,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6369,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z287,Z3352,Z7268,Z287⟩,⟨Z1134,Z4848,Z1134,Z1134⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6573,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z459,Z3615,Z7470,Z459⟩,⟨Z1353,Z5040,Z1353,Z1353⟩,⟨(R u48 Z2047 48),Z5934,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2785,Z6789,Z2785,Z2785⟩⟩,⟨⟨(R Z667 u73 73),Z3861,Z7588,(R Z667 u73 73)⟩,⟨(R u32 Z1535 32),Z5253,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2228 75),Z6142,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2990,(R Z6960 u89 89),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z159,Z3192,(R Z7191 u89 89),Z159⟩,⟨Z1016,Z4704,Z7751,Z1016⟩,⟨Z1763,Z5557,Z1763,Z1763⟩,⟨(R u48 Z2405 48),Z6412,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z310,Z3433,Z7402,Z310⟩,⟨(R u85 Z1186 85),Z4888,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1962,Z5788,Z1962,Z1962⟩,⟨(R u116 Z2667 116),Z6612,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R Z506 u73 73),Z3654,Z7494,(R Z506 u73 73)⟩,⟨(R u75 Z1403 75),Z5072,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6012,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2823,(R Z6831 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z707,Z3880,Z7607,Z707⟩,⟨(R u32 Z1577 32),Z5275,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),(R Z6192 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3018,(R Z6989 u89 89),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3248,Z7218,(R Z189 u67 67)⟩,⟨Z1036,Z4750,Z7781,Z1036⟩,⟨Z1845,Z5615,Z1845,Z1845⟩,⟨(R u48 Z2456 48),(R Z6498 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3489,Z7421,(R Z347 u67 67)⟩,⟨(R u32 Z1219 32),Z4917,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,Z5814,Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6673,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z588 u11 11),Z3703,Z7527,(R Z588 u11 11)⟩,⟨(R u96 Z1445 96),Z5147,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2164,(R Z6058 u89 89),Z2164,Z2164⟩,⟨(R Z2866 u52 52),Z6864,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z748,Z4100,Z7629,Z748⟩,⟨(R u32 Z1628 32),Z5308,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2310,Z6226,Z2310,Z2310⟩,⟨(R Z3078 u52 52),Z7017,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨Z262,(R u48 (R u32 Z3283 32) 48),(R Z7247 u89 89),Z262⟩,⟨Z1113,Z4777,Z7817,Z1113⟩,⟨(R (R Z1892 u33 33) u53 53),Z5652,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2478 112),Z6541,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z385,Z3536,Z7450,Z385⟩,⟨(R (R Z1276 u17 17) u57 57),Z4936,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2019,Z5859,Z2019,Z2019⟩,⟨Z2764,Z6710,Z2764,Z2764⟩⟩,⟨⟨Z628,Z3816,Z7550,Z628⟩,⟨(R u85 Z1500 85),Z5203,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2184,Z6096,Z2184,Z2184⟩,⟨Z2946,(R Z6935 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4240,(R Z7704 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5427,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2335,Z6324,Z2335,Z2335⟩,⟨(R (R Z3131 u53 53) u57 57),Z7086,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3163,Z7140,(R u65 Z63 65)⟩,⟨(R Z934 u81 81),Z4536,Z7733,(R Z934 u81 81)⟩,⟨Z1749,Z5508,Z1749,Z1749⟩,⟨(R u112 Z2375 112),Z6376,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z291,Z3373,Z7273,Z291⟩,⟨Z1147,Z4857,Z1147,Z1147⟩,⟨Z1946,Z5743,Z1946,Z1946⟩,⟨(R u113 Z2553 113),Z6581,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,Z3619,Z7479,Z475⟩,⟨(R Z1357 u89 89),Z5059,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 Z2061 112),Z5956,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z2793 51),Z6797,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z676,Z3866,Z7593,Z676⟩,⟨(R u96 Z1549 96),Z5259,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2232,Z6152,Z2232,Z2232⟩,⟨Z2994,Z6964,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3206,Z7198,(R (R Z165 u2 2) u3 3)⟩,⟨Z1021,Z4734,Z7764,Z1021⟩,⟨(R u51 Z1773 51),Z5574,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2410 48),Z6420,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3451,Z7407,(R (R Z323 u3 3) u5 5)⟩,⟨(R u85 Z1190 85),Z4903,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1969,Z5798,Z1969,Z1969⟩,⟨(R u116 Z2671 116),Z6624,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z510 u73 73),Z3661,Z7499,(R Z510 u73 73)⟩,⟨(R Z1408 u89 89),Z5101,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2133 u73 73),Z6024,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z2834 u115 115),(R Z6837 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z717,Z3976,Z7611,Z717⟩,⟨(R u32 Z1582 32),Z5284,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2274 112),Z6197,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3032,Z6994,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3252,Z7223,(R u65 Z221 65)⟩,⟨(R u85 Z1076 85),Z4759,Z7792,(R u85 Z1076 85)⟩,⟨(R u116 Z1850 116),Z5622,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2462 48),(R Z6506 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3496,(R Z7436 u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1235 96),Z4921,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2002,Z5830,Z2002,Z2002⟩,⟨(R u113 (R u85 Z2720 85) 113),Z6680,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R u75 Z594 75),Z3716,Z7532,(R u75 Z594 75)⟩,⟨(R u96 Z1452 96),Z5164,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2169,Z6064,Z2169,Z2169⟩,⟨(R u116 Z2873 116),Z6875,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u75 Z763 75),Z4152,(R Z7689 u89 89),(R u75 Z763 75)⟩,⟨(R u32 Z1634 32),Z5342,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2314,Z6294,Z2314,Z2314⟩,⟨(R u116 Z3087 116),Z7029,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R u112 (R u96 Z3309 96) 112),Z7252,(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1117 u21 21),Z4781,Z7827,(R Z1117 u21 21)⟩,⟨Z1899,Z5671,Z1899,Z1899⟩,⟨(R u112 Z2482 112),Z6552,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z398,Z3559,Z7454,Z398⟩,⟨Z1315,Z5001,Z1315,Z1315⟩,⟨Z2023,Z5866,Z2023,Z2023⟩,⟨Z2773,Z6724,Z2773,Z2773⟩⟩,⟨⟨(R u9 Z637 9),Z3827,Z7562,(R u9 Z637 9)⟩,⟨(R u85 Z1507 85),Z5224,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2188,Z6104,Z2188,Z2188⟩,⟨Z2965,Z6939,Z2965,Z2965⟩⟩,⟨⟨Z883,Z4304,(R Z7709 u89 89),Z883⟩,⟨(R u96 Z1653 96),Z5453,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2339,Z6336,Z2339,Z2339⟩,⟨Z3138,Z7098,Z3138,Z3138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3176,Z7150,(R u65 Z67 65)⟩,⟨Z967,Z4604,Z7738,Z967⟩,⟨Z1755,Z5526,Z1755,Z1755⟩,⟨(R u112 Z2385 112),Z6388,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z295,Z3384,Z7277,Z295⟩,⟨(R Z1172 u21 21),Z4863,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1953,Z5749,Z1953,Z1953⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z498,Z3635,Z7484,Z498⟩,⟨Z1362,Z5064,Z1362,Z1362⟩,⟨(R u112 Z2070 112),Z5970,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2797,Z6809,Z2797,Z2797⟩⟩,⟨⟨Z693,Z3871,Z7597,Z693⟩,⟨(R u96 Z1559 96),Z5265,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2236,Z6160,Z2236,Z2236⟩,⟨Z2998,Z6969,Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z181,Z3211,Z7205,Z181⟩,⟨(R u116 Z1025 116),Z4740,Z7772,(R u116 Z1025 116)⟩,⟨(R Z1812 u115 115),Z5583,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2430 112),Z6436,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z330,Z3456,(R Z7412 u89 89),Z330⟩,⟨Z1194,Z4907,Z1194,Z1194⟩,⟨Z1973,Z5803,Z1973,Z1973⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6636,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u75 Z557 75),Z3668,(R Z7515 u89 89),(R u75 Z557 75)⟩,⟨(R u32 Z1420 32),Z5125,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z6034,Z2144,Z2144⟩,⟨(R Z2839 u115 115),Z6849,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z721,Z4052,Z7616,Z721⟩,⟨(R u96 Z1602 96),Z5290,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2281 112),Z6206,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3044,Z7004,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3258,(R Z7238 u89 89),(R u65 Z231 65)⟩,⟨(R u85 Z1084 85),Z4768,Z7798,(R u85 Z1084 85)⟩,⟨(R u116 Z1856 116),Z5633,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2469 48),(R Z6520 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z357,Z3510,(R Z7441 u89 89),Z357⟩,⟨(R u96 Z1242 96),Z4926,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,Z5834,Z2009,Z2009⟩,⟨Z2734,Z6692,Z2734,Z2734⟩⟩,⟨⟨Z605,Z3759,Z7537,Z605⟩,⟨Z1463,Z5183,Z1463,Z1463⟩,⟨Z2176,Z6074,Z2176,Z2176⟩,⟨Z2890,Z6900,Z2890,Z2890⟩⟩,⟨⟨(R u75 Z768 75),Z4172,(R Z7695 u89 89),(R u75 Z768 75)⟩,⟨(R u32 Z1639 32),Z5368,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2327,(R Z6308 u89 89),Z2327,Z2327⟩,⟨Z3105,Z7044,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z276,Z3328,Z7258,Z276⟩,⟨(R u85 Z1124 85),Z4804,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1912,Z5692,Z1912,Z1912⟩,⟨(R u112 Z2487 112),Z6557,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z404,Z3566,Z7459,Z404⟩,⟨Z1327,Z5014,Z1327,Z1327⟩,⟨Z2027,Z5871,Z2027,Z2027⟩,⟨Z2777,Z6756,Z2777,Z2777⟩⟩,⟨⟨Z652,Z3831,(R Z7579 u89 89),Z652⟩,⟨Z1519,Z5231,Z1519,Z1519⟩,⟨Z2217,Z6116,Z2217,Z2217⟩,⟨Z2975,Z6944,Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4404,(R Z7714 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5473,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2343,Z6343,Z2343,Z2343⟩,⟨Z3144,(R Z7118 u89 89),Z3144,Z3144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3184,Z7157,(R u65 Z71 65)⟩,⟨Z989,Z4660,Z7744,Z989⟩,⟨Z1759,Z5541,Z1759,Z1759⟩,⟨(R u112 Z2389 112),Z6400,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z299,Z3395,Z7290,Z299⟩,⟨Z1180,Z4871,Z1180,Z1180⟩,⟨Z1957,Z5759,Z1957,Z1957⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6597,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z502,Z3642,(R Z7490 u89 89),Z502⟩,⟨(R Z1383 u11 11),Z5068,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2076 112),(R Z5986 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2815,Z6816,Z2815,Z2815⟩⟩,⟨⟨Z702,Z3876,Z7602,Z702⟩,⟨(R u32 Z1573 32),Z5270,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2249 48),Z6180,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3006,(R Z6984 u89 89),Z3006,Z3006⟩⟩⟩,⟨⟨⟨Z185,Z3226,Z7211,Z185⟩,⟨(R u116 Z1030 116),Z4744,Z7777,(R u116 Z1030 116)⟩,⟨Z1818,Z5597,Z1818,Z1818⟩,⟨(R u112 Z2434 112),Z6448,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z340,Z3463,Z7416,Z340⟩,⟨(R u32 Z1209 32),Z4912,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5810,Z1977,Z1977⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6644,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3677,(R Z7521 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5143,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨(R Z2861 u52 52),Z6854,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z739,Z4072,Z7625,Z739⟩,⟨(R u96 Z1606 96),Z5304,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2295,Z6220,Z2295,Z2295⟩,⟨(R Z3050 u115 115),Z7008,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3262,(R Z7243 u89 89),(R u65 Z238 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z4773,Z7808,(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u116 Z1864 116),Z5641,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2474 112),(R Z6532 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z3528,Z7445,Z378⟩,⟨Z1250,Z4932,Z1250,Z1250⟩,⟨Z2015,Z5849,Z2015,Z2015⟩,⟨Z2754,Z6700,Z2754,Z2754⟩⟩,⟨⟨Z621,Z3764,Z7544,Z621⟩,⟨Z1482,Z5189,Z1482,Z1482⟩,⟨Z2180,Z6085,Z2180,Z2180⟩,⟨(R u113 Z2930 113),Z6908,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4220,(R Z7700 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5389,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2331,Z6314,Z2331,Z2331⟩,⟨Z3121,Z7073,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z283,Z3337,Z7263,Z283⟩,⟨(R u85 Z1128 85),Z4828,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1922,Z5706,Z1922,Z1922⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3591,Z7464,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1349,Z5020,Z1349,Z1349⟩,⟨(R u48 Z2038 48),Z5882,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,(R Z6782 u89 89),Z2781,Z2781⟩⟩,⟨⟨Z659,Z3854,(R Z7584 u89 89),Z659⟩,⟨(R u32 Z1531 32),Z5239,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2224 75),Z6133,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2984,Z6950,Z2984,Z2984⟩⟩,⟨⟨Z922,Z4452,(R Z7723 u89 89),Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5480,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2347,(R Z6360 u89 89),Z2347,Z2347⟩,⟨Z3151,(R Z7124 u89 89),Z3151,Z3151⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3156,Z7135,(R u65 Z30 65)⟩,⟨(R Z931 u81 81),Z4512,(R Z7729 u89 89),(R Z931 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5499,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6372,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z288,Z3357,Z7269,Z288⟩,⟨Z1139,Z4849,Z1139,Z1139⟩,⟨Z1934,Z5724,Z1934,Z1934⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6574,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u9 Z460 9),Z3616,Z7471,(R u9 Z460 9)⟩,⟨(R Z1354 u89 89),Z5053,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2048 48),Z5942,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2786,Z6790,Z2786,Z2786⟩⟩,⟨⟨(R Z669 u73 73),Z3862,Z7589,(R Z669 u73 73)⟩,⟨(R u96 Z1546 96),Z5254,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2229,Z6144,Z2229,Z2229⟩,⟨Z2991,Z6961,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z160,Z3193,Z7193,Z160⟩,⟨Z1017,Z4720,Z7752,Z1017⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨(R u48 Z2406 48),Z6413,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z320,Z3434,Z7403,Z320⟩,⟨(R u85 Z1187 85),Z4896,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1963,Z5791,Z1963,Z1963⟩,⟨(R u116 Z2668 116),Z6613,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R Z507 u73 73),Z3656,Z7496,(R Z507 u73 73)⟩,⟨Z1404,Z5078,Z1404,Z1404⟩,⟨Z2110,Z6014,Z2110,Z2110⟩,⟨Z2827,(R Z6832 u89 89),Z2827,Z2827⟩⟩,⟨⟨Z714,Z3881,Z7608,Z714⟩,⟨(R u32 Z1578 32),Z5280,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6193,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3028,(R Z6990 u89 89),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3249,Z7219,(R Z190 u67 67)⟩,⟨(R u85 Z1070 85),Z4751,Z7787,(R u85 Z1070 85)⟩,⟨Z1846,Z5618,Z1846,Z1846⟩,⟨(R u48 Z2457 48),(R Z6500 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3491,Z7422,(R Z348 u67 67)⟩,⟨(R u32 Z1221 32),Z4918,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1996,Z5815,Z1996,Z1996⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6676,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨(R Z590 u11 11),Z3708,Z7528,(R Z590 u11 11)⟩,⟨(R u96 Z1446 96),Z5157,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2166,(R Z6060 u89 89),Z2166,Z2166⟩,⟨(R u116 Z2867 116),Z6865,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R Z749 u11 11),Z4104,Z7630,(R Z749 u11 11)⟩,⟨(R u32 Z1629 32),Z5309,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2311,Z6228,Z2311,Z2311⟩,⟨(R u116 Z3080 116),Z7018,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨Z263,(R u48 (R u32 Z3284 32) 48),Z7248,Z263⟩,⟨Z1114,Z4778,Z7823,Z1114⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5658,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6542,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z386,Z3542,Z7451,Z386⟩,⟨Z1307,Z4969,Z1307,Z1307⟩,⟨Z2020,Z5862,Z2020,Z2020⟩,⟨Z2768,Z6712,Z2768,Z2768⟩⟩,⟨⟨(R u9 Z630 9),Z3817,Z7551,(R u9 Z630 9)⟩,⟨(R u85 Z1501 85),Z5211,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2185,Z6098,Z2185,Z2185⟩,⟨Z2958,Z6936,Z2958,Z2958⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4248,(R Z7705 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5429,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2336,Z6330,Z2336,Z2336⟩,⟨Z3132,Z7093,Z3132,Z3132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3164,Z7141,(R u65 Z64 65)⟩,⟨Z936,Z4584,Z7734,Z936⟩,⟨Z1750,Z5511,Z1750,Z1750⟩,⟨(R u112 Z2376 112),Z6381,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z292,Z3375,Z7274,Z292⟩,⟨Z1148,Z4858,Z1148,Z1148⟩,⟨Z1948,Z5744,Z1948,Z1948⟩,⟨(R u113 Z2554 113),Z6584,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z478,Z3620,Z7480,Z478⟩,⟨(R Z1358 u89 89),Z5060,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 Z2064 112),Z5960,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z2794 51),Z6799,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z678,Z3868,Z7594,Z678⟩,⟨(R u96 Z1556 96),Z5260,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2233 75),Z6153,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z2995,Z6966,Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z178,Z3207,Z7200,Z178⟩,⟨(R u116 Z1022 116),Z4735,Z7766,(R u116 Z1022 116)⟩,⟨(R u51 Z1782 51),Z5576,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2411 48),Z6422,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3452,Z7408,(R (R Z326 u3 3) u5 5)⟩,⟨Z1191,Z4904,Z1191,Z1191⟩,⟨Z1970,Z5799,Z1970,Z1970⟩,⟨(R u116 Z2672 116),Z6625,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u75 Z544 75),Z3663,(R Z7512 u89 89),(R u75 Z544 75)⟩,⟨Z1413,Z5103,Z1413,Z1413⟩,⟨(R Z2134 u73 73),Z6026,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2835 u115 115),Z6839,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z718,Z3984,Z7613,Z718⟩,⟨(R u96 Z1599 96),Z5287,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2275 112),Z6198,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3035,Z6999,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3253,Z7224,(R u65 Z225 65)⟩,⟨(R u85 Z1077 85),Z4760,Z7793,(R u85 Z1077 85)⟩,⟨Z1851,Z5623,Z1851,Z1851⟩,⟨(R u48 Z2464 48),(R Z6508 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z353,Z3498,(R Z7437 u89 89),Z353⟩,⟨(R u96 Z1236 96),Z4922,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z5831,Z2004,Z2004⟩,⟨(R u113 Z2724 113),Z6684,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u75 Z595 75),Z3733,Z7534,(R u75 Z595 75)⟩,⟨(R u96 Z1456 96),Z5167,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2170,Z6065,Z2170,Z2170⟩,⟨(R u116 Z2878 116),Z6879,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z765,Z4160,(R Z7690 u89 89),Z765⟩,⟨(R u32 Z1636 32),Z5353,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2315,Z6296,Z2315,Z2315⟩,⟨(R u116 Z3092 116),Z7032,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R u112 (R u96 Z3310 96) 112),Z7254,(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1119 u21 21),Z4782,Z7828,(R Z1119 u21 21)⟩,⟨Z1900,Z5678,Z1900,Z1900⟩,⟨(R u112 Z2483 112),Z6553,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z400,Z3560,Z7456,Z400⟩,⟨Z1316,Z5003,Z1316,Z1316⟩,⟨Z2024,Z5868,Z2024,Z2024⟩,⟨Z2774,Z6751,Z2774,Z2774⟩⟩,⟨⟨Z646,Z3828,Z7564,Z646⟩,⟨Z1508,Z5225,Z1508,Z1508⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R (R Z2968 u50 50) u57 57),Z6941,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z894,Z4344,(R Z7710 u89 89),Z894⟩,⟨(R u96 Z1654 96),Z5455,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2340,Z6338,Z2340,Z2340⟩,⟨Z3139,Z7100,Z3139,Z3139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3179,Z7153,(R u65 Z68 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4620,Z7739,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1756,Z5529,Z1756,Z1756⟩,⟨(R u112 Z2386 112),Z6392,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z296,Z3392,Z7284,Z296⟩,⟨(R u85 Z1175 85),Z4865,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3637,Z7485,Z499⟩,⟨Z1371,Z5065,Z1371,Z1371⟩,⟨(R u112 Z2071 112),Z5974,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z2804 51),Z6810,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z694,Z3873,Z7598,Z694⟩,⟨(R u96 Z1560 96),Z5266,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2242,Z6165,Z2242,Z2242⟩,⟨Z2999,Z6970,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z182,Z3222,Z7206,Z182⟩,⟨Z1027,Z4741,Z7773,Z1027⟩,⟨(R (R Z1814 u67 67) u115 115),Z5585,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z6437,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z334,Z3458,Z7413,Z334⟩,⟨Z1199,Z4908,Z1199,Z1199⟩,⟨Z1974,Z5805,Z1974,Z1974⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6638,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3670,(R Z7517 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1425 32),Z5137,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,Z6036,Z2145,Z2145⟩,⟨Z2840,Z6851,Z2840,Z2840⟩⟩,⟨⟨Z723,Z4056,Z7617,Z723⟩,⟨(R u96 Z1603 96),Z5293,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2285 112),Z6208,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3046 u115 115),Z7005,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3259,(R Z7239 u89 89),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z4769,Z7799,(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u116 Z1858 116),Z5634,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2471 48),(R Z6524 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z359,Z3514,(R Z7442 u89 89),Z359⟩,⟨(R u96 Z1244 96),Z4927,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,Z5837,Z2010,Z2010⟩,⟨Z2748,Z6694,Z2748,Z2748⟩⟩,⟨⟨Z617,Z3760,Z7538,Z617⟩,⟨Z1466,Z5184,Z1466,Z1466⟩,⟨Z2177,Z6076,Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z6903,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z769 75),Z4184,(R Z7696 u89 89),(R u75 Z769 75)⟩,⟨(R u32 Z1642 32),Z5375,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2328,Z6310,Z2328,Z2328⟩,⟨Z3108,Z7046,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z277,Z3331,Z7260,Z277⟩,⟨(R u85 Z1125 85),Z4812,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1918,Z5700,Z1918,Z1918⟩,⟨(R u113 Z2507 113),Z6560,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z405,Z3572,Z7460,Z405⟩,⟨Z1333,Z5016,Z1333,Z1333⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨Z2778,Z6757,Z2778,Z2778⟩⟩,⟨⟨Z653,Z3832,(R Z7580 u89 89),Z653⟩,⟨(R u32 Z1520 32),Z5232,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2218,(R Z6126 u89 89),Z2218,Z2218⟩,⟨Z2978,Z6945,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4432,(R Z7715 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5476,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2344,Z6344,Z2344,Z2344⟩,⟨Z3145,(R Z7119 u89 89),Z3145,Z3145⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3189,Z7167,Z87⟩,⟨Z992,Z4668,Z7746,Z992⟩,⟨Z1760,Z5543,Z1760,Z1760⟩,⟨(R u112 Z2390 112),(R Z6406 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z300,Z3397,Z7398,Z300⟩,⟨Z1181,Z4874,Z1181,Z1181⟩,⟨Z1958,Z5760,Z1958,Z1958⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6601,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z503,Z3644,Z7491,Z503⟩,⟨(R u75 Z1394 75),Z5069,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨Z2817,Z6817,Z2817,Z2817⟩⟩,⟨⟨Z703,Z3877,Z7603,Z703⟩,⟨(R u32 Z1574 32),Z5272,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),Z6182,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u51 Z3007 51),(R Z6985 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩⟩,⟨⟨⟨Z186,Z3228,Z7213,Z186⟩,⟨(R u116 Z1031 116),Z4746,Z7778,(R u116 Z1031 116)⟩,⟨Z1822,Z5600,Z1822,Z1822⟩,⟨(R u112 Z2435 112),(R Z6493 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z341,Z3465,Z7418,Z341⟩,⟨(R u32 Z1215 32),Z4913,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1989,Z5811,Z1989,Z1989⟩,⟨(R u116 Z2680 116),Z6646,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3680,Z7522,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5144,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2158,Z6048,Z2158,Z2158⟩,⟨(R Z2862 u52 52),Z6856,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z740,Z4088,Z7626,Z740⟩,⟨(R u96 Z1607 96),Z5305,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2303,Z6221,Z2303,Z2303⟩,⟨(R Z3051 u115 115),Z7009,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3264,(R Z7244 u89 89),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z4774,Z7810,(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1866,Z5645,Z1866,Z1866⟩,⟨(R u112 Z2475 112),Z6536,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z379,Z3530,Z7446,Z379⟩,⟨Z1255,Z4933,Z1255,Z1255⟩,⟨Z2016,Z5850,Z2016,Z2016⟩,⟨(R (R Z2755 u50 50) u53 53),Z6704,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z622,Z3810,Z7545,Z622⟩,⟨Z1485,Z5191,Z1485,Z1485⟩,⟨Z2181,Z6089,Z2181,Z2181⟩,⟨(R u113 Z2933 113),Z6910,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4224,(R Z7701 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5414,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2332,Z6318,Z2332,Z2332⟩,⟨(R (R Z3126 u53 53) u57 57),Z7075,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z284,Z3339,Z7264,Z284⟩,⟨(R u85 Z1129 85),Z4833,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1923,Z5707,Z1923,Z1923⟩,⟨(R u113 Z2516 113),Z6568,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3594,Z7466,(R u9 (R u1 Z423 1) 9)⟩,⟨Z1350,Z5024,Z1350,Z1350⟩,⟨(R u48 Z2039 48),Z5887,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,Z6784,Z2782,Z2782⟩⟩,⟨⟨Z660,Z3858,(R Z7585 u89 89),Z660⟩,⟨(R u32 Z1532 32),Z5242,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2225 75),Z6134,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2985,Z6952,Z2985,Z2985⟩⟩,⟨⟨Z923,Z4456,(R Z7724 u89 89),Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5483,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2349 48),Z6361,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3152,(R Z7125 u89 89),Z3152,Z3152⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3157,Z7136,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z932 u81 81),Z4520,(R Z7730 u89 89),(R Z932 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5501,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6373,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z289,Z3359,Z7270,Z289⟩,⟨Z1140,Z4850,Z1140,Z1140⟩,⟨Z1943,Z5727,Z1943,Z1943⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6575,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z471,Z3617,Z7472,Z471⟩,⟨(R Z1355 u89 89),Z5056,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2050 48),Z5951,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2787,Z6791,Z2787,Z2787⟩⟩,⟨⟨(R Z670 u73 73),Z3863,Z7590,(R Z670 u73 73)⟩,⟨(R u96 Z1547 96),Z5256,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2230 75),Z6149,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2992,Z6962,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z161,Z3204,Z7194,Z161⟩,⟨Z1018,Z4732,Z7753,Z1018⟩,⟨Z1770,Z5562,Z1770,Z1770⟩,⟨(R u48 Z2407 48),Z6415,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3437,Z7404,(R (R Z321 u3 3) u5 5)⟩,⟨(R u85 Z1188 85),Z4897,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1967,Z5792,Z1967,Z1967⟩,⟨(R u116 Z2669 116),Z6616,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R Z508 u73 73),Z3658,Z7497,(R Z508 u73 73)⟩,⟨(R u75 Z1405 75),Z5083,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2121,Z6020,Z2121,Z2121⟩,⟨Z2828,(R Z6835 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z715,Z3885,Z7609,Z715⟩,⟨(R u32 Z1579 32),Z5281,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z6194,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3029,(R Z6991 u89 89),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3250,Z7220,(R Z191 u67 67)⟩,⟨(R u85 Z1071 85),Z4757,Z7788,(R u85 Z1071 85)⟩,⟨(R u116 Z1847 116),Z5619,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2460 48),(R Z6502 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3493,(R Z7434 u89 89),(R Z349 u67 67)⟩,⟨(R u96 Z1229 96),Z4919,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1997,Z5816,Z1997,Z1997⟩,⟨(R u113 Z2718 113),Z6677,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z591,Z3710,Z7529,Z591⟩,⟨(R u96 Z1450 96),Z5160,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2167,Z6061,Z2167,Z2167⟩,⟨Z2870,Z6866,Z2870,Z2870⟩⟩,⟨⟨(R u75 Z761 75),Z4116,Z7632,(R u75 Z761 75)⟩,⟨(R u32 Z1630 32),Z5310,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2312,Z6232,Z2312,Z2312⟩,⟨Z3081,Z7019,Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z267,(R u112 (R u96 Z3300 96) 112),Z7249,Z267⟩,⟨Z1115,Z4779,Z7824,Z1115⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5661,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6544,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z391,Z3553,Z7452,Z391⟩,⟨Z1312,Z4981,Z1312,Z1312⟩,⟨Z2021,Z5864,Z2021,Z2021⟩,⟨Z2770,(R Z6720 u89 89),Z2770,Z2770⟩⟩,⟨⟨(R u9 Z631 9),Z3823,Z7558,(R u9 Z631 9)⟩,⟨Z1502,Z5217,Z1502,Z1502⟩,⟨Z2186,Z6100,Z2186,Z2186⟩,⟨Z2959,Z6937,Z2959,Z2959⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4288,(R Z7707 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5430,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2337,Z6332,Z2337,Z2337⟩,⟨Z3133,(R Z7096 u89 89),Z3133,Z3133⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3166,Z7143,(R u65 Z65 65)⟩,⟨(R u51 Z945 51),Z4592,Z7736,(R u51 Z945 51)⟩,⟨Z1751,Z5516,Z1751,Z1751⟩,⟨(R u112 Z2377 112),Z6384,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z293,Z3378,Z7275,Z293⟩,⟨Z1167,Z4860,Z1167,Z1167⟩,⟨Z1950,Z5745,Z1950,Z1950⟩,⟨(R u113 Z2555 113),Z6585,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z496,Z3632,Z7481,Z496⟩,⟨Z1359,Z5062,Z1359,Z1359⟩,⟨(R u112 Z2065 112),Z5962,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2795,Z6804,Z2795,Z2795⟩⟩,⟨⟨Z680,Z3869,Z7595,Z680⟩,⟨(R u96 Z1557 96),Z5263,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2234 75),Z6154,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z2996,Z6967,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z179,Z3208,Z7202,Z179⟩,⟨Z1023,Z4736,Z7769,Z1023⟩,⟨(R (R Z1787 u3 3) u33 33),Z5579,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2428 112),Z6424,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z328,Z3454,Z7409,Z328⟩,⟨Z1192,Z4905,Z1192,Z1192⟩,⟨Z1971,Z5800,Z1971,Z1971⟩,⟨(R u116 Z2673 116),Z6628,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u75 Z545 75),Z3665,(R Z7513 u89 89),(R u75 Z545 75)⟩,⟨(R u32 Z1414 32),Z5105,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2135 u73 73),Z6030,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z2836 u115 115),Z6841,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z719,Z4016,Z7614,Z719⟩,⟨(R u96 Z1600 96),Z5288,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2279 112),Z6200,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3038,Z7001,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3254,Z7225,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1082 85),Z4763,Z7794,(R u85 Z1082 85)⟩,⟨(R u116 Z1852 116),Z5624,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2465 48),(R Z6516 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z354,Z3500,(R Z7439 u89 89),Z354⟩,⟨(R u96 Z1238 96),Z4923,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,Z5832,Z2006,Z2006⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6685,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u75 Z599 75),Z3756,Z7535,(R u75 Z599 75)⟩,⟨(R u96 Z1457 96),Z5177,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2171,Z6066,Z2171,Z2171⟩,⟨(R u116 Z2879 116),Z6881,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z766,Z4164,(R Z7692 u89 89),Z766⟩,⟨(R u32 Z1637 32),Z5362,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨(R u116 Z3093 116),Z7034,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3318,Z7255,(R (R Z272 u2 2) u5 5)⟩,⟨Z1121,Z4789,Z7830,Z1121⟩,⟨Z1901,Z5679,Z1901,Z1901⟩,⟨(R u112 Z2484 112),Z6554,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z401,Z3561,Z7457,Z401⟩,⟨Z1317,Z5007,Z1317,Z1317⟩,⟨Z2025,Z5869,Z2025,Z2025⟩,⟨Z2775,(R Z6753 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z647,Z3829,Z7566,Z647⟩,⟨(R u85 Z1512 85),Z5227,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2203,Z6112,Z2203,Z2203⟩,⟨(R (R Z2970 u50 50) u57 57),Z6942,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4352,(R Z7711 u89 89),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1655 96),Z5459,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2341,Z6340,Z2341,Z2341⟩,⟨Z3141,Z7103,Z3141,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3181,Z7154,(R u65 Z69 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4644,Z7740,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1757,Z5531,Z1757,Z1757⟩,⟨(R u112 Z2387 112),Z6396,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z297,Z3393,Z7285,Z297⟩,⟨(R u85 Z1177 85),Z4866,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1955,Z5752,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6594,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z500,Z3639,Z7486,Z500⟩,⟨Z1375,Z5066,Z1375,Z1375⟩,⟨(R u112 Z2073 112),Z5976,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z2805 51),Z6811,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z695,Z3874,Z7600,Z695⟩,⟨(R u96 Z1561 96),Z5267,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2243 48),Z6174,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u51 Z3004 51),(R Z6982 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩⟩,⟨⟨⟨Z183,Z3224,Z7207,Z183⟩,⟨(R u116 Z1028 116),Z4742,Z7774,(R u116 Z1028 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5586,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6440,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z335,Z3460,Z7414,Z335⟩,⟨(R u32 Z1203 32),Z4910,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6640,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3672,(R Z7518 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5139,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2146,Z6042,Z2146,Z2146⟩,⟨Z2843,Z6852,Z2843,Z2843⟩⟩,⟨⟨Z724,Z4060,Z7623,Z724⟩,⟨(R u96 Z1604 96),Z5298,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2286 112),Z6216,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3047 u115 115),Z7006,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3260,(R Z7240 u89 89),(R u65 Z233 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z4770,Z7800,(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u116 Z1860 116),Z5636,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2472 112),(R Z6526 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z360,Z3515,(R Z7443 u89 89),Z360⟩,⟨(R u96 Z1245 96),Z4928,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2013,Z5845,Z2013,Z2013⟩,⟨Z2749,Z6696,Z2749,Z2749⟩⟩,⟨⟨Z618,Z3762,Z7539,Z618⟩,⟨Z1476,Z5185,Z1476,Z1476⟩,⟨Z2178,Z6081,Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R Z6906 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z774,Z4200,(R Z7697 u89 89),Z774⟩,⟨(R u96 Z1643 96),Z5386,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨Z3109,Z7050,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z281,Z3333,Z7261,Z281⟩,⟨(R u85 Z1126 85),Z4816,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1919,Z5701,Z1919,Z1919⟩,⟨(R u113 Z2508 113),Z6561,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3574,Z7461,(R u9 (R u1 Z411 1) 9)⟩,⟨Z1347,Z5017,Z1347,Z1347⟩,⟨Z2029,Z5874,Z2029,Z2029⟩,⟨Z2779,Z6779,Z2779,Z2779⟩⟩,⟨⟨Z654,Z3847,(R Z7581 u89 89),Z654⟩,⟨(R u32 Z1522 32),Z5233,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2219 75),Z6129,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2979,Z6946,Z2979,Z2979⟩⟩,⟨⟨Z920,Z4440,(R Z7716 u89 89),Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5478,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2345,Z6346,Z2345,Z2345⟩,⟨Z3147,(R Z7120 u89 89),Z3147,Z3147⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3190,Z7168,Z141⟩,⟨(R Z1014 u52 52),Z4688,Z7749,(R Z1014 u52 52)⟩,⟨Z1761,Z5554,Z1761,Z1761⟩,⟨(R u48 Z2402 48),(R Z6408 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z308,Z3399,(R Z7400 u89 89),Z308⟩,⟨Z1184,Z4875,Z1184,Z1184⟩,⟨Z1959,Z5773,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6604,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z504,Z3647,Z7492,Z504⟩,⟨Z1395,Z5070,Z1395,Z1395⟩,⟨Z2084,Z6002,Z2084,Z2084⟩,⟨Z2821,(R Z6829 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z704,Z3878,Z7604,Z704⟩,⟨(R u32 Z1575 32),Z5273,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z6184,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u51 Z3008 51),(R Z6987 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩⟩,⟨⟨⟨Z187,Z3234,(R Z7216 u89 89),Z187⟩,⟨(R u116 Z1034 116),Z4747,Z7779,(R u116 Z1034 116)⟩,⟨(R Z1843 u52 52),Z5603,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2436 112),(R Z6494 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z342,Z3467,Z7419,Z342⟩,⟨(R u32 Z1216 32),Z4915,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1990,Z5812,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6648,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z3686,Z7524,Z565⟩,⟨(R u96 Z1440 96),Z5145,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2159,Z6050,Z2159,Z2159⟩,⟨Z2864,Z6859,Z2864,Z2864⟩⟩,⟨⟨(R Z746 u11 11),Z4092,Z7627,(R Z746 u11 11)⟩,⟨(R u96 Z1608 96),Z5306,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2305,Z6222,Z2305,Z2305⟩,⟨Z3075,Z7012,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z247,(R u48 (R u32 Z3274 32) 48),(R Z7245 u89 89),Z247⟩,⟨Z1095,Z4775,Z7813,Z1095⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z6537,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z380,Z3531,Z7448,Z380⟩,⟨(R u9 Z1257 9),Z4934,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2017,Z5852,Z2017,Z2017⟩,⟨(R (R Z2757 u50 50) u53 53),Z6705,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u9 Z624 9),Z3813,Z7547,(R u9 Z624 9)⟩,⟨(R Z1487 u21 21),Z5192,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2182,Z6092,Z2182,Z2182⟩,⟨(R u113 Z2936 113),Z6914,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4228,(R Z7702 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5417,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2333,Z6320,Z2333,Z2333⟩,⟨(R (R Z3127 u53 53) u57 57),Z7080,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z285,Z3341,Z7265,Z285⟩,⟨(R u85 Z1130 85),Z4837,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u113 Z2518 113),Z6569,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3595,Z7467,(R u9 (R u1 Z424 1) 9)⟩,⟨Z1351,Z5027,Z1351,Z1351⟩,⟨(R u48 Z2044 48),Z5895,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2783,Z6786,Z2783,Z2783⟩⟩,⟨⟨(R Z665 u73 73),Z3859,(R Z7586 u89 89),(R Z665 u73 73)⟩,⟨(R u32 Z1533 32),Z5243,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2226,Z6136,Z2226,Z2226⟩,⟨Z2988,Z6955,Z2988,Z2988⟩⟩,⟨⟨Z926,Z4460,(R Z7725 u89 89),Z926⟩,⟨Z1712,Z5484,Z1712,Z1712⟩,⟨(R u48 Z2352 48),Z6364,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3153,(R Z7126 u89 89),Z3153,Z3153⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42691 ok42691)
