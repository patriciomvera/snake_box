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
private def s41102 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 2089087) (lf 8781397857995132813332) (lf 1138821)) (node (lf 1368103) (lf 8043699229632225706000) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 9371873831031705026614) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1157554858015686698) (lf 6376087639) (lf 6376087639))) (node (node (lf 112709673787525) (lf 3408159) (lf 9224254827052323602458) (lf 112709673787525)) (node (lf 130304007577741) (lf 8043537106642709839900) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416439435) (lf 8855419056655101018196) (lf 120410416439435) (lf 120410416439435)) (node (lf 16711753897) (lf 8781316786604770230280) (lf 16711753897) (lf 16711753897))) (node (node (lf 29139004497941) (lf 3391829) (lf 7748515307749944885286) (lf 29139004497941)) (node (lf 16241836212) (lf 9150422816960100646942) (lf 16241836212) (lf 16241836212)) (node (lf 16174948559) (lf 1157532865769537548) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485231) (lf 6125057699778824273932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 7526956208386795044880) (lf 8781596046065551425610) (lf 1286173)) (node (lf 67624193450011) (lf 9298086849239174463532) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 1157532866709061658) (lf 14564384969) (lf 14564384969)) (node (lf 13798732086666477617206) (lf 6125057700878335901710) (lf 13798732086666477617206) (lf 13798732086666477617206)))) (node (node (node (lf 40134926016521) (lf 9445881521099733975230) (lf 7748542319452104507412) (lf 40134926016521)) (node (lf 92919941079177) (lf 9372080975723843518480) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459212463857270853) (lf 8855364999165921312826) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 1157560357318737988) (lf 17114587343) (lf 17114587343))) (node (node (lf 43433863553039) (lf 3244331) (lf 9076870025646728658970) (lf 43433863553039)) (node (lf 34637770711055) (lf 7600896313666168111132) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 9372081016405773746266) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 9002758780282980319240) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087519273109) (lf 3260781) (lf 9224317884044176670758) (lf 954862087519273109)) (node (lf 16443154581) (lf 9298140884738121613342) (lf 16443154581) (lf 16443154581)) (node (lf 133055538446547) (lf 725164211931660302) (lf 133055538446547) (lf 133055538446547)) (node (lf 16175194289) (lf 9076545758776975998988) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914386137229) (lf 8043483056850111528976) (lf 9224480037820018114642) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 7600896323561772761134) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 1157562553523453978) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712130805) (lf 7748398200965493506062) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 900803498022609028) (lf 3416479) (lf 6125057707475405668378) (lf 900803498022609028)) (node (lf 163830319906859) (lf 8043555118842196099096) (lf 163830319906859) (lf 163830319906859)) (node (lf 14430101705) (lf 9298077857433082495048) (lf 14430101705) (lf 14430101705)) (node (lf 2105565) (lf 1108000967859552338) (lf 2105565) (lf 2105565))) (node (node (lf 927837190414786698) (lf 3350935) (lf 9002776810074652622884) (lf 927837190414786698)) (node (lf 7010555477762724118670) (lf 8855419025868775440412) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1157503178686709768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 9224317867551502254088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573028833030774792) (lf 3342709) (lf 9224254835848416624682) (lf 10330573028833030774792)) (node (lf 12819292327) (lf 9298077839840896450600) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 1071945231530573838) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 9076707888363561631756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12819095707) (lf 8043537100045640073232) (lf 12819095707) (lf 12819095707)) (node (lf 16980091061) (lf 9298086850338686091310) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 1157560355171254308) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067229371) (lf 9076743918260092289038) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 24740957921293) (lf 3440913) (lf 9002758790178584969242) (lf 24740957921293)) (node (lf 24741897609229) (lf 9372026936926361485336) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 9371927886321861476428) (lf 14027399365) (lf 14027399365)) (node (lf 16443613413) (lf 6124949611188743929864) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697043081) (lf 3490121) (lf 9003074047650059616292) (lf 114908697043081)) (node (lf 11879702701) (lf 9371720695450234617886) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 1157559253780561928) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023))) (node (node (lf 6107389979) (lf 3391869) (lf 7748542345840383574084) (lf 6107389979)) (node (lf 8120639513) (lf 7600896322462261133356) (lf 8120639513) (lf 8120639513)) (node (lf 14967038163) (lf 945844442366623764) (lf 14967038163) (lf 14967038163)) (node (lf 139104664330421) (lf 6272559595874242691086) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29140078370853) (lf 8855220860888101011472) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 8855355988668131672116) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 1071947979437228070) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084829) (lf 9224065672569438814228) (lf 68727732084829) (lf 68727732084829))))) (node (node (node (node (lf 11074084997) (lf 69827243663455) (lf 7231889370199221420052) (lf 11074084997)) (node (lf 100067236446375) (lf 8043708236831480463376) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548449) (lf 9298140897932261146678) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1107978977626996778) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093893) (lf 3178789) (lf 9002920919765170602010) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 7527046286976412385308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173263995018) (lf 9298239993616737894484) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 136354744303784) (lf 7231817306008113594376) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 86321931657349) (lf 3391835) (lf 9076680881059448520742) (lf 86321931657349)) (node (lf 64325524299813) (lf 7600977379558972555294) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 1157540562351046668) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913600174) (lf 7748371178268217606156) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 33537051025421) (lf 5829873768000938803216) (lf 9076861044835752968266) (lf 33537051025421)) (node (lf 12685107371) (lf 9298113870836938735660) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 1157540563290570778) (lf 14564368537) (lf 14564368537)) (node (lf 140204310421719) (lf 9076536752677232869390) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1188989886728962057) (lf 1056895) (lf 8707809040083765051412) (lf 1188989886728962057)) (node (lf 11342766217) (lf 7526974227183351070744) (lf 11342766217) (lf 11342766217)) (node (lf 117111747322053) (lf 9150539925943575281722) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1062960573539254346) (lf 778329) (lf 778329))) (node (node (lf 1216014783430656015) (lf 3375405) (lf 6272640672762163413028) (lf 1216014783430656015)) (node (lf 97318524510351) (lf 9297996768450533867548) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 9372081032898448162936) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 7748398197666958622728) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429708441) (lf 3309935) (lf 9224434977634488516646) (lf 14429708441)) (node (lf 134702859460773) (lf 9298275992726942973982) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 747686058359308302) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464107209818288) (lf 8707628891700623392780) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8117414157133615939732) (lf 6198817656675055681552) (lf 9076897093423981297774) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 9371783754641110941742) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 1157518573728776228) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114361) (lf 7748515294555805351950) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 7748371185964799000602) (lf 9597722763)) (node (lf 96218878664843) (lf 7600842268271616311320) (lf 96218878664843) (lf 96218878664843)) (node (lf 1753294) (lf 8855365009061525962828) (lf 1753294) (lf 1753294)) (node (lf 1777825) (lf 1099008062255956076) (lf 1777825) (lf 1777825))) (node (node (lf 9346855575561) (lf 3473729) (lf 8781532974780047196196) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 9372026939125384740892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 738678858701897736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 9224479997138087886856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14563877013) (lf 3408249) (lf 8781596028473365381162) (lf 14563877013)) (node (lf 16577388711) (lf 7527055302971760164908) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 1107974028549603342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675407239156768820) (lf 9076743917160580661260) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14966579343) (lf 7527046280379342618640) (lf 14966579343) (lf 14966579343)) (node (lf 4228341815) (lf 9298140893534214635566) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 1157518573862993958) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578791611) (lf 9003083042754686468110) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 1206988891270283277) (lf 3391763) (lf 7453250302382673575962) (lf 1206988891270283277)) (node (lf 59926403915789) (lf 6420178592157042720796) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 9298276018015710412876) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547813) (lf 8781280757807751200776) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252850312) (lf 3244363) (lf 9224443983734231646244) (lf 7674638256168252850312)) (node (lf 11879686313) (lf 8855220868584682405918) (lf 11879686313) (lf 11879686313)) (node (lf 16040714383) (lf 1157503178955145228) (lf 16040714383) (lf 16040714383)) (node (lf 62129856700463) (lf 8781316788803793485836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102814874558603) (lf 3506557) (lf 8707809066472044118084) (lf 102814874558603)) (node (lf 16711622839) (lf 7527172396562072010796) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 1157555956050935828) (lf 16577716439) (lf 16577716439)) (node (lf 9150688575524852891828) (lf 8781316789903305113614) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 160532187676709) (lf 9371765723749927010320) (lf 160532187676709) (lf 160532187676709)) (node (lf 12819226783) (lf 9298140896832749518900) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 1157559255793827878) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 7453223277486374420500) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 13221601413) (lf 115457138711704186097745982) (lf 8781415872393642328084) (lf 13221601413)) (node (lf 1384489) (lf 9298113855443775946768) (lf 1384489) (lf 1384489)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 1157536168062566468) (lf 8523603999) (lf 8523603999))) (node (node (lf 7526974222789667537028) (lf 3309861) (lf 9002956948562189631514) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 6715398554930970476572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458688581) (lf 9298239994716249522262) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 7231862342004387381256) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235077) (lf 3408225) (lf 8781559997477323096102) (lf 117108257235077)) (node (lf 12416622757) (lf 9371864810638310735902) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 1157555955514064908) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 9076536751577721241612) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663781805736280084) (lf 6641530507245635469328) (lf 8781713144053909782610) (lf 85837127663781805736280084)) (node (lf 12819325099) (lf 9371927868729675431980) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 1157555956453589018) (lf 1794139) (lf 1794139)) (node (lf 1144050661371822262) (lf 7748380186566983991310) (lf 1144050661371822262) (lf 1144050661371822262)))) (node (node (node (lf 92919001325701) (lf 2105599) (lf 9224317874148572020756) (lf 92919001325701)) (node (lf 11342749833) (lf 8043492068447412797464) (lf 11342749833) (lf 11342749833)) (node (lf 125908377247941) (lf 9298140900131284402234) (lf 125908377247941) (lf 125908377247941)) (node (lf 106390194915959185433296928) (lf 1107996569813041226) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124972175) (lf 3359023) (lf 8707610890496253411364) (lf 113810124972175)) (node (lf 131403519221903) (lf 8855355975473992138780) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 88521021857818) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 9002893888271801679880) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14362591384) (lf 3441009) (lf 9224471006431507546150) (lf 14362591384)) (node (lf 1396149973103861798) (lf 8043555127638289121320) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 102762974726248130400632852) (lf 882794047180668942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007283) (lf 9224137725765430362124) (lf 2007283) (lf 2007283))) (node (node (lf 34636696870927) (lf 7526983229984559317008) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107757) (lf 8043699246124900122670) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 1157536165915082788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827377979451) (lf 7748542316153569624078) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 10403045515) (lf 3178765) (lf 9076536759274302636058) (lf 10403045515)) (node (lf 129204227498123) (lf 8043618169236979400728) (lf 129204227498123) (lf 129204227498123)) (node (lf 14027399365) (lf 8855392030659290234956) (lf 14027399365) (lf 14027399365)) (node (lf 1925349) (lf 1157559260625666158) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898505) (lf 3178821) (lf 8781559996377811468324) (lf 44531361898505)) (node (lf 3288719401) (lf 8043537107742221467678) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330831) (lf 1157518571849728008) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298240007368016167116) (lf 7748272099076415275020) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 32437673631771) (lf 3506553) (lf 8781713122063677227050) (lf 32437673631771)) (node (lf 16577388711) (lf 9297942734051098345516) (lf 16577388711) (lf 16577388711)) (node (lf 9003002017000365523092) (lf 738678859507204116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 9076861010750892507148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 270365) (lf 9297933711458680799248) (lf 270365) (lf 270365)) (node (lf 4228309039) (lf 9372026949020989390894) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 1157536166049300518) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501134042) (lf 6125012668180596998164) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 86321394720907) (lf 3490073) (lf 9002776804577094483994) (lf 86321394720907)) (node (lf 97318390292621) (lf 7600770212876601507868) (lf 97318390292621) (lf 97318390292621)) (node (lf 181425459019851) (lf 9298140911126400680014) (lf 181425459019851) (lf 181425459019851)) (node (lf 974887) (lf 7748272096877392019464) (lf 974887) (lf 974887))) (node (node (lf 679963) (lf 3391821) (lf 7453250308979743342630) (lf 679963)) (node (lf 16174686377) (lf 8855247890182446678046) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1157509776025010188) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 6051225687487578062860) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194820747) (lf 3473791) (lf 9224317900536851087428) (lf 120407194820747)) (node (lf 12416524441) (lf 8043699245025388494892) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 1157562553120800788) (lf 5973401625) (lf 5973401625)) (node (lf 8523817079) (lf 6051225688587089690638) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517145063557) (lf 8043618164838932889616) (lf 99517145063557) (lf 99517145063557)) (node (lf 516153) (lf 9298276004821570879540) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 1157562554328760358) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 9002749779680795328532) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 7231862348606289805445) (lf 140204578824383) (lf 7748515297854340235284) (lf 7231862348606289805445)) (node (lf 10920724719606218145800) (lf 9298140877041540218896) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445588753034933305504) (lf 8855355991966666555450) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 1071964474259128388) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046286980976582788) (lf 3506473) (lf 9003074042152501477402) (lf 7527046286980976582788)) (node (lf 34637770743847) (lf 8855220867485170778140) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710733) (lf 9298239996915272777818) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 7453232278088559411208) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3514795) (lf 8707809049979369701414) (lf 117110136348821)) (node (lf 12685058197) (lf 8043735266125826129950) (lf 12685058197) (lf 12685058197)) (node (lf 133605361377491) (lf 1125988426924900364) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323012656) (lf 7748380185467472363532) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 103914386186389) (lf 7526974222785304559632) (lf 9003083080138081812562) (lf 103914386186389)) (node (lf 12550758555) (lf 9372062976718496792620) (lf 12550758555) (lf 12550758555)) (node (lf 67626206978075) (lf 1107974029354909722) (lf 67626206978075) (lf 67626206978075)) (node (lf 2039929) (lf 9076545759876487626766) (lf 2039929) (lf 2039929)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 9003083046053221351444) (lf 110511187435657)) (node (lf 1400875) (lf 6420223625954293252120) (lf 1400875) (lf 1400875)) (node (lf 1026937276964864197) (lf 9298276008120105762874) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105567) (lf 1157554860700041298) (lf 2105567) (lf 2105567))) (node (node (lf 113811198697611) (lf 3359031) (lf 9224119724561060380708) (lf 113811198697611)) (node (lf 131404458746027) (lf 9371873816738053865500) (lf 131404458746027) (lf 131404458746027)) (node (lf 121509793800333) (lf 141303619682337) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 9076707886164538376200) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1253401) (lf 3539313) (lf 8707746001783609655338) (lf 1253401)) (node (lf 1515703) (lf 9371765736944066543656) (lf 1515703) (lf 1515703)) (node (lf 134704470319301) (lf 945844441963970574) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 9002893890470824935436) (lf 16846315731) (lf 16846315731))) (node (node (lf 10551960982613844549658) (lf 9371657637358869921808) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685107357) (lf 7822347324439237607470) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 1071946882073083940) (lf 138003542139083) (lf 138003542139083)) (node (lf 1702429936633724986) (lf 9076707889463073259534) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 13624369291) (lf 3211535) (lf 7453232287984164061210) (lf 13624369291)) (node (lf 1053937981860438154) (lf 9298077831044803428376) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1712329) (lf 8855401037858544992332) (lf 1712329) (lf 1712329)) (node (lf 1941733) (lf 1157560360539963508) (lf 1941733) (lf 1941733))) (node (node (lf 82209907429036952849055752) (lf 3293509) (lf 8781596025174830497828) (lf 82209907429036952849055752)) (node (lf 7583703085) (lf 7822194193255813709854) (lf 7583703085) (lf 7583703085)) (node (lf 16040730831) (lf 945844441561317384) (lf 16040730831) (lf 16040730831)) (node (lf 9298226494919463764140) (lf 5682263784414951669772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 50031738724379) (lf 3277179) (lf 9076870034442821681194) (lf 50031738724379)) (node (lf 3825639449) (lf 9371756731943835041836) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 1157518572655034388) (lf 14564384979) (lf 14564384979)) (node (lf 136905641205941) (lf 9224479999337111142412) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1319069) (lf 7527055287578597376016) (lf 1319069) (lf 1319069)) (node (lf 8523341855) (lf 9371765743541136310324) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956382669815962) (lf 1062940782329954342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 7748326146669990330388) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 112710479093899) (lf 3473693) (lf 7748515301152875118618) (lf 112710479093899)) (node (lf 130303739125925) (lf 9297870667660967264284) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314784459) (lf 9372026966613175435342) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369576617) (lf 9224011622776840503304) (lf 15369576617) (lf 15369576617))) (node (node (lf 3556974613) (lf 3162451) (lf 9002776811174164250662) (lf 3556974613)) (node (lf 16308986037) (lf 7527109338470707314718) (lf 16308986037) (lf 16308986037)) (node (lf 5436416017) (lf 1157516373094875148) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735759) (lf 7748326142271943819276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 981871590655615114) (lf 6198790635077291409424) (lf 9076870048736472842308) (lf 981871590655615114)) (node (lf 67624059232299) (lf 9371864818334892130348) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 1157516374034399258) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 8707556835206096961550) (lf 8121147447) (lf 8121147447))) (node (node (lf 1026919682631073957) (lf 8043681215233716191248) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 466993) (lf 9371846809433940754486) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 1157536166317735978) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131196) (lf 7231871355800711905300) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 1130628) (lf 69827243729007) (lf 9002758786880050085908) (lf 1130628)) (node (lf 3154452519) (lf 8855355968876922372112) (lf 3154452519) (lf 3154452519)) (node (lf 1564833) (lf 8043735279319965663286) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 1071950180607967274) (lf 6376087631) (lf 6376087631))) (node (node (lf 95118293082253) (lf 3440927) (lf 7748542322750639390746) (lf 95118293082253)) (node (lf 130304812884133) (lf 6420241642551826022428) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173398221003) (lf 9150566961834990714964) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136355549839560) (lf 9076464691784659927048) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 46731190542357) (lf 3490133) (lf 8707745999584586399782) (lf 46731190542357)) (node (lf 16241868980) (lf 9297996769550045495326) (lf 16241868980) (lf 16241868980)) (node (lf 14027448465) (lf 909815644810723340) (lf 14027448465) (lf 14027448465)) (node (lf 140203773255855) (lf 6272631652368769122316) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 15944730714125) (lf 8043465042451602014224) (lf 9076743951245441122378) (lf 15944730714125)) (node (lf 67623924883483) (lf 9371873825534146887724) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885015) (lf 909815645750247450) (lf 16711885015) (lf 16711885015)) (node (lf 140204444672215) (lf 7231862345302922264590) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 40134926082057) (lf 9445881521099197104318) (lf 8707773011286746021908) (lf 40134926082057)) (node (lf 11342766245) (lf 5829873772398985314328) (lf 11342766245) (lf 11342766245)) (node (lf 178125984563269) (lf 9298086856935755857978) (lf 178125984563269) (lf 178125984563269)) (node (lf 14966972575) (lf 1157562556342026308) (lf 14966972575) (lf 14966972575))) (node (node (lf 43433863667727) (lf 3260715) (lf 9224443978236673507354) (lf 43433863667727)) (node (lf 61026049777679) (lf 8043618171436002656284) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 9298276037806919712880) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 9076545756577952743432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087250813060) (lf 3309933) (lf 8781713119864653971494) (lf 954862087250813060)) (node (lf 101716973625493) (lf 9371927861033094037534) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1157509776159227918) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 9224119711366920847372) (lf 16175177937) (lf 16175177937))) (node (node (lf 121506572181645) (lf 8855139796094808195088) (lf 9076870070726705397868) (lf 121506572181645)) (node (lf 4094124085) (lf 8043618181331607306286) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195803) (lf 747687708901818404) (lf 67626341195803) (lf 67626341195803)) (node (lf 16712130777) (lf 8781415869095107444750) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 900812294115631236) (lf 3449251) (lf 6272631660065350516762) (lf 900812294115631236)) (node (lf 163831125213227) (lf 9150359763266782461976) (lf 163831125213227) (lf 163831125213227)) (node (lf 14362984648) (lf 9371864833728054919240) (lf 14362984648) (lf 14362984648)) (node (lf 1810593) (lf 1157560358258262098) (lf 1810593) (lf 1810593))) (node (node (lf 927837191354318991) (lf 3375425) (lf 9076563786369625047076) (lf 927837191354318991)) (node (lf 8781505959783715651750) (lf 9150566931048665137180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 725160912994074632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 8781713103371979554824) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84628054252200188107194376) (lf 3228023) (lf 7748542331546732412970) (lf 84628054252200188107194376)) (node (lf 1564855) (lf 9371864816135868874792) (lf 1564855) (lf 1564855)) (node (lf 134705007206597) (lf 1157555955648282638) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867061) (lf 8707809035685718540300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14966579355) (lf 6420241635954756255760) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 9371873826633658515502) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 1125990077601628196) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067163835) (lf 9224317870850037137422) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 42333143965709) (lf 3457297) (lf 9076545766473557393434) (lf 42333143965709)) (node (lf 59926403964965) (lf 9298275989428408090648) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 9150666036628746534988) (lf 14564270277) (lf 14564270277)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933))) (node (node (lf 6493974569610265067656) (lf 3539273) (lf 9076861023945032040484) (lf 6493974569610265067656)) (node (lf 11879702697) (lf 6862972508620426952734) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 1107974028146950152) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 7453151215494289850380) (lf 7584210991) (lf 7584210991))) (node (node (lf 87421711769739) (lf 3416479) (lf 8707773037675025088580) (lf 87421711769739)) (node (lf 12416639157) (lf 8043618180232095678508) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 1157540562887917588) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040563618513108) (lf 7231790287708884205582) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1315079681447624741) (lf 9371729694952907980816) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819292335) (lf 9371864822732938641460) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1157555957258895398) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084797) (lf 6125057704176870785044) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 13221568645) (lf 69827243663423) (lf 7453250299084138692628) (lf 13221568645)) (node (lf 11678318759) (lf 8855364976076177129488) (lf 11678318759) (lf 11678318759)) (node (lf 2105533) (lf 9371927874227233570870) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 1157560355573907498) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835717) (lf 3195173) (lf 9076707896060143026202) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 8043555121041219354652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053962173398212746) (lf 9372026969911710318676) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136355549610152) (lf 7453178234893030866952) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 99516339658901) (lf 3539291) (lf 9224254833649393369126) (lf 99516339658901)) (node (lf 64324987297813) (lf 8043699237328807100446) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 1062938032141598732) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788145326) (lf 8707601870102859120652) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 51129237069837) (lf 6198808649475800924176) (lf 9076870052035007725642) (lf 51129237069837)) (node (lf 12685107355) (lf 9371900847131911159852) (lf 12685107355) (lf 12685107355)) (node (lf 16711885001) (lf 1062938033081122842) (lf 16711885001) (lf 16711885001)) (node (lf 140204310421687) (lf 6272640660667535507470) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 84122371432581) (lf 1056893) (lf 8781596016378737475604) (lf 84122371432581)) (node (lf 11879653541) (lf 8043483061248158040088) (lf 11879653541) (lf 11879653541)) (node (lf 125907840344261) (lf 9371900854828492554298) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 1157554860163170378) (lf 761945) (lf 761945))) (node (node (lf 1216014783430770703) (lf 3391789) (lf 7231871364596804927524) (lf 1216014783430770703)) (node (lf 131403519221931) (lf 9371783744745506291740) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 141296371245064) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 8781415865796572561416) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14429905049) (lf 3342703) (lf 9003083055948826001446) (lf 14429905049)) (node (lf 134702322458773) (lf 9372080983420424912926) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 1157516373229092878) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 8781415867995595816972) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414157133615939724) (lf 6346391609265000529936) (lf 9224480053213180903534) (lf 8117414157133615939724)) (node (lf 4094074909) (lf 9371846805035894243374) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 882795697723179044) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302812229816) (lf 8781532962685419290638) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 10403029131) (lf 3383707) (lf 8707601877799440515098) (lf 10403029131)) (node (lf 129204361732267) (lf 9371729699350954491928) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 9298086866831360507980) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 1157559260491448428) (lf 2105553) (lf 2105553))) (node (node (lf 26939175854093) (lf 3506497) (lf 9002893903664964468772) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 9372062967922403770396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 747686057956655112) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 6124958620587021942796) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 9002956957358282653738) (lf 7969822190145161560200)) (node (lf 2023607) (lf 7600842279266732589100) (lf 2023607) (lf 2023607)) (node (lf 8117540287063797563540) (lf 1157560353694859278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675405039931916340) (lf 9224317869750525509644) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8191210140627843104910) (lf 7600833256674315042832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 9371927869829187059758) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 882796797234806822) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578660539) (lf 9076870019049658892302) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1207006483456327693) (lf 3375385) (lf 7748398207562563272730) (lf 1207006483456327693)) (node (lf 90673421238059478307651596) (lf 6641539521041959993372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1486237360290627659) (lf 9372062994310682837068) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369543845) (lf 9076428662987640897544) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252833928) (lf 3260747) (lf 9076897052742051069988) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 9297942726354516951070) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 725160913262510092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 9002677717688710758412) (lf 8523735119) (lf 8523735119))) (node (node (lf 120407060603019) (lf 3539325) (lf 8781596042767016542276) (lf 120407060603019)) (node (lf 12416622761) (lf 8043681230626878980140) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 1157559254585868308) (lf 1827031) (lf 1827031)) (node (lf 9298262528114529304756) (lf 9002677718788222386190) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99517413531813) (lf 7527109330774125920272) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 9371927873127721943092) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 1107976778603741222) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 7748371182666264117268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 11074183301) (lf 115457138711701987074490430) (lf 9002776801278559600660) (lf 11074183301)) (node (lf 22542605918217) (lf 9371900831738748370960) (lf 22542605918217) (lf 22542605918217)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 1157540566109143108) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046280383705464964) (lf 3326245) (lf 9076743924857162055706) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 7527055294175667142684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 9372026971011221946454) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 7748371176069194350600) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 3440993) (lf 9002920926362240368678) (lf 117110136316053)) (node (lf 12416622741) (lf 8043708244528061857822) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 1157559254048997388) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946225) (lf 6272640659568023879692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85837127663781805736280076) (lf 6715317483540607893520) (lf 9003074072938827055186) (lf 85837127663781805736280076)) (node (lf 12819325083) (lf 9298239971626505338924) (lf 12819325083) (lf 12819325083)) (node (lf 51133398278219) (lf 1098966830100152346) (lf 51133398278219) (lf 51133398278219)) (node (lf 1117028513516011702) (lf 8707610878401625505806) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 110511187370117) (lf 2105597) (lf 8781713109969049321492) (lf 110511187370117)) (node (lf 11879653513) (lf 8855148807692109463576) (lf 11879653513) (lf 11879653513)) (node (lf 117111747289221) (lf 9371927876426256826426) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 1157560357721391178) (lf 1827037) (lf 1827037))) (node (node (lf 113811198713999) (lf 3391797) (lf 8781397866791225835556) (lf 113811198713999)) (node (lf 105015105904807) (lf 9298077833243826683932) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323589) (lf 93469293944874) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639371844329504812) (lf 9076680864566774104072) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 117659959279768) (lf 3457393) (lf 9224480013630762303526) (lf 117659959279768)) (node (lf 11437512784544570728486) (lf 7600842277067709333544) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 102762974726248130400518164) (lf 1157532865903755278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846348531) (lf 7748515293456293724172) (lf 16846348531) (lf 16846348531))) (node (node (lf 52228882915343) (lf 7600770206279531741200) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107741) (lf 8855355985369596788782) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 945846092506480676) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727731871803) (lf 8707773007988211138574) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 11476787339) (lf 3244301) (lf 9224110711864247484442) (lf 11476787339)) (node (lf 102816082649227) (lf 9297996766251510611992) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270277) (lf 9150539935839179931724) (lf 14564270277) (lf 14564270277)) (node (lf 1990885) (lf 1108016361022341230) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3195205) (lf 9076707901557701165092) (lf 26939175837705)) (node (lf 3288719377) (lf 6420241643651337650206) (lf 3288719377) (lf 3288719377)) (node (lf 12322920488879407095822) (lf 882794046778015752) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9298240007368016167084) (lf 9002650696090946486284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 50029859676187) (lf 3539321) (lf 9003074050948594499626) (lf 50029859676187)) (node (lf 3825655833) (lf 9371729710346070769708) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 747686058761961492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576181) (lf 9224434963340837355532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 270361) (lf 9371720687753653223440) (lf 270361) (lf 270361)) (node (lf 4228309023) (lf 9298276001523035996206) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 945847186716147745) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034555501134010) (lf 6272586620770541846548) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 95117487743115) (lf 3375389) (lf 9076563780872066908186) (lf 95117487743115)) (node (lf 130304007577771) (lf 7822131141761518780444) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 9371927887421373104206) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175112393) (lf 8707502788712033533960) (lf 16175112393) (lf 16175112393))) (node (node (lf 150638596145172) (lf 3457357) (lf 7748398214159633039398) (lf 150638596145172)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 738678858970333196) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541343790) (lf 6125012663782550487052) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 120409073901723) (lf 3506559) (lf 9003074065242245660740) (lf 120409073901723)) (node (lf 16711622825) (lf 8855355984270085161004) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 738678859909857306) (lf 5973385289) (lf 5973385289)) (node (lf 69827109511255) (lf 6125012664882062114830) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99517413499013) (lf 9297996761853464100880) (lf 99517413499013) (lf 99517413499013)) (node (lf 516145) (lf 9372080995515052818484) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 882798996258062378) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 9076536755975767752724) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1122313) (lf 140204310388959) (lf 8707745989688981749780) (lf 1122313)) (node (lf 10920724719606218129416) (lf 9371927853336512643088) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1613893) (lf 9298077849736501100602) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1157555959272161348) (lf 14967038159) (lf 14967038159))) (node (node (lf 1171471) (lf 3522857) (lf 9076861018447473901594) (lf 1171471)) (node (lf 25841409253391) (lf 9371729701549977747484) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 9372026973210245202010) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 7748380183268449107976) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 3539297) (lf 8781596026274342125606) (lf 117110136283269)) (node (lf 16443220149) (lf 8043744273325080887326) (lf 16443220149) (lf 16443220149)) (node (lf 1089990970954121427) (lf 1157562552583929868) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13577380161132188794928) (lf 8707610877302113878028) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 121506572230805) (lf 7600761199080276983824) (lf 9076870056433054236754) (lf 121506572230805)) (node (lf 16845856939) (lf 9372080991117006307372) (lf 16845856939) (lf 16845856939)) (node (lf 52232909905995) (lf 1107970179386490906) (lf 52232909905995) (lf 52232909905995)) (node (lf 113643749955258445950812216) (lf 9224119712466432475150) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 9076870022348193775636) (lf 110512261177481)) (node (lf 32438747504683) (lf 6420241640352802766872) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026932878649892996) (lf 9372062984415078187066) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1826977) (lf 1071972170840522834) (lf 1826977) (lf 1826977))) (node (node (lf 113811198828687) (lf 3424567) (lf 7231889378995314442276) (lf 113811198828687)) (node (lf 131403384971407) (lf 8043735265026314502172) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 137449759055994) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 8707809033486695284744) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759285257) (lf 3178869) (lf 8781532978078582079530) (lf 31337759285257)) (node (lf 16577405111) (lf 7527109343968265453608) (lf 16577405111) (lf 16577405111)) (node (lf 117112149942421) (lf 1157540562485264398) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056435) (lf 9076680866765797359628) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572614550798350) (lf 6346436645261274316816) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 8043708253324154880046) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 1157555957124677668) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204713140467) (lf 8707809036785230168078) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 13624500363) (lf 3293455) (lf 7748380193164053757978) (lf 13624500363)) (node (lf 1053944578930204810) (lf 9371864807339775852568) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1777865) (lf 9298122895628379537484) (lf 1777865) (lf 1777865)) (node (lf 2007269) (lf 1157562559563251828) (lf 2007269) (lf 2007269))) (node (node (lf 79724190736521) (lf 3342661) (lf 9002956954059747770404) (lf 79724190736521)) (node (lf 3288670225) (lf 8043555122140730982430) (lf 3288670225) (lf 3288670225)) (node (lf 14027448463) (lf 1157540562082611208) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007367613317292) (lf 6051198665889813790732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3959676955) (lf 3309947) (lf 9224443987032766529578) (lf 3959676955)) (node (lf 8120639541) (lf 9371765739143089799212) (lf 8120639541) (lf 8120639541)) (node (lf 14564384979) (lf 1157532866306408468) (lf 14564384979) (lf 14564384979)) (node (lf 136905641074869) (lf 5682263785514463297550) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319065) (lf 7600842263873569800208) (lf 1319065) (lf 1319065)) (node (lf 12819325111) (lf 8043618184630142189620) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 1157554857747251238) (lf 6241869909) (lf 6241869909)) (node (lf 9372076526007534436538) (lf 8707556838504631844884) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 112711552835723) (lf 3490077) (lf 8707745992987516633114) (lf 112711552835723)) (node (lf 130304812884139) (lf 9371657643955939688476) (lf 130304812884139) (lf 130304812884139)) (node (lf 120410282221707) (lf 9372062995410194464846) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712081609) (lf 6124985639985762959368) (lf 16712081609) (lf 16712081609))) (node (node (lf 3557007381) (lf 3227987) (lf 9076563787469136674854) (lf 3557007381)) (node (lf 16308986039) (lf 7600896314765679738910) (lf 16308986039) (lf 16308986039)) (node (lf 7583965201) (lf 765700456734605324) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735727) (lf 8707556834106585333772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 981886983952629915) (lf 6346364587667236257808) (lf 9076897070334237114436) (lf 981886983952629915)) (node (lf 67624059232283) (lf 7822347323339725979692) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 765700457674129434) (lf 5973286937) (lf 5973286937)) (node (lf 66528440148023) (lf 8781343811501069385742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1026915284316102788) (lf 9371846788543219826704) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 96718788214909369626001440) (lf 8855355989767643299894) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 945849391041364010) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 7453232284685629177876) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 9463472261) (lf 69827243728991) (lf 9076545763175022510100) (lf 9463472261)) (node (lf 1324087980348211239) (lf 9298077826646756917264) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105535) (lf 9371900852629469298742) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1157555957527330858) (lf 8523604059) (lf 8523604059))) (node (node (lf 112711552868493) (lf 3490079) (lf 8707773014585280905242) (lf 112711552868493)) (node (lf 130303739076749) (lf 6862963500321660567580) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300426) (lf 9298140914424935563348) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355549839528) (lf 9224038644374604775432) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 46732801155093) (lf 3359063) (lf 8781532975879558823974) (lf 46732801155093)) (node (lf 16241868982) (lf 9371783745845017919518) (lf 16241868982) (lf 16241868982)) (node (lf 14027432137) (lf 1157536164304470028) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374734) (lf 7231862344203410636812) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 33537051025429) (lf 9297843639466133225488) (lf 9224317903835385970762) (lf 33537051025429)) (node (lf 11585104751533025091610) (lf 8043735273822407524396) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 1157536165243994138) (lf 14564384921) (lf 14564384921)) (node (lf 140204444672183) (lf 7748371179367729233934) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1188989885655154697) (lf 9445881518900173848766) (lf 8781559987581718446100) (lf 1188989885655154697)) (node (lf 11879653543) (lf 6346382606463792283672) (lf 11879653543) (lf 11879653543)) (node (lf 178126521434181) (lf 9371873833230728282170) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587295) (lf 945866983227408458) (lf 17114587295) (lf 17114587295))) (node (node (lf 1215997190170869775) (lf 3309867) (lf 9076897047244492931098) (lf 1215997190170869775)) (node (lf 91277957943850287122137102) (lf 8855274910680699322396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 9372063014101892137072) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9224119709167897591816) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248516) (lf 3342701) (lf 9003074048749571244070) (lf 954862087519248516)) (node (lf 134702591025317) (lf 9298239963929923944478) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 738678859104550926) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177905) (lf 7231889365801174908940) (lf 16175177905) (lf 16175177905))) (node (node (lf 121508719730837) (lf 9297861653864642740240) (lf 9076897092324469669996) (lf 121508719730837)) (node (lf 4094124077) (lf 8855274920576303972398) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 1157516374705487908) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130745) (lf 9002776797980024717326) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 900812294652502148) (lf 3482023) (lf 7231862351899992031258) (lf 900812294652502148)) (node (lf 163831125229611) (lf 9297933715856727310360) (lf 163831125229611) (lf 163831125229611)) (node (lf 1687752) (lf 9372026963314640552008) (lf 1687752) (lf 1687752)) (node (lf 1777873) (lf 1157562557281550418) (lf 1777873) (lf 1777873))) (node (node (lf 927837191354310794) (lf 3408193) (lf 7748515306650433257508) (lf 927837191354310794)) (node (lf 8781442908838841073806) (lf 9298140883638609985564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1157506477221642248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 9003074032256896827400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268876937) (lf 3252619) (lf 9076707904856236048426) (lf 10268876937)) (node (lf 16577454263) (lf 9372026945722454507560) (lf 16577454263) (lf 16577454263)) (node (lf 121510330671253) (lf 1098966829294845966) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305913909) (lf 8781596011980690964492) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 105014032031887) (lf 6862963493724590800912) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091053) (lf 9371900848231422787630) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 1157562554194542628) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067032763) (lf 9003074035555431710734) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 42334217707533) (lf 3490065) (lf 9224119719063502241818) (lf 42334217707533)) (node (lf 59926403964941) (lf 9372080980121890029592) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490495625) (lf 9298239989218691383372) (lf 13490495625) (lf 13490495625)) (node (lf 15906676901) (lf 7748263089678137262088) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674566190327676371080) (lf 3162443) (lf 9003083054849314373668) (lf 7674566190327676371080)) (node (lf 11879702673) (lf 7600842271570151194654) (lf 11879702673) (lf 11879702673)) (node (lf 16040845519) (lf 1157560353292206088) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574799) (lf 7748299120674179547148) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 102815008792731) (lf 3441021) (lf 9076707919149887209540) (lf 102815008792731)) (node (lf 12416639145) (lf 9297996777246626889772) (lf 12416639145) (lf 12416639145)) (node (lf 16577650899) (lf 1157554856539291668) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513076) (lf 7748299121773691174926) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 160531650773029) (lf 6862999522521609830416) (lf 160531650773029) (lf 160531650773029)) (node (lf 12819292319) (lf 9298113875234985246772) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 1098969576328445985) (lf 6241820701) (lf 6241820701)) (node (lf 68727732019293) (lf 6272631656766815633428) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 10000375941) (lf 69826975227999) (lf 7748398204264028389396) (lf 10000375941)) (node (lf 12215189671) (lf 9298086833846011674640) (lf 12215189671) (lf 12215189671)) (node (lf 1515697) (lf 9372026953419035902006) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 1157562554597195818) (lf 8523604047) (lf 8523604047))) (node (node (lf 112711552966797) (lf 3227941) (lf 8707809043382299934746) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 9297933718055750565916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 9298276022413756923988) (lf 1679437) (lf 1679437)) (node (lf 1117024664285675688) (lf 7748326140072920563720) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 117108525703317) (lf 3318163) (lf 7748542329347709157414) (lf 117108525703317)) (node (lf 11363716799950966136852) (lf 8855355976573503766558) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027399313) (lf 1157554856002420748) (lf 14027399313) (lf 14027399313)) (node (lf 1144045712696787118) (lf 8781388846397831544844) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 85835946946058649289785356) (lf 6346382602065745772560) (lf 9076897073632771997770) (lf 85835946946058649289785356)) (node (lf 16845873339) (lf 8855419034664868462636) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 1157554856941944858) (lf 14564270233) (lf 14564270233)) (node (lf 140204310192311) (lf 7231871352502177021966) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 92918464454789) (lf 1056889) (lf 9002956945263654748180) (lf 92918464454789)) (node (lf 101716168319113) (lf 9371648634557661675544) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713432342661) (lf 8855419042361449857082) (lf 112713432342661) (lf 112713432342661)) (node (lf 761937) (lf 1157555959674814538) (lf 761937) (lf 761937))) (node (node (lf 96216999387275) (lf 3457325) (lf 7453232293481722200100) (lf 96216999387275)) (node (lf 97318524477583) (lf 7527172387765978988572) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629963) (lf 88520082333708) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 7748515291257270468616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429905055) (lf 3375473) (lf 9224443984833743274022) (lf 14429905055)) (node (lf 9002857885867424645268) (lf 6420241649148895789096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158293) (lf 765700456868823054) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 9002776796880513089548) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117414157133615890572) (lf 6420178585559972954128) (lf 9224480056511715786868) (lf 8117414157133615890572)) (node (lf 8389107765) (lf 7600977388355065577518) (lf 8389107765) (lf 8389107765)) (node (lf 104575551798932480008470554) (lf 1157532867380150308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 9002893891570336563214) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11476770955) (lf 3211529) (lf 8781388854094412939290) (lf 11476770955)) (node (lf 102815948431499) (lf 9371765728147973521432) (lf 102815948431499) (lf 102815948431499)) (node (lf 1477229061658451976) (lf 9371873843126332932172) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1712289) (lf 1157560360003092588) (lf 1712289) (lf 1712289))) (node (node (lf 44531361898509) (lf 3522881) (lf 9076680879959936892964) (lf 44531361898509)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 52232104534031) (lf 1157516372826439688) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127590605) (lf 7231763265011608305676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 3449251) (lf 9076743933653255077930) (lf 1269787)) (node (lf 12819292327) (lf 7822203208151649861676) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406036) (lf 1157562552718147598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675407238955171892) (lf 8781713105571002810380) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1318945) (lf 7822194185559232315408) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 9150666020136072118318) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 1157532867514368038) (lf 138003407790235) (lf 138003407790235)) (node (lf 138005018534075) (lf 9076897040647423164430) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1207006484530069517) (lf 3408153) (lf 8707628899397204787226) (lf 1207006484530069517)) (node (lf 90673421238059478307602444) (lf 6862900449926877265948) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181424653697099) (lf 9372081008709192351820) (lf 181424653697099) (lf 181424653697099)) (node (lf 974959) (lf 6272532570977943535624) (lf 974959) (lf 974959))) (node (node (lf 221205) (lf 3293515) (lf 9224480012531250675748) (lf 221205)) (node (lf 16174686381) (lf 9371729702649489375262) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 1157506477490077708) (lf 5436465225) (lf 5436465225)) (node (lf 8523735087) (lf 9076464693983683182604) (lf 8523735087) (lf 8523735087))) (node (node (lf 120409073885339) (lf 3359103) (lf 9002956971651933814852) (lf 120409073885339)) (node (lf 12416622745) (lf 7600977387255553949740) (lf 12416622745) (lf 12416622745)) (node (lf 2023639) (lf 1107974028952256532) (lf 2023639) (lf 2023639)) (node (lf 9298276040562678857908) (lf 9076464695083194810382) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 95119098552453) (lf 7600896307069098344464) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325151) (lf 9298239976024551850036) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 1157560355305472038) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672121417788) (lf 8707601874500905631764) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 13221666949) (lf 140204578889967) (lf 9076563777573532024852) (lf 13221666949)) (node (lf 26940786647049) (lf 9371909838938003128336) (lf 26940786647049) (lf 26940786647049)) (node (lf 2105521) (lf 8043681238323460374586) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 1062957275004371012) (lf 14967070927) (lf 14967070927))) (node (node (lf 7527046286980976582794) (lf 3211559) (lf 9224317877447106904090) (lf 7527046286980976582794)) (node (lf 1433647) (lf 7600842270470639566876) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 9298276023513268551766) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 9076536749378697986056) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 3473761) (lf 9076707902657212792870) (lf 99516339626117)) (node (lf 16443187381) (lf 8855364983772758523934) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846528083) (lf 1107974028415385612) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13577380161132323242064) (lf 7231871351402665394188) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 85837127663781805736230924) (lf 6862891436130552741904) (lf 9076861049233799479378) (lf 85837127663781805736230924)) (node (lf 16845889723) (lf 9372026947921477763116) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978131) (lf 1157559254988521498) (lf 67626206978131) (lf 67626206978131)) (node (lf 1144050661371592886) (lf 8781397854696597929998) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 110512261111941) (lf 2105593) (lf 9003074038853966594068) (lf 110512261111941)) (node (lf 12416524425) (lf 9297870665461944008728) (lf 12416524425) (lf 12416524425)) (node (lf 125907840311429) (lf 9298239979323086733370) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827033) (lf 1157562556744679498) (lf 1827033) (lf 1827033))) (node (node (lf 96217938911371) (lf 3424565) (lf 9002758795676143108132) (lf 96217938911371)) (node (lf 96218744414351) (lf 9371864809538799108124) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 141303082745889) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399271468) (lf 7748542312855034740744) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14362787992) (lf 3482023) (lf 7453367404769078444074) (lf 14362787992)) (node (lf 1396180759832100919) (lf 7822203205952626606120) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 119311307530437) (lf 909815644944941070) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 8707745985290935238668) (lf 16577880275) (lf 16577880275))) (node (node (lf 52231030431771) (lf 8043492064049366286352) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107381) (lf 9298077843139431333934) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 1157540563961659428) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243499579) (lf 8781559984283183562766) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 13624270987) (lf 3293453) (lf 6272640667264605274138) (lf 13624270987)) (node (lf 837765199746654346) (lf 8043699234030272217112) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1646789) (lf 9298113888429124780108) (lf 1646789) (lf 1646789)) (node (lf 1990891) (lf 1157560360137310318) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849072140) (lf 3227973) (lf 9224281854147646013476) (lf 82209907429036952849072140)) (node (lf 7583703087) (lf 6862963501421172195358) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 1157532865501102088) (lf 14027448523) (lf 14027448523)) (node (lf 8855504637150434525356) (lf 9076437672385918910476) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3959660571) (lf 3187075) (lf 9076861027243566923818) (lf 3959660571)) (node (lf 8120639543) (lf 9150395803058917769260) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1157516373631746068) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 9076870017950147264524) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270353) (lf 6862972500923845558288) (lf 270353) (lf 270353)) (node (lf 4228243487) (lf 9372062977818008420398) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 945847192018108454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034555501002938) (lf 7231817312605183361044) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 112709673787531) (lf 3391773) (lf 9224137733462011756570) (lf 112709673787531)) (node (lf 103915460059301) (lf 8043492070646436053020) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509478091) (lf 9150666037728258162766) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175112361) (lf 8781289765007005958152) (lf 16175112361) (lf 16175112361))) (node (node (lf 1220629) (lf 3490125) (lf 8707628905994274553894) (lf 1220629)) (node (lf 12550856885) (lf 9297978755151535980574) (lf 12550856885) (lf 12550856885)) (node (lf 5436448785) (lf 1157515273583230988) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735787) (lf 6272586616372495335436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120409073868939) (lf 3539327) (lf 9076861041537218084932) (lf 120409073868939)) (node (lf 16711622809) (lf 9150503889449974857772) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 1157515274522755098) (lf 8120901717) (lf 8120901717)) (node (lf 69827109511223) (lf 7231817309306648477710) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125906229502117) (lf 9371783738148436525072) (lf 125906229502117) (lf 125906229502117)) (node (lf 499769) (lf 8043618185729653817398) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 1157532867782803498) (lf 14832804045) (lf 14832804045)) (node (lf 139105067180221) (lf 9224110708565712601108) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 22541666230281) (lf 140204310388927) (lf 8781532965983954173972) (lf 22541666230281)) (node (lf 97318121824421) (lf 9372026932528314974224) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 9371864826031473524794) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 1157559257807093828) (lf 17114587351) (lf 17114587351))) (node (node (lf 25840603766799) (lf 3162411) (lf 9224434971037418749978) (lf 25840603766799)) (node (lf 61026049810471) (lf 9371765730346996776988) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 9298276025712291807322) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250187) (lf 8707610875103090622472) (lf 16846250187) (lf 16846250187))) (node (node (lf 810733705035423876) (lf 3178861) (lf 9002956955159259398182) (lf 810733705035423876)) (node (lf 12148056213) (lf 8855419026968287068190) (lf 12148056213) (lf 12148056213)) (node (lf 133055269994707) (lf 725160913396727822) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175194349) (lf 8781397853597086302220) (lf 16175194349) (lf 16175194349))) (node (node (lf 103914386186381) (lf 7822122127965194256400) (lf 9224444009022999085138) (lf 103914386186381)) (node (lf 16845856923) (lf 9371756733043346669614) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195859) (lf 1157560354500165658) (lf 67626341195859) (lf 67626341195859)) (node (lf 13872528070710259286072) (lf 7231889366900686536718) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 9076897043945958047764) (lf 110512261243017)) (node (lf 1342104577880981547) (lf 6862963498122637312024) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1026937276696404100) (lf 9372080998813587701818) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1810649) (lf 1157555960211685458) (lf 1810649) (lf 1810649))) (node (node (lf 783713206245908618) (lf 3359035) (lf 7748398213060121411620) (lf 783713206245908618)) (node (lf 131404458746023) (lf 9371900838335818137628) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629901) (lf 1157502079175065608) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 8781596009781667708936) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 48932092846101) (lf 3277173) (lf 9002893906963499352106) (lf 48932092846101)) (node (lf 12416639143) (lf 8043618178033072422952) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319253) (lf 1062938032275816462) (lf 134704470319253) (lf 134704470319253)) (node (lf 1990867) (lf 7748542315054057996300) (lf 1990867) (lf 1990867))) (node (node (lf 10551960982613844549646) (lf 6420223621556246741008) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685058221) (lf 8855364992568851546158) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139035) (lf 1157559255659610148) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204713140459) (lf 8781596013080202592270) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 7453250302387237781643) (lf 3375377) (lf 8707610884998695272474) (lf 7453250302387237781643)) (node (lf 1053944579064422538) (lf 9298140881439586730008) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14564270217) (lf 8855419052257054507084) (lf 14564270217) (lf 14564270217)) (node (lf 1876165) (lf 1126035157578367094) (lf 1876165) (lf 1876165))) (node (node (lf 97316511015049) (lf 3424585) (lf 9076743930354720194596) (lf 97316511015049)) (node (lf 7583703081) (lf 8855211861385427648542) (lf 7583703081) (lf 7583703081)) (node (lf 14966972619) (lf 1157554855733985288) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 6107160603) (lf 3342715) (lf 9076897056040585953322) (lf 6107160603)) (node (lf 3825541145) (lf 7379535393577343860780) (lf 3825541145) (lf 3825541145)) (node (lf 16577667287) (lf 909815645347594260) (lf 16577667287) (lf 16577667287)) (node (lf 139104664461525) (lf 6051198666989325418510) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1319057) (lf 7822203192758487072784) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 9371783757939645825076) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 1071947978161569825) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 8781343814799604269076) (lf 2072701) (lf 2072701)))) (node (node (node (lf 86321394720901) (lf 3522845) (lf 8781532969282489057306) (lf 86321394720901)) (node (lf 130303739125901) (lf 6346436651858344083484) (lf 130303739125901) (lf 130303739125901)) (node (lf 129206375243915) (lf 9372081009808703979598) (lf 129206375243915) (lf 129206375243915)) (node (lf 16712081577) (lf 7231790284410349322248) (lf 16712081577) (lf 16712081577))) (node (node (lf 5704491029) (lf 3277139) (lf 9224137740059081523238) (lf 5704491029)) (node (lf 12483739828) (lf 8043618172535514284062) (lf 12483739828) (lf 12483739828)) (node (lf 14027448525) (lf 1157518572118163468) (lf 14027448525) (lf 14027448525)) (node (lf 132507191861423) (lf 8781343810401557757964) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 981886983818403978) (lf 6420151563962208682000) (lf 9224480030123436720196) (lf 981886983818403978)) (node (lf 34638576050203) (lf 8043708252224643252268) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 1157518573057687578) (lf 8120901657) (lf 8120901657)) (node (lf 8523800663) (lf 9002704740385986658318) (lf 8523800663) (lf 8523800663))) (node (node (lf 1026919682362613892) (lf 7600977371862391160848) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1564861) (lf 9298077847537477845046) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1157540564364312618) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 7748380189865518874644) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 10000343173) (lf 69827243728959) (lf 9224119715764967358484) (lf 10000343173)) (node (lf 100617059377319) (lf 9371864802941729341456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 9150566945342316298294) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 1157559256062263338) (lf 6376087583) (lf 6376087583))) (node (node (lf 95118293049477) (lf 3522847) (lf 8781559990880253329434) (lf 95118293049477)) (node (lf 130304812884109) (lf 7379472334386467536924) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053955576194228362) (lf 9371927890719907987540) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131956697792680) (lf 6051225685288554807304) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 46732801187861) (lf 3359067) (lf 9002893904764476096550) (lf 46732801187861)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 945844441829752844) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374702) (lf 7453223273088327909388) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 51129237069845) (lf 9371630615761105649680) (lf 9003074068540780544074) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 8855392013067104190508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 945844442769276954) (lf 14564368585) (lf 14564368585)) (node (lf 136905775308983) (lf 8781388847497343172622) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1188989886728896521) (lf 2105473) (lf 9076707892761608142868) (lf 1188989886728896521)) (node (lf 12416524455) (lf 6862891440528599253016) (lf 12416524455) (lf 12416524455)) (node (lf 178126521466949) (lf 8043735281518988918842) (lf 178126521466949) (lf 178126521466949)) (node (lf 778333) (lf 1157540566511796298) (lf 778333) (lf 778333))) (node (node (lf 1216014782356914191) (lf 3326251) (lf 9224480007033692536858) (lf 1216014782356914191)) (node (lf 97318524510375) (lf 9150422815860589019164) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849541) (lf 9372081028500401651824) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 7231889363602151653384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282224793) (lf 3285391) (lf 9076861025044543668262) (lf 12282224793)) (node (lf 103915996881045) (lf 9372026940224896368670) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995625029) (lf 1157515273717448718) (lf 51132995625029) (lf 51132995625029)) (node (lf 16174948529) (lf 7748398199865981878284) (lf 16174948529) (lf 16174948529))) (node (node (lf 8117288054694580748428) (lf 9371648630159615164432) (lf 9224480052113669275756) (lf 8117288054694580748428)) (node (lf 4094124061) (lf 9297996778346138517550) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 765702107411333156) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114393) (lf 9076563774274997141518) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 900812294652559497) (lf 3514795) (lf 7453223280784909303834) (lf 900812294652559497)) (node (lf 102816082665643) (lf 6641611576436974796824) (lf 102816082665643) (lf 102816082665643)) (node (lf 1753288) (lf 9372081006510169096264) (lf 1753288) (lf 1753288)) (node (lf 2105561) (lf 1157555961956515948) (lf 2105561) (lf 2105561))) (node (node (lf 1187857) (lf 3440961) (lf 8707745998485074772004) (lf 1187857)) (node (lf 8781505959783715651726) (lf 9371927859933582409756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 725164211529007112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 9076870015751124008968) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12416393365) (lf 3375481) (lf 8707809052178392956970) (lf 12416393365)) (node (lf 1499303) (lf 9372080988917983051816) (lf 1499303) (lf 1499303)) (node (lf 134704470204565) (lf 1157559254183215118) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 9002956940865608237068) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 122606218076303) (lf 7379472327789397770256) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091037) (lf 8855419035764380090414) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 765703206922960934) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578857147) (lf 9076861011850404134926) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 42334217805837) (lf 3522833) (lf 7231889373497756303386) (lf 42334217805837)) (node (lf 33538124849165) (lf 6346391615862070296604) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 8707493781512778776584) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252850316) (lf 3195211) (lf 9076870031144286797860) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 8043564129339985739806) (lf 16174686383) (lf 16174686383)) (node (lf 14966972559) (lf 1125988426656464904) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574767) (lf 8707529812508821061644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120407194837147) (lf 3473789) (lf 9224281871739832057924) (lf 120407194837147)) (node (lf 12416639129) (lf 9371783753541599313964) (lf 12416639129) (lf 12416639129)) (node (lf 1761491) (lf 1071945231933227028) (lf 1761491) (lf 1761491)) (node (lf 9298276040563618382004) (lf 8707529813608332689422) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 160532187643941) (lf 9371756716550672252944) (lf 160532187643941) (lf 160532187643941)) (node (lf 17114325175) (lf 9371900851529957670964) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 1098969577201500198) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 7231862348601457147924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 11074117765) (lf 115457138711704186634616894) (lf 8707628896098669903892) (lf 11074117765)) (node (lf 12215238823) (lf 8043735258429244735504) (lf 12215238823) (lf 12215238823)) (node (lf 1515681) (lf 9298276005921082507318) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 909834887673495620) (lf 6375989279) (lf 6375989279))) (node (node (lf 6346382602072256233604) (lf 3260709) (lf 8781596019677272358938) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 9371720694350722990108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 9372081013107238862932) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 8707556831907562078216) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3375457) (lf 8707773021182350671910) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 9298077834343338311710) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 1071945231396356108) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 9002749775282748817420) (lf 1974385) (lf 1974385))) (node (node (lf 85837127537679366701088780) (lf 6420169578360718196752) (lf 9224480033421971603530) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 9298140892434703007788) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 1071945232335880218) (lf 16711884953) (lf 16711884953)) (node (lf 1144050661371822294) (lf 7453232281387094294542) (lf 1144050661371822294) (lf 1144050661371822294)))) (node (node (node (lf 110510650499205) (lf 1056881) (lf 9076743921558627172372) (lf 110510650499205)) (node (lf 12416524453) (lf 6862900447727854010392) (lf 12416524453) (lf 12416524453)) (node (lf 117111478853765) (lf 9150566947541339553850) (lf 117111478853765) (lf 117111478853765)) (node (lf 729169) (lf 1157559258209747018) (lf 729169) (lf 729169))) (node (node (lf 113809185431691) (lf 3506477) (lf 7748380198661611896868) (lf 113809185431691)) (node (lf 131403519221927) (lf 8043699236229295472668) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849485) (lf 141296773898254) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868428) (lf 8781532959386884407304) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 12215107736) (lf 3408241) (lf 9076897053841562697766) (lf 12215107736)) (node (lf 1499191) (lf 7527046293573482151976) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1157518572252381198) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9076563773175485513740) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 6862900443329807499280) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 7822338317239982850094) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 909817295487451172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827377979483) (lf 9076680867865308987406) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 13624254603) (lf 3326217) (lf 9002749782979330211866) (lf 13624254603)) (node (lf 129205167038635) (lf 7527109335172172431384) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101460473106039078920) (lf 8043735291414593568844) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9445732885817342951584) (lf 1157562559026380908) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854089) (lf 3547567) (lf 7748542328248197529636) (lf 26939175854089)) (node (lf 3288719405) (lf 6346436652957855711262) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 765700456466169864) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 7453124193896525578252) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080612379) (lf 3473785) (lf 9224317886243199926314) (lf 2080612379)) (node (lf 135802505322663) (lf 8855220876281263800364) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 725164212334313492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320629) (lf 9003074034455920082956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 270367) (lf 8043555114444149587984) (lf 270367) (lf 270367)) (node (lf 8523341883) (lf 9298239972726016966702) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 909818394999078950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 138004481663163) (lf 9224480000436622770190) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1207006484530167821) (lf 3424537) (lf 8781415875692177211418) (lf 1207006484530167821)) (node (lf 97318390292645) (lf 7526983236581629083676) (lf 97318390292645) (lf 97318390292645)) (node (lf 181425459003467) (lf 8855392031758801862734) (lf 181425459003467) (lf 181425459003467)) (node (lf 909351) (lf 7453124191697502322696) (lf 909351) (lf 909351))) (node (node (lf 679957) (lf 3342667) (lf 7231889380094826070054) (lf 679957)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 725164211797442572) (lf 7583965263) (lf 7583965263)) (node (lf 7449731119) (lf 9224038646573628030988) (lf 7449731119) (lf 7449731119))) (node (node (lf 102815008776331) (lf 3383707) (lf 9076743947946906239044) (lf 102815008776331)) (node (lf 16711622837) (lf 7822338316140471222316) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1157560354097512468) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 9224038647673139658766) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 7822257235954015617040) (lf 125905692598437) (lf 125905692598437)) (node (lf 516157) (lf 9372026952319524274228) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 1125991177113255974) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792886373586534460) (lf 8781388850795878055956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 13221798021) (lf 140204578824415) (lf 9224137730163476873236) (lf 13221798021)) (node (lf 31338833158153) (lf 8855419019271705673744) (lf 31338833158153) (lf 31338833158153)) (node (lf 2105505) (lf 8043699252721969889338) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 1157554859760517188) (lf 17114587355) (lf 17114587355))) (node (node (lf 7527046286980775231620) (lf 3424553) (lf 8781713113267584204826) (lf 7527046286980775231620)) (node (lf 26941189349415) (lf 8043564128240474112028) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625469003) (lf 9372081014206750490710) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846282987) (lf 7231871349203642138632) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670533) (lf 3490145) (lf 9224281855247157641254) (lf 117108525670533)) (node (lf 12685058213) (lf 9298086841542593069086) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 1157560353560641548) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 7453232280287582666764) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86322065875085) (lf 7379400270195359711248) (lf 9224435001823744327762) (lf 86322065875085)) (node (lf 138001528610987) (lf 9298276000423524368428) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978123) (lf 1107970178647597082) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144050111280234678) (lf 9002758783581515202574) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 92919001391241) (lf 2105585) (lf 9076861015148939018260) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 6346436649659320827928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377182341) (lf 9372026955618059157562) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827025) (lf 1062964971585765458) (lf 1827025) (lf 1827025))) (node (node (lf 113810124955787) (lf 3522869) (lf 9076545771971115532324) (lf 113810124955787)) (node (lf 131403384971431) (lf 8043708243428550230044) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 141303216980001) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 8781559980984648679432) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14362787998) (lf 3506545) (lf 7748515309948968140842) (lf 14362787998)) (node (lf 12416639143) (lf 9371729708147047514152) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 1157536164438687758) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023667) (lf 8781532961585907662860) (lf 2023667) (lf 2023667))) (node (node (lf 10551960966121102983182) (lf 9297870661063897497616) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12685107373) (lf 9371864819434403758126) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 1157554857613033508) (lf 121510733439131) (lf 121510733439131)) (node (lf 1702428837122097210) (lf 9002920913168100835342) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 11476885643) (lf 3326221) (lf 7231871359099246788634) (lf 11476885643)) (node (lf 1053944579064430763) (lf 8855355973274968883224) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13490495625) (lf 9371900864724097204300) (lf 13490495625) (lf 13490495625)) (node (lf 16242262244) (lf 1157562559160598638) (lf 16242262244) (lf 16242262244))) (node (node (lf 82209907429036952849072136) (lf 3260741) (lf 8707809048879858073636) (lf 82209907429036952849072136)) (node (lf 3288702993) (lf 7527046288075924013086) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967755) (lf 909815644542287880) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 9224011624975863758860) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6107144219) (lf 3219847) (lf 9003083058147849257002) (lf 6107144219)) (node (lf 3825639465) (lf 9297969755648862617644) (lf 3825639465) (lf 3825639465)) (node (lf 1540282755513507922) (lf 765700457271476244) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 139104933028021) (lf 9076897039547911536652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319071) (lf 7379481334988652527632) (lf 1319071) (lf 1319071)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 9224362949183415074970) (lf 1157540564095877158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9372081034554964132026) (lf 7453178241490100633620) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 95118293049483) (lf 3440925) (lf 7453367395972985421850) (lf 95118293049483)) (node (lf 95119232770189) (lf 8855148809891132719132) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455051) (lf 9298239990318203011150) (lf 113813212455051) (lf 113813212455051)) (node (lf 16711983305) (lf 9076437670186895654920) (lf 16711983305) (lf 16711983305))) (node (node (lf 1946361877) (lf 3359055) (lf 8781415882289246978086) (lf 1946361877)) (node (lf 16308953269) (lf 9371765731446508404766) (lf 16308953269) (lf 16308953269)) (node (lf 7583965257) (lf 747686058225090572) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090831) (lf 7231817308207136849932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 837756402579759242) (lf 5756068777307456864272) (lf 9224434994127162933316) (lf 837756402579759242)) (node (lf 1531963) (lf 9298077842039919706156) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 747686059164614682) (lf 5973385241) (lf 5973385241)) (node (lf 8121147479) (lf 7748326143371455447054) (lf 8121147479) (lf 8121147479))) (node (node (lf 125905692565637) (lf 7527172381168909221904) (lf 125905692565637) (lf 125905692565637)) (node (lf 499761) (lf 9371783759039157452854) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 909820594022334506) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 6272640663966070390804) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 40133852274697) (lf 9445881521099734106334) (lf 9076680871163843870740) (lf 40133852274697)) (node (lf 101716168335525) (lf 9372062961325334003728) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459212463857270853) (lf 8043708259921224646714) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 1107993271278157892) (lf 14967038111) (lf 14967038111))) (node (node (lf 43432789811215) (lf 3195179) (lf 9003083049351756234778) (lf 43432789811215)) (node (lf 61026049810447) (lf 7527109337371195686940) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 9372063002007264231514) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 8781397851398063046664) (lf 16846250155) (lf 16846250155))) (node (node (lf 954848893111279748) (lf 3244397) (lf 9076743931454231822374) (lf 954848893111279748)) (node (lf 16443154597) (lf 9150566932148176764958) (lf 16443154597) (lf 16443154597)) (node (lf 133055538430163) (lf 1157506477624295438) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507192107185) (lf 9002758782482003574796) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572230797) (lf 7895909104260166680592) (lf 9076897078030818508882) (lf 121506572230797)) (node (lf 138001260044443) (lf 9371765740242601426990) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626341195851) (lf 1125988427864424474) (lf 67626341195851) (lf 67626341195851)) (node (lf 13872528070710125068344) (lf 7453250295785603809294) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 756688309946753156) (lf 3350935) (lf 9224480003735157653524) (lf 756688309946753156)) (node (lf 1342104577880981547) (lf 7527046284777389129752) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1026937276964839556) (lf 8855355999663247949896) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810641) (lf 1157559258746617938) (lf 1810641) (lf 1810641))) (node (node (lf 927828394321764490) (lf 3522875) (lf 8781415881189735350308) (lf 927828394321764490)) (node (lf 131403384938639) (lf 8043744272225569259548) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 725157614459142152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 9076743914961557405704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573028833030774804) (lf 3309941) (lf 9076680883258471776298) (lf 10330573028833030774804)) (node (lf 135802102669479) (lf 8855355982071061905448) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 1157554856136638478) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 8781559983183671934988) (lf 2007157) (lf 2007157))) (node (node (lf 10671579279) (lf 7527028265980833103888) (lf 10671579279) (lf 10671579279)) (node (lf 12685058205) (lf 9150512897748741242926) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 1107975679092113444) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140411) (lf 9002956941965119864846) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 1155085) (lf 3408145) (lf 8781397861293667696666) (lf 1155085)) (node (lf 1417261) (lf 9371927857734559154200) (lf 1417261) (lf 1417261)) (node (lf 1646729) (lf 9298140910026889052236) (lf 1646729) (lf 1646729)) (node (lf 1876133) (lf 1157562559697469558) (lf 1876133) (lf 1876133))) (node (node (lf 97316510998665) (lf 3457353) (lf 9224317882944665042980) (lf 97316510998665)) (node (lf 7583703057) (lf 9297933719155262193694) (lf 7583703057) (lf 7583703057)) (node (lf 16040714443) (lf 1071945231127920648) (lf 16040714443) (lf 16040714443)) (node (lf 8523751535) (lf 6272559594774731063308) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738740763) (lf 3375485) (lf 9224480015829785559082) (lf 50031738740763)) (node (lf 8120639529) (lf 7527109346167288709164) (lf 8120639529) (lf 8120639529)) (node (lf 1777879) (lf 1157536164841340948) (lf 1777879) (lf 1777879)) (node (lf 139104664461493) (lf 6124985643284297842702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351717) (lf 8043564121643404345360) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 7822338320538517733428) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 1071947981584711718) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084845) (lf 9076491719979493965844) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 95117487743109) (lf 3359007) (lf 9076680874462378754074) (lf 95117487743109)) (node (lf 130304007577765) (lf 6420223628153316507676) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314800843) (lf 9298122900026426048596) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174882985) (lf 7748299118475156291592) (lf 16174882985) (lf 16174882985))) (node (node (lf 5704687637) (lf 3293523) (lf 7453367402570055188518) (lf 5704687637)) (node (lf 133053390700724) (lf 8855274911780210950174) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448521) (lf 882794047046451212) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485263) (lf 9076491715581447454732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 981886983952621706) (lf 6862873421732043227152) (lf 8707809069770579001418) (lf 981886983952621706)) (node (lf 67624193450027) (lf 8855364991469339918380) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384981) (lf 882794047985975322) (lf 14564384981) (lf 14564384981)) (node (lf 8523800631) (lf 9076491716680959082510) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026919682631049348) (lf 7822338300747308433424) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1564857) (lf 9371864823832450269238) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 1062942981353209898) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 8707610881700160389140) (lf 9445872510601273245884) (lf 9445872510601273245884)))))))
set_option maxRecDepth 524288 in
private def p41102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x338407480c913d14ade39c92bca5671cec1ce8304a5273804723829d1bb547ae334873123d52346028817e90774adc46888a1107638aa450c83710661a3c368483ba5664adc46892c51c7220ec964929325862282966c34b0f214b0e0288d0d0c96105c20a8445258606fc07580bea59320dc41885a52592393a949c8d125664adc962929310754b2e41b883125931a5c3825293809238e4320863901e236340779293037e35942e78197254f0e740bb5293809203bc6b28197037e05e2601c837106a20c4949870490774b1471c88371062190431c87050e16195434b8e4f0b9e112422285a50aaa4b2441d8005253a22860788d8c9077393c20a8405058238e47008837106a20c432586470c82105c20580e91076385c3428223040e0a2c3c88e4d1142012c049800d1aca152c2958c83190e1dd460148a19c9e380441a8831081610146c683a107062fd46198775185d20ee008843f0a46145447d883b11420914120838304be4a9c6c652c99c9e34fc70088310c96105c20a840b080a343414780e7258633740648a1b1402273c3d8849500ce09844f88e17134236dc1d0801702d14b0e22584571c2e479e24a91e6a57b20cc41887d10b96477a468d2b3256e20dc4198e051c5a391c36886db0d22097c72b8241113a22844528839107620f444488d111f623b495e8e1b258635a407792c79c7a4b162b38448a587005421f85230a7638f42d285150aaa1122960c05100054afe18581e8a57b20dc41986d10db6097c32a8835257a39443b2830723d607a46dd52bd906e20cc36886911cae1b6c12f883510624aec6dd82851a22125423784270f5e1d0463552bb906e20d40f292b984221a1295bc8371062194438286591c8d4ace41b883310624adc34a92b50dae4acc33186610cca097c13e87050b22386c7288dbb1a2238b424a92b91072239423752b9911223440f48747084d4ade41b88311c8e1a6c38252b5906e20cc34a86d0a56720dc41988310ca2194c38287d11c5a391c72b86d70cc609f470d8d11092a4acc6308bb70f66091c60e52b38f621ebc60b824717614ac641886210c9d4abe2f9816b035505be1ef816f03954ab617481eb046d2a1654283a9074a2a32542ca8507622aa2955c82d0ade180431852a9880a18e40e5416982d2000a953c04b01254a96318880f12da243a951c8b3061d4a8632f81fca53f0b84147529d8096000a94dc5870a9933fe67f8d0108314a6621485f509814a5e34d8706a52b23141fd52938caa1e3a948c3030e7a1cc42a6528f841e08da946c73706054a2e399878ea513212448d52879086252a942c96311554a0e4b18900922f211c48b8630915f179c356826d094222bc47ac91911e925b64b7896ca1ab437c2d390d4a50336b46d58418a4ff197421e527d872a0d0493dc73b060949e617483bd03d633ce67a8cf3083149de17483bd03d60a226e1cdc31b8a106293ac195061e21dc4a688b4a4e71a7c32b52718cb2195a937c3bd05d21062936c6650cd612fa935c6910cad49a642388caa4cf354c6aa8418a4cb371c6e48418a4c70c8c10f81fca4c31c84384525f863a04726accd571ab2106292ec46d23c6090a92dc3410831496639d865690b321644ab88e692b724344ad52578d36195a92ac6a10915494e34f9252917b25bc45e525387360972409c6970cad1836414860d102549464148812a49f258c43a524d905e1c64925c3fb126624d44645249905620bc3585235a46a2392923c53b0a3d49164b1892ea487013413b808ea48319a432b523f8e6e195a47bc92d12de23da91ec6b12477227448ec955123948e68f1846ea46f227491ac839123a1ad2919c839123a1aba918c837106620c463e86e718ed48be4198b51176948b614e82a31a5d48ae41b883310622f5c5e886a7176d48a632586410006002c00284c8a44f1054205801700220a4a8efc201106e20cc4188415080a477c34b873b0fa60e6c382870709d20b028e1c83b2385489614d8244a447051408f51f9809247e241fc83f114d48864538423243f20fc46d521d88e2478c122521b92ae216290cc567026d485e3968762a42b004c00148e9928a23a28efd1df0cde36440788e3ca42720fc44951fd906e20cc8fe521184c6483e0f4920da3e22272905c0f11b2148268ea88f8a40f14a42135201906e20cc90052058236000a47fc90d11fd480e0328d0c91fb249c47e520184f21b4a8ffc4550d0547f625486d0a3f739642948e20a3bf1ce48ef51f98022000a8fbc1051ad547d60098124a3e7191c3208013002e154a8f8c955111121464aa88508a7b20d4419853d0ec547be06d91ed809203028f5c83510660c7c3b251cfa3c211c25a8c8371066473c5a851e98926479e23791e5a3ae108a8f1c8a523c3243447651dfa3a646e28eec49323b711bc8ecc42723af23948eac95511a1474e41a88310aca1e3a8e8c64b0c8e18e420b84110ace14742238449026a04dc27580b7000600cc088814aa39f20dc41986ab0d5a2f3a5a8cb510d4e2d3a8e6c18300dd472e1318dbaa393012400151c78926109a8e2c26303d1470e4508242a383251445051bf9b2238b42d38e3ca37b19548ddc5670a4146e6338866f1ca946de35586ad193146d671691b38cda38ca44ac957112946c641b8831056e1c1a6ebc3511bad46be27b82dd0e31) (ReplayFast.packedGroup 6 0x4bcc3168465099118b602f808513d2075431652fb806a117c66e52f98aea1e7a97bc35f06c22ce401e8a4ca5e70b7416f8b39007627a2975c035106220dc60688331826192c3238641082e10440a58cdd02221aa4353800316b62ffc03d84c8a5cf00d44188837181a20cc609842917fe1a9c2328cdc9817053401a8831106a304441b8c0d1066304c413864b0c8e190420b840b01ea154c0d4873f153a1e7c971818312961aa4353884316b62ffc43084c9010a27a416f862d89f6036201ac659006a1a944188835182220dc60688331826209c32386410da61b443168c0b0c5618bc2ba85790afa30145fc8a4d085215242a5873f021a2a741d987ef12c2051442092d9125e27a416f871a981718b441b8833006a1b443528831106a304460988270c8e190431c92e701ea4bac39f87410e8630145ec8549022604642548a4d153a074c2f583b325e6210443a896103221fb40a685d1181616a497ac5ab1c4d4bce418883518220d840e992ef90da04fa975d2e701ea1a944188835182220dc60688331826209c3258417082a4bac54e81d10bd60ecc97187ef07f20d7c1b0896112d22ce45268841108e24bc43d871b032a13dc27d805f17f227a401e80eaa5d74b9c07a8837106600d436886d30d4a20c441a8c11181a209c975879f1292252c4a888411086211c4b0893110e24bbc52681d30286006c96c89e925e30b7c27d871aa5df20cc4188c13104e04340858c0517b2178c976c3ad0fdd4bae1b0835b149a042c5ec52e78c5a20dc41980350da21b4c4188641082e102c97292e725d32a7404681aca5cf1a944188835182220dc60688331826209c3238417082217ac1d987ef25c625841fc835f06c2210459c8a4d125e052c38d803d09ee2fe2972c831106a30444198c130c8e190439f87410a9a3012971c3b30bd61e7c3f7894925bb258c4b052d98c96105c20a808501d54a0e3a085750bc61e7c298928312914b5e9648426911320d441b8684907320e444481e8a5ab107c964c8db257b484c0f4521f91222e7e48688d89127224c90f84268c5b00d41fbc73d0cad00d695e862d173e194441a865510661a5434892d70ec61cfc41886a5106e191c32086850d0600d42a584bb0db64b545ff403580be1cfc2058405060a0e8402583f7006a000a1fbc14d106220d460888331826209c32384170822052c52681d306c215f43cf894912962104421887512c224c41fb816d153a17ac1d9819287ef20c441b8c0d1066304c4138c0b0a42177c22087ef18020fdc277871aa57b194434a92c90c5b20c441a8c111066304c96e862d0e7e1d0496c8c050d26194441b88351066192c342868303d64a6436d462da57a077c3528831106e30344198c13104e017c1428b5b05b20ec413688ab115a2104422892f12ce1fbc316871aa57b4b745cf86930caa19443528831106a20dc60688331826209c3258641082e102c0d68a9d0bd60ecc3f78961108224bc0b58763257a4a6436d8bff03d613cc59c82dd0e354b765cf86550ca220c441a8c111066304c5ec87650e864b640b54b9f8ca21a944188835182220cc609882701ea2e7c0ef801325ba2f640ff8743075a0d6c360830f17fe22d42f3884312ca1fba96ec31d173d4b4e0f58684a57b20d441b8682973f20c441a8c111066304c95e8b9f17b21d0c32886550eca1e4434792d2a57b1a4c34a86550ca220dc41a88330c96190420a840b05121b6c26092bd0a8e1d8a95ec69525ba4af25cfc6930d1e1a5432a8651106a20cc00692e30ec64b7472891c9173d4b8e00686910d261a5441988311826190431c840b080a046454e929d074217545fb8c0b25c3056496fc7b31b414b7634886950caa19444188835182220cc609840b080a1d043a18c0517b2046c18283a1253a4b2296cd2d9001a1944142831d03fd4b6e2f58194a5b31954328805f0d4a20c441a8c11106e30344198c13104e191c32092d703be0a145ad86db05b20ec413684bb115a154c4228c0512ce1d042f187eea5af1044205832d06014b5641888331826017c96a8a9d00ee021c00152d58bce209c205840503a20ecc3f78969108e21ec0c9814d07420c12969ce590cda3942964c831106a30444198c13106e192c320841508160a2436986db0caa1a4c34184c108521d8c6028741257947ce7008d0d04c236da65cc8371066192c3208665002e1b4c36d869309812e7e4188837181a192c31c8415080a1b7416384eb173e1ba4600416b9062102c3208417035a2a746898d6b030636544188641082e1044205816b1ad606b454e8cb9000647cc19692bd25870e6417e51f39062191c20b841123e60024602814b0206293295ece071a2620c420a840b259236f265ccd131062192c20b841508164b0c02b805101ce4af410689e9044201841448b5a82d705344188837181a20cc6098cb9104e105420580f502d62a742f583b3032221ec42389690fde1a943548b5b05260a3c968c013259f015c001416b9062065c0b58109259e29320b5c8331062304c20a8405000605a4961805700a205ac5fb8c0b041e1ecc1638e5b0d2e1f5a967cd131062192c20b84150822102c003801319c203ac95e8dbd13d2007459c8237251e0ad470392c9851209845ad52c39bd220c420a840500ae01447038d4705820a6c5cf52bd9a8e20c43258417082a)) (q (ReplayFast.packedGroup 6 0x27a660e87b318c11b6e41988370dae1a9441a883118d631b44138647082e104420589e9010e003455a80050296293452d8be30afa0d84971873f001e0cb236bc6db0ca21b5a526c835106231ac1ad883318da1d0c35288270c8e105c20889e9010e003455a814b25c615f452d49e98d4a20d44188c6b106631b441386470c82105c208840b11be00240f9801317c6052c0d6874306b6296c55a857d25c5237e20a840b0512196495a48dd882a102c46e81f3000a0a4a46ec64b082e105420580030eda07ac021807301ce014c147476d882a102c149804d05151d9e0c0825f0d52018404c8d0c8d1b20dc41a8685007a1a0a0b5c76d0ca61d9a046c00f000502160048002806b20dc41a88331062209c323864118263034608808d17f213dc2bc8b3925ce021452681d306c205ac5ad82d90d521c6c498884310de237401a814311be113a01ac03500be20c40428a4d011a2fe43258417082a006c00f80eb13d100d64188837181a02345fc84f7106a30444198c1302d62d6c354882705b21c6c498884310de24bc42088ab25ce00d4725874317b20ec40428a4d06c2074c2bc8411081609b40ef832d01ea04fa0b5c83125ce2ce441a8c11011a00d44198c13082a1044205816b0e862f64346832d05160a4c08d8a9d809a000a346c837106a07d40f5868c91bf106c07a85529137212444d416b906220d46088085149a0d849738837181a02345fc857909ee00d44198c13104e192c3208e4b0f3e1a9c4a78bff108a237c0b5844f180a106c264416b90620214526808d17f2006c00f92d913d1021659c8831106a30440468bf90af200d44198c13104e105420592f325ca05ac07a8113021a2f6454e83ad06b61e7c0428949052621040ef92a282d720c441b8c0d1066304c973803525ca392c3538bff25e62ce432386410aa6489c001807b02d54b9697992e71672023401a8831106a30444198c130c8e190420a841108161d0c5ec81130aa64b9419692270e7a19ac0018305087601ec126828ea5e74b9c59c8831106e303441a8c11006a20cc60986470c82105c208840b16b61aa4725874317b2044c2a9832d0296197400592eb846207ea973c837106a02349734c0580be20c441b8c0d106a30440468bf90af213dc41383610f3e252c421808503a6218454e808313d20b7c06c408580be20c441b8c0d106a30440468bf90af220cc609882725c64bac35389e9010a2ffa59cc831106a30440468833182630143a08b3924fe004400a92f702d52ce64198831182620d46088c050e8220dc606808d17f200d4325864116722ffc25f84c9009e4bdc72586a925e62d6a97bc837106a4b9e32d868296731a9c20e8e16811b00d44188835182220dc606883318262ce45ff86a7011a30143a08e4b0cb64c1a57bc8351066199c983408d8c96023400d8af7085e106c4188837181a2ce45ff84f31066304c35385e7104e105c20a92e700be12844788841125e1c6c16f89e923f203a2973c83116722ffc046801b0c96105c20a80eb25ce27a257bc831106e30344198c1316722ffc353808d003600d43258417082a4bdc57b80eb1a1a27a403192e7022e2a7257bd2f715ee4c0a97bc08d0036191c32084170822052c974c54b1803159c09a4af7906220dc606883318262ce45ff86a7011a006c01a864b082e10540258049255203a469f8af713d2027c6008441026d2ce601a8837106a192c323864125d22ce421484bf0992013c342865b2606154a59cc831106e303441a8c1125d22ce41af808d003600d44198c13104e192c3238641082e104460287410aea178c3cf89491082240498086a916b64b644f4801d149a052c07a853308364bda980c8331062304c41a8c11180a1d0401a8e4b0cb64c22974d2e9006a4c04725864b0c8219e49848429260a1322984c83510664c1e3988762a60b00d497486792602392c32586470c8210a425f804f2606152c397865708ea4b12981c00d00054c0601a8831106a30444198c130c96191c320873f0e8230142148553097e132497fc00d25f7013c00152e9806a20c441b8c0d1066304c32586410d522d6c97492f7897e132402792f38116000a975c8331062304c1d985eb106e303427d82df03aa20d46088827082e1e7c4a4894b1082210c43a88611226064c06a8631029a06cc04d92a915ed4ba64188837181a20cc60986a916b64bdc046801b106a304441386470c82105c208840b083610a460287410aea178c3cf89491082240429980f50296293408192e8a5cf20c441b8c0d1066304c35380350c82105c20a840b1a1a018c0328a9d16b606ac967828e981706ac316c0590005023601a8831106a304441b8c0d1066304c325864125f61aa43538b5b17fe4bdc97992e7097e1324027805f010a02344f48a9d03aa0b7c2f583b30c5a217c420887503260654605857d149a48a497552f7906220dc606883318261a9c5ff86a916b600d441a8c110c8e105c20a841108160d7c1b0835b25ee2ce45268bd903d6052c087829325fb01ec00152f3906220d46088c050aea20cc6098741106e303497d86a717fe1aa45ad8035104e1054205879f1296210c43092f325b233844f4865b05be1db431692d305254bce4188835182230142ba883318261d04413879f1296210c4308837181a4bec3538bff0d522d6c01a864b0c82) (q (ReplayFast.packedGroup 6 0x1b6c0f0803b0442190420b840b0ece0d1c001876d009a013c0258049061e29340d492a91c9e04bc39d810b06011d9e1108cdd007636dc41884150822236236dc1e100760884418883318da20dc6338641082e1054205829316f21aa48f988b5140e1d9c36d8ab491b308dc6ed8213168522d601d8221106e20c4633883318da102c20a829316f21aa48f981e10c96105c456c0e71157014c00141e180760884418883318da20dc63388350c82105c20a840b03c222ac1498b790d52343466e8007035a2ad40308a07005a00bc34548ab83c200ec1108835106231ac4198c6d106e319c4138647082e104402f8005001a2fe466e8cab02961aa452d8b790afa0d8403f879f140e254c16f84fb01b220f6424886683c300ec1108835106231ac4198c6d106e319c4138647082e1044205801b115600340a58a5b0afa0d840f08a0700fe01f45bc8ab50d52359497181010e7e0cb45f141e1906a20c463584170822006c32388ab001a052c52d83610afa074c008805f03c22d0c110883318da20dc63382df09f6007c6218679107a2de40438ab5076622b45f1826d0e8604046b548ad8816088420a803b051620c441a8c6b104e1044196873f0e621e7c32b894b0496093c4218bb7183a231c1e583fa907b209c35480830e36385c4988423108623644a5883d0f3e22443a181e69157006c2088415007620c40f08b43046e0004110883318da20dc633864b0c82105c205829301d62de450386a923e6343403080c9156a34fc0d582b504aa059405e41e1803600ec1108831106631b441b8c670c96191c20b84150822102c455829301d62de450386a9003a36dc6868a5b03c201840a58be3022a2ad2455c835106231ac1af8211003600ec4198c6d106e319c4138647082e1044205800d0296296c342857d003a196c503832d00fe01f45f18b79156a1d0c35492e29153001400146dba59e06aa01dcb39001e00ec36d865f03f51b6e454803b106a20dc36d48a980762ce400792a080772ce402f81df106220d44198c6d106e319c413803b188613dc0418b7903de1a0a136c8351066191c320876502d61cbc2a5408385b21aa41d8826d0e364914455403b9672017c0ef8831106631b441b8c670106006c01d8a0703aa0b7c27d80d910be210445588a917c607ac5bc86a9076209b2454c831010600f452d803b140e20d4635883318da1d0c8d840839672003c418883518d620cc6368641082e102c04187430e822f8c62b81eb061e046496c430f8c96105c20a8099012e012407440839672003c02f81df106a20c4635883318da192c3238417082a10441878a0701d201240418ab5012e17ac1d981eb17c60d6c45480f502024a8a454c1d124e9020e3258415082e03a404d8b39001e017c0ef8221106220cc636883718ce209c320840b01062de416c86a9076232d4725826d0cd222a445681ff10962114195887f12ce06a43f7814d0c4e06dc0df8b10861f2ce40078221106220cc636883718ce190420b840b018e0c3c0f58b790132024c354804b1c960cac0d4430f906e20c463384fb05be075459c805f03be20d4635883318da209c323841708222f8c1d6835b2362296c0a580f5061e22cc45a88411086217c462887701aa0fec97292db15694b9604d8835106620c420b8197021a4aa40b58b11036236528d8c8311672003c3208417081646c407a8101156a4b6694e81a8a36320d44188c6b0afa0d6c4198c6d075a07540ef830f116621049774c4d8d3646c259cc221106a20c4635883318da20dc6338641082e102c59c8be325b24b940f58c4d16f22ad435481ad1c9604643a08c56a5cb197c44452d990622ce45f1865f106a20dc320841708160cac0d68ab5189a1a12951c14b14b531364188b3917c608844198c6d106e319c3258417082a07ac0f8823116f203ac3b38a069823197c41b883504461a1259cc221106a20c4635883318da1d0c59c91eb1c952ce68f5840b04421054418883718ce20cc63686a916f20a3c41a8c6b0e86344c32f8837106a20c43258417082a1a14118822301d633846f48a070cde03247288d470d360aec38348dfa4ee1a12110c221167220cc41b86d7106a237c0f586db83ea1a12110cb390db620cc41b86d7106220d46358c6d0c96105c20a8be317fe1d0c68988df04f2199436888a103fa1a443498e5b149a304411080eb19c2281c06492c11a8d30467288e071062105420282c31bd20a745db48df906620dc46f86d6981b108c602d21f03c92ffe41b8835106619843b286550da12fe641a883118d620cc636841108161cfc3a1874117c6315c19680f50232044c55a8a5b03a217ac1d981950afa0d840a18bd990ea258c4364b39906a20c4635883318da2f643a18b3917c52f6641988370dae09f402f86a51062319c413864b0c72105420286590da22284348869317b22ad40418a0703aa0b7c27d871b126e211c43280d501360b1c2758bb7014231325ecc831106631b441386410c72102c20281d10bd60ecc3f78969108e21ec0c9814d0742175460e815918c124ce422893296b701cc0014b39906220cc636883518d61d0462b8411106e1b5c142840b0e7e0cb408c8ab507661a942f5882703a203d402f819510f6211c4b487ed04fa1b6c32c86d10d264a74526c7ad106220cc63686410c72102c20283a10baa) (ReplayFast.packedGroup 6 0x23144408833194e0ecc0e88077104e04a40958b27006a0f4c1fd81bd05b6033c5a2803d1979210e4188837106a32941ad8833194e1d0c4a488270f3d04361ad81d10afa040409f4077906620c441b8ca7106a329402f810d14c2074c2be836117b22fbc9988641082e102c03b9327035101de4218076a64f210c94e531b83a617ac080930c80ef000c4198831106e329c41a8ca517b22fbc3a1807700f22e5436b803b18864c6a96fc15325bd4a0e41a883106922fe639b879097b3210c9938831106a20dc652810d14c20d84208840b18222fe419680f50006012c027928317b2322a941c833106220dc6538835194a209c32086390e824a0c6ca8e2f0a22169c2e88c9a97b320d441b9327106230445fc841108160cb499980f5194a043453083610afa074c02f8833194e04645ec8ac897f320d441b873f0642196c3418455264e30444218831106a20dc652810d14c20d842be8833194e209c3258641082e102c001804b009e06a456492e30d4a2fe425f803aa66720cc4188837194e17ac2f18ac90232322a600c835106614e446cc72f0ec522d64a6886e9097192c20b8415016603a2421c831106a20dc652810d14c2003c006801111b21cfc1b0857d104e22d43cf894b1086231c4a3884b1172196c1368c01164e4c9c1009333006a0f4c19848d9906620c441b8ca7106a329432386410822102c46c4c0199ba000c0068cdd106220dc0018011001e04345308833194e20d465286470c82104420588d9183a1cc439f8831106a20dc652810d14c20d842be8833104e191c3208011116a196c3cf87631296152c42188c718024cce9938831106a20dc652810d14c20d840e98833194e209c17a8207186e2f441d483cb07f60b4c1678a1d00fe2e52998cac90bd604045ecd30d17b204fa997c8c707f5337620b804919b94c9e9988003106e20cc4188417082a1014026804900964cbc16092a917a22c9c04e8a1d00ea01cc01d86d703c238049938ddaa66320c441b810d14c220cc6538835194a191c32084150822102c007800d000a004411b86850cb623662a9832d191623645f7532f906620c441b8ca70c8218e42058405009a0124025804f1a56477c1d085d51a9a4cb661b932b8f66326a994c65d0d054a5e41b8831252d4c9e41b8831082a101404d829b05822f42991c1d302860364437894d10c14c7e645811917dd240e2d58c9a908f211c481487f8cbe1a0a086d31d106e20c4001887f0092012c027810d159235e4621931e9af320cc4188837194e20d465287410e86322c0898bee90ff4c7402f88371062190431c8417082a1044205840500060134024804b009e04349548ac9164e35e499180350256324c305887f02a6054464d8c370baa477c3e78347058234ac9328bd10e0e4c9614f8de290ff20cc4188837194e0ecc2f581d1104e102c202819310e621ec425884710fe25a40dc87eb079a1eb41d08c36a64720cc4188837194e0ecc2f581d1104e190431c83d32646064c439887b1096211c43f896903721fac30387ad0baa326a991c3d3106220d441b8ca506aa20cc65383b30bd6209c320863902a6326c2ea87ad23be1fac198895f264325bc45c531f906620c441b8ca7076617ac20b92a9164e20d465288270c8218e46ca8d4702a606c464d85d50f5a477c3f58de912be0d1c425803511720d541984d79906220dc20b92a9164e20cc6538835194a191c32086390e7e1d043a18c8b17de153439e8567026e14841a382f50baa30dc8ef81511af14c76323841708220034002814a821b20cc4188837194e20d46528641082e102c025807900ee06a401d86d718862e5408686ad19161d04725531b8d5a392a63cc8371062192c3208417082a102c260847b00aa016423b8c9b01ce06ac9548c79143a2b24593809f02a6348a98cc951262f246443853159bea386c14e8dcca62701540015311906e20c415f8706a61f1a3c382530d87660652976c74325d94c2e1ad879ea61320dc41a82110d154c1641b8835106619843b186550da54c0641b883525e719643414c0b8c82105c2058c0b023d218e437894d122521164228862a5df25bc43f417182e2000a973c05b00054b9633192db802a10fa951c5670a3949d63258417082a11140208071015e039a922c83510624b3290fc347060147de2758448a36320d4418879099bb012c9544b39828a04d20f0c837106620c40f08b39194d32d620a840b052607845884cab80b60a3a635c00f25f5319e41a88330e620c843b24c5783c6487c2124c438642307632d883510661cc43b24bf9906e20cc4188ca703c21db63b6800297c719a40fe4bb79c42124c7194b79906a20cc086810b02d52d0e41a8833106232a43bd8c9696731aac5cd4b11906620c441b8ca70c96105c20a840b01d60a4c5108b9b00ca1aac6864ab5906e20cc20a840b0dae198495a828883c320dc41881e0861f0d849714221906e20d434541e18d4e1ab45ca403b80760884418883718ce20cc636830f0d522de43b681e1000523663a191f691671d0c1d6830d0f3e22cc4b18948861f088401d8db70db6017c0f0883510660c3c00d8bf91c96196c39887650ec60c1c29188d90422293470b8a5b88ca10ea526c427140f487c0f348d984420c3c01d86db00be006c5fc8e4b116b196c4444767906e20d41148684861f)))) (q (q (ReplayFast.packedGroup 6 0x48a2299c831106e01dc2058415019e0a4c5ca86410c96088426284171a1a47cc030805b143a48a40754221819e01dc41b8831082a102c01d822105262e540f080671a19088601d80cf006e21044b08875106620c441b8ca7076617ac0e88077106a3294413864b082e1054208840b0d4a2ad436b92ed0fde0a245f78741065a322c07a811b10be4c32067c037108225844198831106e329c1d985eb106a329441386470c82033c11085330d4a4bb43f78bef0e7e1d04645831d08ae154a421cc370baa4caa3cdcc79000514ce11080cf001200dc4208901106620c441b8ca70bd601dc41a8ca50c96190420a840b0f361324262841b085219ac64587410aea14cc0818a61007a48a465581fa8f3700dc42080cf04421e6c01d800900ee20dc4188833194e191c32084150816210c39f88ad01ea153439e886d1a1a1f7c0f080031a360a3c128824d0fa521b603b88371062192c20b8415081621b2456c831106e20cc65380cf006e210401d800910ea17ac0e880770c96105c20a840b261a21b60318067143a2e5407388ab051d210e0678037108200ec0048961106620c441b8ca7076617ac03b88270c96105c20a840b0fde0784147884310bf018c4568a1c908701dc8f58d128f3700ec0048961106620c441b8ca7076617ac03b8835194a209c20a840b19161d042ba87ef03c20a3c421879b0cd610fa421c90110ea17ac0e8930d093614ca3cdc077106e20c420a8411081610140818a610072000c50e805b00c634142498cfe8ef719ac21e46db8d4a192c32084150816015c02c828f098a078401d43f9906620c441b8ca7076617ac03b88270c96190431c840b080a014c0288055098a1a9436987ed0d2217541d0932c8443033c1188220819f00dc4208875106620c441b8ca70bd6074403b8835194a192c20b841501d628741fc873f0e862fbc36d930d00c22e540f58221106220dc01b884102e2033c64546db906e20c40b88c8b0c96105420b807701d6287447888751066329c2f586470c82104407a86db0296154c530841b085200ec03184f50ef612821fcc837106200dc42081711916258443a8833194e0ecc2f588270fd61fbc35283f9019e1b6a3bdc1e1197a07ac00e8b448db720c441b84170822191c07a814b14c204045f7864b082a01dc0758a1d188a08841f981eb00c22e521fcc7ad106220dc3258415082e01dc0758a1d1066329c1d985eb03a2190431c930d0322018c0a686db099210a462283f90a8e14ec2e98e3f0b52326a1fcc831106e192c20a841700ee03ac50e86470822052c662801f14c105c641888370c96105420b807701d628744b0890110ea20cc65383b30bd6074441a8ca5104e19043a085750fde1a940b8930d0a66018c20d84c90db505c641b88310c8e105c20880f5020605c21f9c831106e192c20a841700ee03ac50e8833194e0ecc2f581d10c8e10440ca8cbd01ea007c0b8c14b14c1033e6088831106e192c20a841700ee03ac50e8037108223c443a8833194e0ecc2f581d10c8218e4067841b085200ec03184f5032633e424e814d23be119c68d85d51205033e32f8831106e192c20a841700ee03ac50e80371082258443a8833194e0ecc2f58835194a209c3208685019e01840318b950db607ac2648bef0d4a4bb2067c1d10c8e19040ca80f523d6154a01bc833106220dc65383b303a201dc41a8ca5104e192c3238641082e10544368949019e2fbc01b8a610afa0d840a0813f003603d408180eb1916287400e801f168a311405a81df03d62e5403081711086154a0b8c2d7083610a401d84f5115d02d641384110816217a01bc077106220d441b864b082e105405a8a1d01d600dc01c868a816b20c441a8837194a0fcc649856f019e2fbc4a48911110220cc65385eb03a201dc41383f9016a0fc41af8355168a00d40b88127028a2c9c3058631037a03440668cbc816b25244188837019e2fbc41a8ca507e6324c2b783f9118a20cc65383b303a2209c1fd80b51af21e6c3bd8035024e2c9c1e682f5186d02d646281d1106620c441b8ca70766209c4a48835194a15bc1fc83fb1222191c20b84110816052c0b880b50012217e19688438e7e1e7a05ac4170822191c0a580c70086000c4188835106e32942b78833194e17ac0e88077104e02d4593860b0c6213d436d845718f102d641b88310c72105c093803507920f4461b8bd1016a05ba0b8c4170822191c0a5801b106220d441b8ca50ade244442f8833194e17ac0e88827007a00c462284f90c624aac06b860b1936026c593817125510fe603b88371062191c20b841107f20b6c16b82d3168a2e545e892770492210c0a580310005210e4188835106e32944138d790f3d0fce4188837019e2fbc4a488c51066329c1d981d1106a3294413812902562c9c01a835507a60fec1f98d7902264be464543f3906220dc0678bef106a191c20b841102960fcc4218a1d006e1a2a421c077106e20c416d82d705a62d145ca8bd1006249dc124800287e720dc4188039007a287416d8b44819f2314440886d106620c441b8ca70766074403b8835194a209c3258417082a0d6c0868a61108618a42b78c93025204ac593803507a60fec0de809b01ce2874067883710620fcc06581bd02522c9a067c831106e20d465288430af231142b78c930c5221b40868a6106b6) (q (ReplayFast.packedGroup 6 0x300223ec641081600d401b88331062191c20a87e923d60a244248887187a2d9c354817123e61984982847d0006319c219854a910f102c20a91eb0512190420b81ab006a00dc41988310c96221c6508ac717222b243548171255247cc3cd8003260a10cc2604887881610541448833106210442028159159a2a3c3d98e0d1a3609846e14849881610541448833106233c46be8da11aea09845cd8b910f662d9a3f4c83310621cb43ea479b906a20cc325864109c2121424586510caa1a4c22287630852132223ec72f237500d620a840b08fa014c481803487a320cc41886410c7217542e886910e721f4a187c849110d00d623e805500a6310c04d86410816105c3cd81ab00021cfc41b8835106620c43258639080a274c32886550ec62a6c35286d70d22130494c85d5074230042228447015e02dc05c88c50fd20f4401a8d0519fa33c4684823b0b4e30ca01ac835106620c44138647082e104401a814b00c2287c51089fb130e15e418743d1906620c45cd8ae117224b7c5b3403583a200dc16a8835106620c4413801b008204ac01a8ab909f6018406b8b9b173221941d9926907a12ae641a88331062209c50f8a2113f60d542bc92e29537014c02a864b0c82105c20a84c5007622b40f080eb015e38ac6868445092a115c70b49d380aa014c62186410816105c0d588310c96217c262803b115a078454280af015a2a6c01b883111be391c3748ab890bf20dc4198bd888fb190420584170f3606ac41b88330c96105420280e713a6217c02d88ad08f611dc23e88df058e2e545bc8bd98cc21b4a5cac6410816105c0d58037106620c45ca8acd0d522a3a5cac4172552192c20a80e7006e20cc4188b950d5228845eb8c7d00c202846744b95806e20c45c18b5315c22e4437481531b212de620a8405058e192c20b80e7106238046868d3f1c8e0a7c4f18a9b00c22d4a456c837106600ec36b81e11159217e3258415082e039c320840b035620c402e8961098a00ec62181e1150a343442f89a6950b363468681831ac9258641b88330cc21a5436947e9806e20cc4188827159a269c5478a8509f60b7c35487e910832584420892f0e351fa64198831159a209c32086390fde1fa42ef87ad0baa2b1a5a2c35f156b492c38d49d38c961054205863913a6016c124929709d647ac149866115692b260ac815116452ad641b88350d0a111422a864b0c8213046218a6103de07ac1364a61882a102c55a829293a7102c20a8903a3d60a22462c831118a2a6a480c3830485237e41b88310e092316419883117ae2f2c9708ba8915f05646d0479b906e20d4419864b0c82105c20a840b0db6014402b80e7188606b43cd803b115a2ffc33088df0dad22b6418841508163434147887590be269c03389d290bf018c0328a8e8f37190402c864b000220dc41a84c50cc21e6c94c86828f37190432584c50cc2130422a843c80ef115c0204037881601dc3208417106220dc01b8ac9035a310c20580770c82105c4188837006e2b240d6879b000e21d40d58833194e000c0b486db255e30dc7258c9b0f66396c34887d68f3721d403b879b115a344a3cdc85f00ee20c441b80371592102c3208417035a20cc41a88af118a05ac2a3879a918b20c441b80371592102c03b8641082e06b44578b7910be06ac325841502320cac0018c0b00ae13141449304915f20d44198115022e05aa456c85f106220dc3258415082e01dc0758a1d10ea19042058037159206ac0d68ce10192351c02888ad002a1304264869309c2122c0b380be915b20c441b841700ee19042058037159221b696081aa90bf20c441b864b082a105c03b80eb143a21d4320840b006e2b240d581ad1886338468980c91a8e217c0288b45003a2984084800290bf102c03b8641082e20c441b8037159206b462188751a26217c4368c4490eb102c03b8641082e20c441b8037159206b44198ca7106a32943a08743263d21b641888370c96105420b807701d62874320840b006e2b240d581ad19c2007c0648a611a8e0424960485f906220dc3258415082e01dc0758a1d10be102c3208037159206b462181ab1066329c41a8ca50a662fbc3a18ce11a2603246a3805110da000c00982890cf24ad2436c64100ee102c20b8831106e00dc56481ab00a206b420a92150525217e01d8077106e20cc4188b950dae078490148438dae07846864533882a102c0f592770cf24ad414943f99b0a126467843f385121b4a1e8c35507a20fea110c661099105c62058415051220dc419803b0dae07848f940cf88161014350869d074100de4198831106e329c1d985eb03a201dc41a8ca5104e1054208840b006e210443a8961019e05c435292ed0fde1fb45f7873f0e820cb464580f5023606440a68221172a0a2400187ad106620c441b8ca70c8218e402d824d108508864198831106e329c2f581d1006e210443a8411019e209c41a8ca512c205c435292ed17de102c1d987ef0e7e0cb407a930d0e82322c08d822100ee192c20b841504be018450e80e700060fe42188c7882e308840678037108221d403b88371062192c32084150822102c2028293099213145ca853310be33cc1318cfd00b648a40b883f3191610a4622485f8a6620c441b8077081610540678293172a19043258221098a105c030826504d228746d480eb00b6) (ReplayFast.packedGroup 6 0x35ac60884551aaa154c6ad8c8f0a52358c39e80030a3e012c02791df0ba91a3639a91d2889f20cc418805f0282311c20b84110c8e052c532802d0c821a345668103191e11542a94141906220cc20b84110c8e052c532802d106a32a401b801f089e33840a08cc48ecf20c441984170822191c0a58a6503be00b4320840b035a1d9c56681030202323c5f985530cd621040308b9b03d62222420c41b106620c441a8ca9006e10442028cbd089e00746238b47085249e4421476799da33140648d1e8db712ac0278090889f15f427d82df03aa007c06c844f10ce233c471468d882e190420580f525b1168620b8641081606ac36d8002828300b441988310c8e190420d852f028114ce0168833106220d465486470c821044205832d0aa62fcc3a28c8e893b392c6db830b1ac90d7e35292f084cf349c419883100061db45cd8d3f04d2098c674804d1a5d05062a98c8e821b20cc4188c7d006e2f5c3748833106231f441b8bd70e1602846a1403d926e00e648c8864806b0b7c27d80d48067074c0a0402d98861cfc4198831106a32a441384170c82102c01a801b005a06b456681d1006629941b0857d120500ce01a865b0d1900b601a92f7005a196c3b3801b106620c441a8ca9006e209c20a840500be00cc5328039007a28845a381d505be13ec1af80d910ca000c48c804d0092226449b82c104321c649168bd6806720cc4188835195215f41b080350036074c39f8960805b00d400d865b18861cfc4198831106a32a401b8837104e105c320840b0016001413681ad159a07440198c470d1613dc2bc8031005a2994510836105be1e7c4a5894d10c224c406c92f100c21a9446e8b9a806720cc418840b1886190420b8005035a2b340e8800900361cfc41a8ca9006e209c20a8033005e299451083610afa0b7c27d879f12962534430893101b24bc403086a505262e6a01ac65b18861cfc4198831106a32a441384170c8e190420a841102962994420810d006a2224133800f046e1cc41a392e90ec5099e418883314ca105c323864108164a740d48acd0206323c2a5856700063374098410d906620c441a8ca9082e10446218647029629942be83610e7e209c3cf8951123221c40e9814125ee252c4a689131292258c478864b0c821054205841b10922a14133842918da12740d680eb159a2884086801d00c62fcc5a385331085127601b84f3106620c441384170c8218e4205805f253a06a456685e90c62127423385d11942166c2d08d8884cf20cc41892f7150a209c39f84170822310c323814b14ca20d465488410cb619042058c8f087e040c56681ad00f2099a542c42f15ed298641a88310f1d27ee0308b9a92c3209c481c79f12a224644388140915b001c001410f821e000a42fc72b08fb196c32b42218d42195a01acc430069078600a8002806b11f41108035106e20cc418864b0c82105c20a840b035a217c01d86d7108621d407380eb037e000c4188875001600ac0f088878ace04c242fc26710bd210e41b8833108600ea133c667106a20cc39882670ec521ee0058a5a83c3078471c8d651062191c320854b1c2e14ac55e80671715217e325864109821324349885e9093199c600447d988611f2420c1d306c215f409f93190f3d1fa62f583b30fde06444b487e7923221ea360c72b0cad11f6424803508fa000c0f9801704d911f62058849082a298414986c108671cc432b42678866000a110c40b080a08843f383a123d61cc4320840b082e06ac39f8037106e20cc418882708fa1fa436b803b188613cc0f08a851a1a36dc5668a8f04ce179c16c88410fdd1f9e32586410e5a1f9c44388ad0d3a1a4426248ad8c96190442f86570cce1322443c2210e5a221c34888ac910f1054205847d051d1f9e3d6873f18861f9c8f58a608fcf00dc01d84f30c82102c20b81ab106e20cc41888270dae07845428acd151e179c3f382d910811fa6325864108fa258426284c90d421e6e333865688fb21241278656844319042058417035600d4418847d0fd2088448186530caa096c12e825f110e12343cd89d3153609e44fd49d393a62b1c555815f14f51e6e3258641082e4aa405d879b088a13042168002953720dc41a8d750d0a1a0c108844b08aa30346c049fb806a11f43f482211206194c32a888704ba096c3258641082a102c20284c5052649543cd84df18220b224e9cac9160a054c61948878c82102c20b81ab006e20dc41988310076310c24486d113a62a14353888707f1274e01b883310622b345638aab0f661a9c727490388fa1fa411086410816105c0d588310c96240c34a86a1098a00ec62189d303c236345428e4f1c5616ac56349d388fa240c34a8835106619443b2840b006a105414981f30005240e23e803504b622b64248656910f32840ac8c3c9093105420586690cc20a4a3f4c83310621cb434f87d2844311f401a864b0c8218e42ea85d30d421cbc12d87e91092199c110484988fa190431c85d50d42174c39786568fd34904530447d88fa19042058417035600d441a88331062192c31c841523d61cc414487e90fa6194434e86910ec617442628517115a111c001802f01d51fa6205841523d60a243988641082e06ac41b8833106218e42ea85d300060c0c19087e900761b5c0b881e1150a2a3a3f4c64b0c8211e442f84c9086a))) (q (ReplayFast.packedGroup 6 0x6b21f9c247253d0e96175828e86bf1cdc290435587661fb2198c00b0cba296a0cac663087505c60b889e305aa28720b8c2df05a62f420a0c013254104360ea80630bd2065206bc82b0bc61d1c3f7408586c215f43188863027d00b620584110c82191c20b8831106600b4086811702e2014c06b83550aa60cc40a08c8f035a2b340838bf3010a0cb21aac10d01ae05c402988ac8283043406b817100a6045c0168d6b0006002429940d7822e00b44198831106a32a420b864b0c8e190420a840b066203ac51081d506aa29941b0857d01ae2534437813f01ea154c0d6814086ab192c3238117021a20c44198415082e0cc40758a2102e2014c0168835195200dc41386410822052c0878bf300060d6c0848111159a323c2ba87451a261e7c031894b18da2534264893106bd035e41888330c96105420b833101d6288408b803709f60b7c0ea810d0136209c32088611262035c01a92f1003a1a945a384c918da0fcc65a81ed0b4105c60b88331866247240864331822e0014007800d074905c608b802d106620c420a840b066205c40048007051214cc5cd8dbd1a26098470341718c82192c08b817109824c4c0864171821a0cc44198831082e190420a840b18da0d541478b9b108605c4033800910da2b321aac833066220dc20a840b0dae0a24332823111110cc64198831082e192c20a840b01d6288419883f306aa0a3a1f9c831106631b45cd806510850d564188833066231b43258415082e03ac51081d5022e043404d8037106e209c20584050d4a1b5c32c92f105121b44450893718221a4c48c82c310ca2f5c01a9315092a37e46e8829d1c590cc63258415082e03ac08b810d106620dc320840b080a130426480550d26138406088df0586196460883f284cf005c0014163856a09720a0cc8f02062b32086c10d022f20dc41a8455265104364198831082e192c20a810d144203a400d845f06a904360a0810d195e00dc4138331022e058c133805f0d4a00d401e92f0822f148c08681411a4e34cc0168d470a6620cc4188007001a044408b8cc119d22994566801f003a0184602842486630cc439e92a286630504699802d1a8e20cc41886470c8221fc69d4163906620c40a08163165633a42d08d3f00060504674810d106620c420b864b0c82102c19881ab1a462b340a98063194231b423d84c0866320dc419864b0c821054205805700b2059614484c10dad058e0a0810d106620c420b8639082a102c20281cb253a000c674816300ae2b3414489fa828304344198831106a105c3258639082a10140a0845f08aa03a451083a502ca0cc40e58129024e304c3ca8b4319ca032468b844f801a4a72198c10d0282117c22a83a5082e104441888330c9610540748a210c821014595809d013e2f5c63e8331046e0b24160888909be196425f8c6d16220fbe0068a9c866320cc4188b2b0282192c20a841708be03a4510809f18fa11040c6c347026d05960868411082a050422f883110662994325841701d2288422a844f113200745a382370402032441a8ca90afa0d841d280f503aa18e42028347027e304c097886b10de072c4b7894d029a22e443b833107de0f240c68c3d02ca2b32227c833106220d46548a650afa0d84086814108be11541d280f5006e192c20a841701d2288427d82df03aa209c31c84050a22159c962813f192e04c44358871039625bc48c8905126e155c38c86010dba32842e484ea874b00b44198831082e191c320841108160cb40a585330aa62fcc5328d6b020a323a0a0c14106ab00dc4198831188e13dc41a8ca90af21134470891912a204340168837104e104420586830cba0d54196853326162fca1aac835106e1a0c32e8447005a191c3208567113215240038145023e49d40014141906620c4623802d106a32a401b8837082e192c3238641082a006c0748a2103aa0b7c064801f0282299422384450d06159c094812b0ca2194c32e86591656304c2a4835507a6323c1d28d011a2614a468443a5806e20cc41884f7021a192c320863908161014006929d00061db4027804d173613ac2e886dd0fa249341d083a5187904363b3810d02722374227802d106620c441a8ca9106e112c32f84550d0a08444208d471a6600a442788c111b610943a2831d17e5210641b865f106a1a1422a8c110896043409c88331062113c009800311ba192c20a8417108203a451081df080a03244788cdd009a2cac160809d17ad23c6108802d106620c441a8ca9082210146808d130052213c46088db084610942468745108649e45f9410d906620c446e864b082a105c42080e91442299400e8b47044620c4419864b082a105c42080e91442075422780f5106a32a42be8361027e21bc4a6886110e2246449b88dd003e311c0098003006e13ec16f88270c72101422a871b0e32168436e803505922f5c08682a309d6013c67c48dd9082304446e84550ecd237644c85671132333446e867119c9237639a8a60913333540168ce1106620c4323864119b621fe2a48529191d219e34a86652401168602f88331062192c32086a50b421324566806318d9210622f8767906e20d443f444f906620c441a8837082e192c20a844f144203a422f887e889f113c22f844f0012031c1188042889f00b441988310c8e190431c876700be003c0a08c47089e) (q (ReplayFast.packedGroup 6 0x23940f481e5084e24741d185290a4e1acc35a8c370fd64b7449752b58e764abe32e8656a55b05140038044a557124c2118c1311a94aa614d8240a5430514022529984861ad41bb8c20a51311b4265844524f3112c600527581de3f72937c3e3083149a60289263837e02f292ac38d0605490e28480e8a463124c9034327864e07fa914c4fb249948263dd8656a407205c382520186ee090a8fec49923cb032403651d381de3fba8e5c32112dd46be249852b084d372610881e49b03098c24c8c13111a07a26bcc2431aab07a449ac3771269351e42a88a49a7f0afc1054c13a38223a448a824108da1acc14a8c129a77083c106829504223402699c2950481349e2258d1f89961112680c24119f348340f24cf384821acc14a870f0e1132d644888a5196933761a3820e99ab1cec666c347060933168f2846c99830d1c9594cbd91aa245435a4cb991ca23bc8f8883f196b07941208caf84220a541054cab80224a723cdc72d0f35329634b8956992f0edc1474c938596234414a83770489322e18f896e98fb123424c84931e2a2d163358017087d2af613284990d6925be39d839d0605258e904842692af1cb492049558096065c0be494d893211b24a2c00f253924f639d83029277049c0bd4935860e0c0a493c30703d1247e38b891192662442435c59110d50b7616e8b449233016455e48f18de223c2042c1d3010922ce41588b2921b20ac971483b899620ea3f4c1d10fd1020e41580828ebb15dc3ae435590560d52470c82d25d9233e1b5926e8f3b20b43ce419383a2064a0c8c1d10321063e0e8818e901f20a440748119052204206cc1d501b103560ea80d48e2b20bc38a471b905e1c6a0a1c1d3028504fe0e9813e8fd720ac3f547ef90561fba3f6c82b0fd91c5e4178716917f233c45f48b7919e22da43ec8cf10f9230648c88e0910b246444248579182215a42ac90d10a923ce49a88f29177253445d40f392c603ca484c9631211241e4b789069237249c49e4915928a247a429c94510a521364ab884c9227255449d4631923618c2488c9150c61243e48986309197244431848c9921e18c21fdc8cb07f521a646483fa81e721a407941b7839e06da0dcc1cf037106ee0e781ba837b073c0de4ba58d3a2e923b3c8310ecd15d641985748db7004436d477b802e1dea1f9c3b707e5035e1d680d6806b075401a4c7b905e4bc263cc00f197105be0eb816e98e30dac9564c47801e490a622c01324c5310e436923081d7077407540e583ba0392071c1dd01c503a60ee80e8835307640d440e783ba039a0d3c1d9034d06ae0ec81aa8e5320dc3944c37905e46ba0a5c1db029514f6397853c984b1a4c8fe47ff90661ffa412c83110491eae41a87aa8397075c0e548239062208a410c8311041207e418881e8ffb20cc3fe47fb90661fea3fcc8330ff11fde41987f697df01345f7471983ba1c62611c05b24a9231e10c83fb118e225e4a6889698431f743ec4c138e1e132c38448cd87f618c494488cc91870fec1c288bd1185302e1fd88cf119930160df80be93f713a422442cb80a227ea162c2c508020b2a600c49308452ffe4198e571b76391c70d8e511ad21f7c297830b17c92fce49688b192de22c20b1c05302c52af624581730189256e34f8abc91db11c43dc895b11d92fbe34a827d04b52f661a38961856a083a4a4c94913be25825bcc83510622de25e8c037106e20cc5e84961906620c44b04bd198421ec463b4bc5837e000c5dfcb6702f123460df88d0977b001494e4ba5906620c42e687330fa12e6e1cc8b998e6e0d2c1824b958a52109242dc90d10b52de639b92cc957b20cc418873b15792db68e58e0496cf06b40974a0b9c66397c5058e0a882f105c325841501d200140734b4f8e822f124acc92712b10446001811102612d2e2e687d0968720dc4198bbd0d522f02588cb1105360a8c7024b11a64a372257bc26304852b263ef802c957b0e6c3e9402b826200ac05e4ab995724bd46c44ab98b5216946c24aab906e20cc01b8c990f6230b254dc6a700752a662d5847080574c7420b864b082a00aa0d6d31d082e190420581ac951f31ec5df86e718e92a162a5876294c3132c14a870a94b706fc09b41ad821206b2453c8a70f7223044ae402b805603aa50ecba50f622f3a505c83310622f0c5e089fd8f621ebc90e49fb837e03124f0c4cb08e1277e3da87b3005925864a48c730f6231c24a5c48d08dd25264198831183e30943d78c22926320cc01d8c1b0f5e305a482c4931b01240e418802d17961ecc5d448f18dca278404f8ae891bb2d3c3728b4a91731b945e348af90622e0c32584670c82131441b8b6d16fe2d2c373887e913334441328e4690ff344424c8e4690ef2d8c3d88b8e90e3346c24c8e4e90df48e4121486b90d621b637886e9006d21ae41b88c50dca2e9454c87b5115d21966c885ab1cad218e6c883831cad21864ec89fd014626c2427c84f136a028c4ef484f813e02845734843863a47d2420cc5f18ba1aa45b8479f807620dc4198c490dca2db43548c4a80e7337441b8833177a2c5463b809d141601d40398c490d5a2dfa3aec1d102060d740a147518ea21d7432b47678c2e20923b0c343060a0f7c09747198a1e0bcc07446018a0a17bc32745a1905e1c622bac7610bee1fea2abc83306de1d5c3d5453383b2) (ReplayFast.packedGroup 6 0x3c478a894520ad4d4624c84931e2a3e34986c00f239136e627686a50cbe119c00b87d708aa1dec21d8db90bea13f48fc84c4883f0a5427692cd261a19c420f84ec994b14bc8e3441f8cbe107c63e911a93ff1114384844b0cfe4aac12f826503f6003c78c441f8cbe0a544ff852326aa4d44236846f099602842d3844508b6117c20f80130a9e32949a9c0ef2001107e22586a50472000c9a9910520be107c02588d51e3a214c9a053518cbe27fc29188e523aa471c9a8535589264d468828c7d8d2e49624ffc09b052a1a94233935118fa11b423784cb0142111422f845926aa003c4ff53558b4e026c233823900064d4c82f804b13ff0394261851313fd4d4e32f809b0d2e1c24386867f0e421c6440b881903fa07ec1de828f00f6012c0e58860a6a3197c47291d524614d06132806ca4631cec32b8697220a4d04918912aa6831cec18f83030f861daa994c65f0462117c343532588964b862aa844698fb124c63e800f0006012c970530d813636e2966c2230415470e13291e49b7313b400b866b08ce1f5c94c84550c3610ec27e92cd09d5360699288ee9a3f115468f44ed8cda13b2292c465261913b627693290a4a36e46dd8c138ace4b1422384ff26a113b627685250e721a5c99486a51222250c6c0852326a6124c213934d11aa23a48e1846d2616132c2ac88df088a304c14a824506ee1f642fb934108121ffa9a9c9430d2e1ce49578dab1b5a159c9a8c4472616116c2da4d819b02149204cc099000202529a7c7390a3e14742ac85b4a68316d4327856126151d9e3ec87d307ce1d9a994d2f909d94ad63ed87d107761ffa944c2070d1549e61e087fea387164428b8471099611226e9c3690f55360639c92a2928713643c0c45908891496276852525f243642928dd3218a124c34b8db31b6a244486d878104ca3c244a1846d08de132c2c884450892116422d927911aa47046098295048a0ddc0b09049009605fc0be861f1b01304e105867f0e11250e24988e711ca23bc90d91d5107e337414a82bf048a3e1493c84450996109c055852f02b63fac22790488f03124c60988d512864a2424988e511de247441f86b50d66090438782950e0e083c400832f1802109c2258741088e15543c04dd38d2e14943cd8db31b6a1dbc94c84550cba111426584d909ca4bd47848265093211b4472891d0d661c3c3438683044e4ba2693c44b04223032423d1c3111913b633884ec8a63115421d44ed89da149485790b30a6242ac249884708da132c962484791ca475493c8567088d14c62929341215d13b629292b50ce21eb413184930a6222444468b9f23c2470448a8423084e11b4237824304821acc27686030bb60b542d0892d120e05842d7453184c6124c0f481e51a4e229444e8b9f23c22474211842708de1ad4359857301fe176c3a38c370a62211c49b4d2784c6090c0f48377060e349c39c83029a4f098c12082430926446c6e9869726524aac4728d26a69b22949a5cb9f23c2108c693cd2708d94d2698c8e70a68f1ce428f53418cba1ce44094235846a1eaa2dac5b50b82193a95ad3410a4a4ad42b393458ce2446a95ac5670d2e19c495a9100a6871f643ff83fd10494d0613185250892111c26584ff2532116c9a19341114a478423886710b224c2c8805341848609041bb9340a68719c488253418d2e1394274933f0e7219c46e58dcd0c9e16d428d85f70fb14cfe880829b1f514c2e39c85208a4b19b42924cd58a26109a292c525261603c499e8cc1209a35cc6ba933319aa49f41c68418a67b089c99dc33d04194ce60778fe68a0f141c3945337873a255299ac5010e514cce1579331844a082a985c52525f3098c6f0c3471a7537760bc81d91b03067c32749118e5a11f22cdc3470419149e660907c8a4b19c46c0930b25f2360433682631bc2377488284930a4e1494120932911ca11bc2d3905f01de4cc480045258926229444e8b9f23c247c448e84270846149423645278926098c121925d114a22745cf91e123e2247421384230a4b11bc0f286b30a4a149c2768c370b362442998c4931bba0ddc99488e508da11bc2c889551e3a132c14a82cb088a3e5422580a1265b108c036932b90ae236a994c3cb23e2475448e81e903ca108c35983a306ae0b4427b924ca64f112422384cb0896331297cc67125f14c9641f8240a63f114422247d788aa11123eac7d70caa1f5298cc21303c94c5614f8240a61b002c93f52f99b024be4985c66d21654be695a865104c6115422284cb0cda4bdc23688e523e22474359870f1b921a1a5f9cbf305494bde24684990876004478e52f1910a0fea6c0c6711b014a6622a84469b03360494c826525e23c0297ac65d002249fc21d857f0bea193a978c0ef1fc64b8e078844f20814a666c086970ede4b34855849318262354078904124f2111422384cb09b2139423688e511de247441f86b30e1e4b8c94c86530e5a4bb6343868306e64ba62c187aaa5c7368c6d285bd0abe193a966c6972569360639d82630d2e4abc32b865b25c6111407884cb1b02090c92e889d0932124c8f88f15220e415c95f844f1ff1360634b87ad06ee4b346c052e38d2e098c957844b255636041ce92e181e2415a96fd20d04813606181830701e203bc6c0905725b33fe42278f14a59b098c36e8493182611b4955888d11aa))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c015416780fe020436b40b5906e20cc3258641098249dc36b403d8c821eb431c85d5029a082c01b811708ee1a9441a883310621044205809b258207c40b2805f089e4c7419686610ec6145c22489030162059c1fa80b5142a31ec01e803487eb00b401b8835106230ec5658a1f06f2243205ac02d006e20c42b780b507ea0d845168987121b17ac0c98c7b126621e205ac41108160cb439f802d006e20c448680b5134e253c4998c7a920701440bb807d017900ae9d3939b0f5a4e0c32586410c724e8414e89030baa173c962856709d601440df802b25814e9e3d686410c721a342e786ed12054e6e23b92450cda382a8e7c6e727352f368e788a4951f2f3441b883510622a3a9d1c0ef1ad14e663728bcea71b47848e08471169f277c1214477a71a11dc376c6ed0dc600da23bc11708ee4e345a787371c42200c39d8e22969f2d3c1078477106a20c40168bd527321cc470e53998e860bdc5ce4b4fa73211dc08b883510622f5401686470c821cc439e8e1d0a922d3a9ccd3990e664e8c9c653a58cda39629d1c66f274319b46f65399a71a4e649c6873710064e7e3378deca73b2e8c9cdc7b117914e663378df0a5fb045c711528f9ac638fc2958d6a9ac714a42978d62a45b15b42244bb98ada111a435cc0d1b7911de3298833106e195436892fd0da621ac23b8bb904f2097417d9381106e20d420a8411251e117c3414d4d9c86200c7224bb9a5fa21ac3298833106e1954368847709621b4c20a840b05124e5c00148c5882a10442058405245a2e8493248b99c1a200c705486b8c82106c32387310e7a152439d8653106620dc32a86d125fa12c49c6840b080a4e6402c805500b611ec0d583a110d625247228e0d1cb63534294829f177121ae41b886d10d622e446253998e7a18e439d8653106620dc32a86d109621b4c32084150816122c00185d3272a0a249cbc1ed27014e561cc825ca5fb106c41b88330ca6195436986d10c961904260808b25f94e4e11b93809adf35c44018d6ea72311dc001538f99ba378a9c6c73719ba4e0c72a86711bc54e2e2208682a71304b40614ba1853e0a7469548dd906e20c446e4971926625c20bac833178220c45e1840b080a1ec43d78ba117760e840ba8002979b21b441b883510622f343728bd4a70f1b945d94b83906e20cc24684950dae0a146884b538fa2395a0b2c8371066192c32084150816059246ecb7f11ba2d4a5bfc86d106e20c45bf86e717054e16349804f0962121a612c66318494e0e41b88310d1e1c1a124c83710661b5c20a84050d26237c2438249058d4e0632c8888a6ff00ec3d7846ea6fb1c0c412537b85ca039c5de80e8a6f3000407380e505de01120d3c1a703560efc09153778bda17529b5c73b26d54dd61e1828ea6e70b9c3945371961e0544559536f858a0b1c171820ca6d30fa40e553578b0e15fc22152f788961a1a937c0c5017e496e17280ea9eb723a42364e1990ae23ba687c12f0b0a052a3bdc0f101de3d6a2e0c66d083f13b42e08017001e4d5c20f86711a1e1dea6dcc2230b35343e249934d1a1e09949374d0f9a1e3444609477b9c36386460945c18ce217049ab841f09da1a94233877b25ee36e49a6925b048917069b784ed083e4d5c3388db925ee1704132934d24df090492dc295259a49ba2e0c3770cbe1ce432b84670b82197c39c80030092343c6888f1d06060c441828223259a4da492d45c1a58a46f42b385c1088e1164275536f89da4d5c20f86a508ce1dea9b6c46f02b201ba937cddf1bc6304a6dcc65f1c36441411181fb24de07f23bdc65f0fae4a6422a861b0ef610ec29b8db8a5ef197c246849325ee088c60881fb03fa14c493752f78926441422a92f6a6d70c741815279860649f43b3936524f218cc412536985c207ea9b3c5cb2379496e92a925aa6af107c39c84ed0d2e4d1632f8656a677087c99d4d8980a205f2293c1cb025d107e276841f0a4e4d5c6c49344a5eb0ef417084189b13197c11193671c7a38ec352846704724bd46c4916aa6cf097c13281fb001e3d1297ad2cd044608341f1865f002e4bd40fd82e1058d4d963ed87d30be249e29b1c26504813626249934d048134266848d070831361e6c48d87083148c626988f70b41149e20f93570ce213b49b1800f002648c41328526a46303bc774452789da48c4120936101e2149c8825363a4624d8c111910509264d3407780f10482400482f8265089e3c729b1d2310cbe22240fd81fd04be0904937936189264d32937c3bd1c324414966820d05c249ba918c6a5246149be1b1926ea6bf14a43a6535d8a52400a9adc49909263c529acc3e30609495639d831724a94d5e27693558cbe31f29a8c2ed0e514bd632f80170fae4a6422a84db09ce1dec21d92f50bea1312955c501088948c632f8467002e1f5c94c84550c361dec21d85f51b7313f426291f909d533ce18f8300992703bc80e49ff91ca47548e3441f852a13b420f92cd0ce213b432f8db91926446c8808f910d2e13a44ff4c939b7213b4338935119e611b423784cb0b22169c91880ef192640047ca905f00a24852649d35101de1114225865f0d2e1c2433f92ab00264d347af8c931fa14aae0fd825f255548c67c682cb20ad33ce9a8865f11ca475467991c70a4648c2679c8ef107e239448e91051f1a1a5c2748cf304ca) (ReplayFast.packedGroup 6 0x384c2968d5a93cf190431c85170b9d261e98881cb068e48624a5c7d30fa20e742e848f18d1e195a462cd8108d922e639e8304916700ac41b8831082a101416182c10d1e13a4382486b91723812433c69502e11e560158295106e20cc120824504be277c4a586d6807b3094349862f007a386c337866d1b9a14669418e2082cb05946dd4249a592108a01ec837106a00f422592f2807b1a4c41b8833007a1964124869324b109263498833106e1b44258825f005618bc20a840504920b1c02a84e10cae11142248519091509263498833106e1b44258802b0c5e092443386570f2a138422284491846146628c88c48f2b12343ca8dbb0846236c90992ba8c5f20dc418862e8f2b20dc41a8415080a1b7433682c90d06123441a883111120844103883b0d1a1e542aa84411846164421188db11ae484c47e81e5094236d241dcc0d1b8109266128693005620dc41a8833082a10144598e1d0492137c27082c710ce196444486d10da61a0c108848d04be112c435424991661a4c46f8c251c3a00ac41b8833082a101441d82c70492219c24684451b7a112c21188db2426196444486d30422097c0f2483b907622cc34988df1ca24e1401588f1056a25263378de891e3111402a848b0b22237c72887ad052a10542028e0705864a0c72c8803114e0e0c6ca85c91189229e453824491c3256445148c58c96190431c841500aa122c2e992c1037e243405f483b907622ce398869310cb198432b483b906a20c472d883b1cb21ccc3c88ba523be0d246f4483b8d2620dc418866d1ca218be26f87048b3f19b470d41658cda3702015c02b0d2605922bcc523254511de47f8b9f08ed1286294851488ef14a421283f5a64a1452015c47700560f4634a927086b71a5413e804d04b100ae015869102cb11dc938402b82ca00ac23b866d248a397a16ec66f182237c20b2c02b08ee4e0c41988311c0a395c34887d306ee05946dd81718cca195a0b2c35b02ca097c0b3ccf90485059641b8833007b1964369402b822e4e0c0158e2d1c0a386c01e84cb02ca059c6dd817106b60f4412f82dd089e35a21e8c1e511224e34446435b84224e0216ec83710661b5c246846d11ca475421385230a5e4c147284171a70600ac01e8e2d1c0a1eb423b88351062102c202886310ca0e841e88c2f18661dc472a878f08824c020b3c64b270618e401e84eb261a059632593830c7200f427584cb022e00ac70d8e051c5a1eb423b88371066190468884c102ca125436b825f24ba0ddc431805101031284001403d99ba00f408b93830056386c716841508222c446a18081170605948f79392810300ac9c1803d1622350c3d686410c72020416585d48103045c01593831c0a00f45888d4301021eb4205840502ce0e8402883f5142a000a0b3c4490f5a11dc9c18931060a261c43140818c96190426091ed0092059c001403da70600ac716803d099602042d292c6810300f41ad84cb10621eb4320863917964b142e7403d90620d6c41a8bd5005a00dc9c1802b1c5a381465b87ad022e11dc35288371066209c32586410c7210542088bc309d605c45e584710baa173c47792c1107e0204120824513c6097c1d8837706fe13ec36b8c7905ba130459b8303000a00f411b41718c964e0c31c883106b62f0c275883517aa00dc0158e2d1c0a32dc3d6811708ee1a9441b88270b2221944ef859f0b4a165c1228e3d114a148496091e1088202042368bab02e213cc2bc891e86b74e0c0158e2d1c0a20d4419835b13fa2f4c31785a51c7a1a343b88e548c5f20cc9c1802b1c5a38141ad89fd0c721eb43208bc90b9e1a34317435ba70638b423b86a5248a20ec1ad862fa706395441a88330c5d20ee72a883510661ebc317c77117a50d6e3d8883b048a123491c4175a3c211ba015c62f06b600ac66e88c4805700ac32593830c7218bc1ad84eb116602d440187ad106e20cc32081750dca2f3c3d78bc70b9e05cc34688f11a9505d632593830c7218bc1ad84eb0056200c3d6811708ee05d45058a1523620d241fa48b390061eb4320863911662384372894914161a342e748e1906e20cc50e48b390da1b9c5e8462f80561eb441b8833081610141d083d10bce277c3d78c350dce2e9a2f3c83315561b9c8e78ba2894307cc181435b822e014400192630103192c20a85e680571eb408b93830c961054205840500560e84040835b258212842f3c16702ca00240754167906e20cc0b344a18f5a1014205802b07424e0c040926906b7192c31c80d789d64b1205ac64b082a039c20b929c81031eb4202840b00560e8405a82f50c8218e42e7802d006e045c3528837106a20cc418864711c2026c0288003142a017c227854b02d61284040808902e2035c38d8c7b0c5e284c4f38a1f134e041c1ad88b281af24dc497803925ba00d450980d713cd128602f802d006e1a9441b883310621b5c01d807f0bce13cc0b8871b126e00e447a803509424a3c5094a15906e20cc3258641098205949cb86d6930f0144001864b082a11149c483f5121b00bc07548e1a7061a94325863909d61124547802d006e20c44138347025604b44628a4b15da2f2c5ce8bc303a615f430785df11c213bc481d2dd119502d63d68405081600ac1d0811708ee083c18083f5016a4e021fac4150822012c001800f000a4e4a015c477060a)) (q (ReplayFast.packedGroup 6 0x192c31c844509d6014c5658259056a2d4c5d9866f1b992ece32d89490c960444320802b0cba12fc249803b0dbe2d2a5a9c65f0ee6192c08886410056197425f865b042220cc3238e511b76386c6f18493169619c48dc8be1184a1a343a085290a923152565c65f0ee611142658c910cba196c10886530ca220cc41884150822097c5bc8237159639446dd8e1b03ca124c448888d23c2245423586b50b221f7c5a94b798056102c20a8293000a1db2565c64b02221904015865d097e196c1088acb17662de470e4bb38cbe19746eb86ed0822102c20a84052502079444689150c960444320802b097e48ac5d9894b0dbe1ac24a5c7df18ea252c7114dd78c960444320802b0cba12fc5bcc49317652d2e32581110c8200ac32e84bf0cbe196c41b88330822102c5bc8c65169648141964bb3807620dc37686df17653246329802b23de391a637c66f1bb51d063a187411499316601d88370dbe2dca624c02b1b6e20d44198b371a1a079424a889116ee2dd45cf8741084d2f8641a883318d21aa45ba4b79906e20d44198c6518c61d0c5f04a9b888a13ac565805304b128760158e4b04c6381a3b9ca1d189200b436f8c491536194c41b8835106620c463b87730f1e11043454773906620dc6248a9b18ee2de441b883318b2319432e8833106a20dc651802d02222edc34587730882324262cc1110056192c320842a98932a6c5bc865f143a0444329802b106e20d432586410cba12fc8d9865b0d16117c905803718de31d46318b3f1892110462c87731b82396467287df0426397c6eb8ded23e6382a63ac1110cda2eda637c837106a20c432386410f1e1a34220854918ea312463784930e823872905c6a70c960444320802b097e1b7c01d51b396f204448d9894b191a38d28d9ca1d022246ca8f9cacb0415375e32886530dda167a54dc65d0c960444320802b097e2de450e91f31536375a487d287121d47ce375802c95371b9454d4dd78dd600da646c7df0cb638ba218c837106600b43728b92885712fc21a842b086249fa5bcd1f31439252e32881110d1a252a5a5c837106a318c3a08c50943b194c92286530cba20dc41a864b0222190401584bf1c5a391c70d84930076196c728865f0ca220cc4188415081639548dc87711bc631a4631820b0fbe1aa472b8b750fa6091c14541118ca218bc5bc8dd71696395c0158e47022220d441986470c82287472a865d0cb6386c2a48e510a521f7c016877119192d2e328862f16f2375c5a5920aa513123404c52198e8620e28fdce4d04c637026ebc1110ca22de43178e3c96f304448f98b7923f6375c3ef92c89baf2de43d6811123f600b46eb8d4ca3f72de490c91f30cb6197c8fd87df1b7a098c1348e071a26016c07793031ad547ee320865b0c8e044432e854916f2194c41b8835106620c401688030cde1bb436f86eb179e322463b91fb0f1e1e44980928f08824a22980c52925063732979c02d106e20cc9cc8bc0a593196c71f52c7832e04926ebc111106a20c432987910cde375a90cca1d24314aee48a86b2a51f196c6f4521996f247cc08887ad243249a46a68803106e20cc32386410cb639643ef865d1c42152429486df191149a601b86a7005948663368e432432196c72c52198fbe1ad44918b9f0cba481c7104b7996f248645a5866d1cbd48665bc8111243248e63368e42a43319b40788d9ca3e700ac32991efa48a47b63368e4c9697194c328883310622d2a8e7c239029a20c43208639081610143d685a90706174c1d08c330dbe2aaa8dac02b0c821054205800d001e105c0d4828b013146c61318c0c9b031ebc5824d6380b6096a6a5c23900562d3c1c18d8d04c635d2564ce0d10d62b247034cf580b60972088d2c50ace044221bc6ab0d52306a088c6530a4214742408003086e196c32985210902172428e86470c8218e42028553022213840e54c7989921222620c68d1c7122be015864b0c821054205828f098a22bc5a18c411a220a7c67e4c41893209943cf8e04987f1054205802b051e133c7028899139202845a44c259caa1a3471e4bd5906e20cc61f86a918812f4614a870697871ab4120494b8e7620cc41886410c72252a5d5c0ef24cd2e9613b800f03f52c465888d42973b03c46608d8c97071ccc9224b4f80561054208840b080a393c6e182631c192cde8f98b371b52099467a4b3784c609a467e4acb8c9618e462682b509d52a3e320840b009201440d54a619cbe49cc7054a4b9c6a124c7114a2d8326287e4598872920b24146c248b3a5de06e2450c30f0c611e565a788371062090453084708b3f20cc41887d10fa616441bb921c805700ac22593008057045c01541658616079a01ec261257d00ae0b2848d106a20dc32c86850056287c4598207182220cc418803d1bea36b469d825f0da6195434787910b3d00f641a88370cb21a1401588b3040e3044108803d106620c4450825f0da6195434786910f22108c46a91c111d2292c8da87951459292e72f866d1cad228601582950dae488412046d7981a36a20b2c835106e1964342802b143e22cc1038c11042220cc41886d70da2228412f86550f220594516ce0b0cda38120b2c02b052a090444e91f103ca05922cfc59f1c41287e01e88371066192c32086950cb21b4c368827d098128763299244942b4a3c70e8a0b9ac6) (q (ReplayFast.packedGroup 6 0x4440e986711ba103e60e986510e82044407c842b1a6e4c446e8839d23bd10ae015811103a638ac07c842b1bf220c432888370e821c1c20a840501360b0432f92f91b6103e632e811103a6194441b88310e821c1407c84e91a6d03e60e981111c22192c320802b097e38ac328883710621d04383809b08d6126c68280f90b3e194441b88310e821c1c12984170005167e1238a9b001a212a07cc11103a638440158e2b08d6126c682926901360ddc328883710621d043838295106a105420584051bf20e84160844f00964a0c1228d5f00062edc44e931d001e47c41458db10ee2098c0f480f9148511ae04d81d30222192c320802b097e38ac71a8651106e20c43a08707106a20cc20a8405007611ac16092831c661dc46468c6888d704440e987410ca220dc4188707048e192c31c8641005612fc71a8e2b0ca60e642ea884123762ae2215c239073e261a0e9c46b03a6003c2cf41d38ca220dc41887410e0e074c15d859f082e11ac006842b0ca6212c36b8302909719042058247073206a404c46d7882211ac2cf800d0816196c19646798baa147a2cfc46b153a074a215c1d30c960444320802b097e10d454e846a83a70444015864b0c8210ac33c8651106220dc3a087050996194c38382950b3e11ac36e88351066197c5ab88c508da00ec5a788ef13fa20fc6328c69048a0b641bc837f14061b5c002931d1096296450281d306c248a25abc65f0cf2194441888370e821c1426586530e0e0a542cf846b02221054208840b080a2d5c6e18b4f1496090433380111956229444e8e5b0dae36848f091f108e24afc2d38d71248e39125abc65b1062194441b87410e0a132c38382950cf22f5432f846b005620cc32386410822102c32e8b571c2e392c6c6844f093a154c6b2832d0a5e2f944fe8be696af20c432888370e821c142658707052a19e45ea840b082a00ac145846b022220cc208849324d224146d68e1d13fa113c1318d5b065a0c2c5ab4bd58b560e0c90e4b3fa53a3632525c02b1496393a52bcbe118c5280e1bb89df18b11b5e08886410c724a742ea467988d619e40078d748cf311ac6488cab1bea192c0888641005612fc6208e010ca220dc41887410e0e1c146ba8005263a212c66886d71c1a1aa452b8a03003e00745ea8679167d38364188651106e1d0438287071096192c0888641005612fc4198a59140a007c00e8bd50cf22d0236bccd108161054015828b139228fc00f801d0dad35666fa8411081610542028d590056380441b88330c8e19046fe854b0a562dbc628cc550d5231426bac46b253a3246620802b0222192c3208639081610144c38d7d1c1a17541d085ab08563166419803b18be1ec44984c41805638042358111106e20cc3208639082a102c202848d092649a46fa866b0cce00441458e07188238343ef8cab0baa0e846be85ab19321aac43b4c418ca6194441988310fa21f4c4c3804b02da025a235c651106220dc3a087050996194c383829508d6167c41987d3073a261e41888330ca2194c3e887410222190431c84150822102c20291df0ba2256c4c3926488d7197c62086410c72044423585d5081606ac015864b098a194441b88310e821c1c20a8411080a0a4c64888411aea370c6d08d1b18b209a415d8a890396375e0a98ad69aeb00ac2058415052600ec41985ab0f5e35d45bb826919e1210641b883310813246015840b082a0a4c62086410c72044423585d50356192c2628651106e20c43a087071a1a363472785ab16e22abc59b80610576039c500446b88d6310632e877288d700ac20584150cbe0a4c088864b0c8213144188651106e1d0438284cb106a20cc2088405192211ac7278dc31a3609a42368b7716ea4864472446b822200ac3258641098a00ec328883710621d0438382950e0a132c32e8dd70fbe1ebc4fe8e171c0211ac62688e51bb6475433884271c9a14a46204dd7822200ac3258641098a102c20a82930ca220cc5bb8b371a27015c1cc825a9923197c01588310ca220dc3a087050996197432d8e4b1b7a3874689826908da23948f891d503ca108c225930898eb24744724c598ca220dc41887410e0e0a5438284cb0056393c7068d1b176709944624773882a104420584050ee6126467f84930ee700ac70b84951a191d063a086790ee52de6131849318192d9e1a3812e9537013404947418ee6044420a84110e8238b454d81ef16f208dc565c66d250638ca54dcacb02221d0471686510c9618e454d81110cde3742565c65f02221d045658df89697192c31c8415080a13ac16388dc959700ac08887411c5636c41318e2d0ee608440f2888d23821bb4120494b893634123a0c77304220444015864b0c82197432d865f097e3244565894b08161054015828b106a20cc7288dbb1c363814249826316ee1d045ba494b8cbe2b2c648865b0ee608444a58493088a132c5a58dbd143a07942368b53a3c222425a5c4930cbe102c20a802b0516192c08886410cba12fc62c864b022218e427586410056197425f803b0cbe102c20a828b0ee6101459b804916961b9c354922f058602ec059820701322d9c049494b8cbe102c20a802b15960a2c648864b0222190432e84bf0cb6104420292811bea098c62c92690822102c20a84052502098c70e88371066252c36f8b929597324432e81110ca2) (ReplayFast.packedGroup 6 0x112c3428211022e1eb404386410c72173c397868d093220ec71047958efa192c320802b022e12fc134872f0cf11df628c864b0c8200ac08b84bf106e021c41985a50f2a1a34498877c8f2b146432586410056045c25f883710662edc3bec03b0f5e1b7c632472f8a32192c320802b022e12fc07c8837106a1a0c225868504221eb431c85d50b9e015c3468003176e388468b800d0076108c6b788db2426079c0b283070a7a396233cc25f106e20cc8db88408a33192c320802b022e12fc07c8837106a1a0c22586850422117c3d680870c721054208867911b208dc3be851909261cbc6268dbb184a303428885a504be173c420472f810e19e428c84930efa236432586410056045c25f87ad106618e420a840b05161cbc5bb879504c61d0434685cf130e36d23cac5190e5e021c33c84930efa192c320802b022e12fc3d688330c72382c34685cf130e37f228cc77d106a20dc07c8685082a1a0c22f841111b208dc08b85188efb20d441b80f90d0a1054341845f0822236411b86790422045c043877d1c3636b46268df504c607944468cb923821e523bec8350cf2192c320802b022e12fc0438833092600ec3be864b0c8200ac08b84bf010e19e4249803b106a20dc07c8685082a1a0c22f841111b208dc22582110e5e31346dd8c0d0d521dc4631472f91b220d441b80f90d0a1054341845f082208dc043867909261f7c50e864b0c8200ac08b84bf00761ebc22587ad106618e4205828b1082173c39787630a46279c210844911aa132c7ad4a1d81f220dc41a868308961a141088dbd1ca230346268a1c91b319e460891eb11b2290c55587df0ce237a2555c64b0c8200ac08b84bf010e124c01d883510661df2521c1170ce2373246cd1eb182219e432586410056045c25f80f9106e20d4341845f0d0a1eb404388330c8e18e446c8e211c3a1a343ef85cf0a92384c2d28c5f1932327464286ab0e8a2e3c6388be891b3021c08b80f9106e20d434186850422112c3258641005612fc33c91eb0926236432586410056045c25f80f9106e20d4341845f0f5a021c419863919ca338434687df0b9e336c4c3c5a518bd23662498c0111a6235442688e90052009c9bf8837106a20cc6328c6906c215f427d82df0f3a1684499894e8cf300ac723867911b2252e8f588df83be021c0158e390b4a19043d686390b9e045c70b864b097e20dc41988310c8e392c2a48529189e321c6428c81092a123c3b987b10106003c6138b8504ee212a46cc087005638e42d286410f5a18e42e781171c2e03e441b88350d0a084441986471b6e236444881e7060e307472585490a5232143a18c8291b3021c0158835106e03e434181171c2e16942258833173e478423b842508e2392c29184cb0ec6195446f46798056045c70b80f9106e20d43418e4708961a14108808710661a3472689870ce2376c6088db712960c1c0f38891173e108c21287730a46236420887ad0c8218e4205832d0e7a113c33c494b88161054015868d1c9a19c46ed8c110516021c08b80f9106e20d470b864b0c8212fc34282110a7a392c62481170a7a102c20a802b0d1a39343388ddb18220a2c41a88311486252c5ac877116a914f607c853d04d9252e0158db7010e045c07c8837106a1a0c7008e1708961a1410887ad0c8218e47258a4303ce22445cf84250a5e3594006844f1096252c2ea8d4b0b562f6a521c02b0f5a12740068a03909627f639e8302930f00ac3468e4d189a19c46ed494b80562cfa498c02b1c72124c709484b8816101494e83a08efb1dc4634476d852a23123a0c02b23f5167e11c8ba1162116760158e4d04ca345a235c83f0485021e2358e2d1596021a235c087005638ac07c8837106a20cc4188c4d1bf211ac10587070e16084432a86971c6a1a0c6088117089611046d88e110f1e098c7198c0d03ca49a444691c104861dc43be87b1192911ae0438c4d08d637e22cac0f90e66204a235c02b1c56021c07c8837106a1a1460882071b62074e1318d3a810f3744043866f0ce238b471984e90ada300a0d6c0511809021e0d68e351ba234dc0438df90536105420282c1005638ac07c88371062192c31c81d30e0e38b427592f30fbe10cc71741d3835a021c6e8802b082a101416088371062195435181d30e1510ae41b8833006e2f3c3d78bc683a703e441b8835106219c4719938b0f1d06b66e888331062477c1ce873b0fa61a5c3378e2c81af20d44188bf8810f374407c864b0c72021c39e86570d36035a043c95b1c6a00ac7158837106a20cc41386410c72102c2e78e2708d6074c02b817d000606b4215859f0b2a277c2ce893124d21ebc61a8c3914a610dc279808516ca03d404385328b3f10ac0158e2b10662aac62c92690d5621dc913808712963842215c02b0c96190404484c483a711ac320895b0c72173c71a802b1c5620cc20281cb1b0a2ae40e9859f0dae1f7c2158e2e8daf30c40a88ac48b3f190420581ab07de06a2235ce27073203c46c2442b81f21cc432b92450d3646e20e9c02b1c5620dc419864b0c822c7459086a70fbe1aa45858e2f15b6131404591eb0ed9044602b817e81f3074c088865301f2491471940f98222074c3a0842b189a37e441888330ca2194c07c87d31c6a00ac7158835082a102c32d865f1c5e36c414587df04c600b43b88b968857)))) (q (q (ReplayFast.packedGroup 6 0x14ec006873907f114ee2178073073e02d439c853b002616540f8853d07f1165607c88888a7701cc1cf80b5130e00ac59b8073073e02d44c38415081600ac1478087085e1dcc05d883716e603e439c88130a221df436f883a885f01cc1cf80b50e72005442483f98ace10ba1cfc02b0c961904262824d802212fa05ac073010e03e441a88330c8e190431c80b500220034007854b049a17441cf83f9242e191c320854b142a38fc6ca85a7189d0fe632386410a9620d4419841108161cfc505832d18aa165c629439f849a01cc05a80110176021c48280f11261093603980b500220034007851912dd02d603980f9005620dc41a8415081602d414981ed0d0902d603980b5017609341cf826512b60fe221bc837106a295a1fcc02b166e005c0098d58873f256c05d883516ea1df45c186ab01761df4043883710621cbc2e08e5525961a5c38384cb0ed9093603980b501761df40438837082a104420584051a12093467e839f0e5e170468885951a2d0e7e20284150822102c684802b106e20cc3238641166e005c0098cff19da152c2958c50849b01cc00080bb010e03e4939869f04b60e7c3e6853b19e102d604381170ee501ce1268a030176021c07c802b0c8218e420a84110816101400180730092014414780b509320fe43b9887b087e10dc2e88d090a77169c33c44378c8e10442b392c50a7602dc0a58130816b03e4126800300e6014439d865710961054205802b00920a3c54780bb14061df40438837016a4b148de80b70f9e10dc6788d911afa099439740b5849a000c03980510e7649144258415081600ac024828f0176280c3be8087106e190431c85d10cf246fc356872f04ca02d2397c77516e51ab66fe85a71af901ce42580728d571dc470540b5810e02ec67e85c11a2d01ce001824d140602ec3258639082a101427582c7016a477c039938f0efa1b9c3728bad0d4e4bca05ac415080a0b1c05d80870056102c94e80b5051e22bc24c8b5110fe33f414f8ce880e71054202824d058e280c015840b23be1aac145938f00ba101431c8415058e192c27580bb0efa1bac03988408d571904325863909d64b142e884490ada093405d8a03010e19e439785a71141093605d8a030efa20dc41988310c96190431c89870006014c02b85d10faa09341298679252e46fc275879511ba1e7c35686ab18ed280e32586410056045c25f49e78c220f6495247758dca1b9c46245538176020c68d82691b89046e3258641005612fc05d808301f210542058c6723d61cc4136865702361a344f3895b0a320a2c0d48a03148610dc3e782f50cf223642a987750e8229822a9c8371066154a521c087017628762498bb709da37d2501c087017635f42768d9c93cf020c3b88e5e823703e441a88330c8e19043b187650236152a2a9cbfd0d522fea217c6470c82111c28e842f0aa5261e07c873924e5252e399927291bf2abc5858151182d22be20a840b00560a3c05d864b0c72101427582c7115e33a46a18b4b04ca34ba457c02b0c96190426280bb010e30fc4574437906e20cc46f894b086e30624a5c83710664dc43548b0d02a22ac246fcb5f1512054456b48d99bae2a22450c0870176390c2e08dfc90f3299c56d815915a9212e07c8c7c8a2f145c2e84841982234aa3cac86d16a21e5241dc0870176309420f8e048f2b20dc43693868e5f105420282c70c9618e427580bb010e348c6be8d91099e0a7c5a188dc8bcf027c04e88c48b9719042058015002214ca28cc0f9106a20cc32386410822102c196872d0a322a122cbc74317bd15be0c98035108a21e205dc02b0106393c05d8e390ade00ac6ed91df26ce4ada2b7c0f9010600ac72780bb1c721ce4409834723a1146641988310b960e743ea40bb8056020c7278b9d0056376c05d86711c9902ee041802b1706393a041c087005620dc32586410c721eb408b84bf0a3202ec041803b1006393434685cf107638e2041c02b017614643d686410c72020c2b785ce8107021c01580bb0a32020c2d28e390adf1a348f64083805602ec28c80830cda073e9418e4c8107021c08b8773005602ec70b848f092a146407c8837106a1a0c22f86850f5a20c420a8411046e077c00781cf1c9a200c01b802d010647ac5c888df04ee31c450141cf81761a344a540bb8a321b7432586410056045c25f80f9106e20d4341845f082a104434287ad010e18e4202877d10061cbc11b80bb176e1dcc346800f0b9e24c42d2867904ee0b0c42585e681771cbc28c864b0c8200ac08b84bf0efa200c3d6863901761e542e7868d273d02ee39785190c9619040158117097e1df440588090dba03e441b88350d06021c4198827082a10142cb85ab0f5e319463486e70e221b945da8c4b059202ec220809b161e316c0e781bb0ade22823cac77d0dba20dc20a840518ba1e5437382c317611cbe28c864b0c8200ac08b84bf0efa200c41b87ad010e18e4608872f1b8236b434684930b9e36d441dc5a50dbe31723bed26900751cbe608864b0c8200ac08b84bf01f220dc41a868308961a1410887ad0c721054205877d0e5e0a2c33c85cf0d1a2edc71091b11c1519e641b88330cf22dc45c786a717191cbe3be8c110a32192c320802b022e12fc397879525062eda3cac8370076210462c8c5d048e1b9c5d8472f8f2a03e441b88350d06) (q (ReplayFast.packedGroup 6 0x152450a832d17fe0b643ef802d17ca200c6b7830b1b810b6671f80ef1ad508fe6a68e3c839f1b5c590403b82a62aa201bc07300b6000c01580d71c8e02d401b8803039d00de15a8417073e091c01b811700563434039805b019e1954418864b0c8218e42648489007608fc2e9816d10e900de0168037047200ac41886470c82017c008800d1c2e359411f8e390a9614ac5c58a1305b20ec41359285125e31ea1cfc07300b6033c32a802b1062191c32086390822102c6b192271c2e08fc71c826d09120e7c00785d3089e35942a587310a560cb424e8be6873f00ac20a840b18220a4a136c02b244e192c320808b099108fe01580d71c8e033c39a91ec819f01cc07c822100e603e406786990cad033e015823f019e0a5466e9292819f00ac11f8e47019e0ddc182834718dd033e015823f1c8e02d4700826d2506393440188a70b2203e40398657082a10141a38305041e033c163805917890b765d38ba90f5e2e8a136c02b18de391a11fc0b500e603e441a8833073e195c34c8e0507f208fc3ef8e510eca47ac18382dd1b76211c0f4423f87f20e7c03980f90cae1a64702802b082a102c215828b05ba09b42468475047d09b6039883316ca033c02c80b504da12142c887b708d62572136c833106e2e4c5bb84f3029a20d45cb802d00e61a6465b8467104e191c320826d0c0a177421784ab0022003498e8e1b1ad229142be88c9120e16b4288852b0a962e22255c8330c961054688849b1c36172c0058a8d01d6018c4e8442f8c5a01ca215c3f9073e01cc07c86570d3238140158415081610ac635828e885701cc34c91eb1ca203e4015842f091a11d411f8899001e12ac0ff8e1b060e0c746b4852f0e9a109c1ebcb9f127d08fe0168837106a20cc5cb8b930d6a2e0449284ef107e08fc3b883d705aa10ac306442fa3d6394407c802b106610bc688889916ee090c24d889d1c36244c00b843f03fe148c23cc3070e9910be635807287f30e7c03980f90cae1a6470280b5005620dc41a841508160ddc18183f9085e10de969828a885f0ddc03980f90cae1a644318059016a277c015842f05ba023444c442f805a0c0c03980f90cae1a6405a88330c8e190443b84790b9238f421791eb063a39442a68d690a5a2e22217c30700e603e432b86990822102c6dd842f1ca20cb421b847f8e9a4af44a0443781f2148c29492db1c3510be03980f90cae1a6463393a287f3277c0398699005620c420a840b0fbe1ec472880370efa47ac1fc442b92e216821cfc0f90cae02d4217842b0fbe1ebc01b86a900e61df423a9269086e11fc07c883510664a0c9d287630eca148c183839e88ff1b7401584150816101416188dd051647ac4a4443781f220dc41a88331c0e1d8c3b286830a460c1c22584291bea4b548f58da8885700b436e88371066105420286ed08560b0c36f8bce88571bb405a842f13be164436e8431016a01cc41b8833082a10142158c35058e033c02a92c1037e0d1c5df44318dbe00b2217c6dd00e603e441b8833082a101432b851908624a0c161842f23d610dc29d847f17921b9c64c453b98864bca21bc0b50fbe2522217c6dd082a10142189283058603e432b842f0056102c145826d11ba098c3378da4886302d407c86570a32200c217802b106a20cc20a840b086e3704145874104da2dfc21887df0f62396411f8765113a0c1c41c4431906610c45c04437816a146440186dd00e620dc4198415080a47ac72c87df0a76326423f8c43086e4bca29dc6dd00e620cc20a84050dce1b9460882c3178211fc5e445198dba01cc0158831082a102c2028037005a1df4354847508f231cc5c8886d05162f2c21bcc11058510be07c80730cae1b740158831082a102c9228ac910d647ac01b802d0efa0fe614586a908f22e421cfc0f9106e20d4337866d1bda1a143418117182208442258e211b821d0462b42dd80e61a8434c8b6c84db01cc23a847f0cf1046e5038424816b03e441b88350d0a03e441b883501ae1a0c22f8e5705ba10542088211016a08da06bc0730d3218ba05ac0b50056393c07c8837106a20cc34181171822112c7118dc5169e0794606889109362e7c68d842501ae148c9838e5a81af01cc02781171c4614bc9818d708177138424540b580e61a843178e5701f2195c33687371cbd021e2b380838e7a1482039c0730106021c08b8a4a810f01cc04181171c460fe405a808300e637c405d808701f220dc41a8831082a1044342868308be084411b8c0111a6225416e86711cae397c06b9245065e19545e88204816b0fe40398083022e388c05a8c1102362d3c54e8552823701cc04180f9106e20d43428c11042230346e240b580e6020c97e808700e6020c05a80f9106e20d420a84110816101408d8dc3002635c413684cb08da23948ea839f084509b60418073258a03bc722411b80e6020c1368d1b016a02ec13483f902363032136c0b500e6020c07c8011001a003c7118d711b8a046c1fc842311b6484c0b281e71cb60c1c13643f981f220dc41a839f88961a0a08dc0f9106e20d495c40b580e6020c043802b149600444384073810e02ec039839f016a1a344c3842f0a76003c50e8073073e02d44c3840b082a00ac29d800f0516003421780bb0efa03e4320843707f209b428c811b035246d404c80b125890fe6039839f016a) (ReplayFast.packedGroup 6 0x12644374b818a4604925bfc3990d551896312882096eb0c7c398876a96e700244554b6d86060d8c18246ad8d3a4ad22cec3db03fe1ab45f143f989fa1ce41fc87392616167428f4b678e6a16fc2b2807326ae14725b2c69909152d6600291c896af0cec18a82fe96ab115432e868696a3088c3434b4f83ba0764204864d0c86104c25f8b4b81322cfc1454b4384d2079259fc1dd03b2003c0484b37902a1c12588c7290d152c3e3268643255e195c32c84c8959707740eb80be959307740eb8ab989c202fa558c7df0a5e0c2c3a64aab84263032443c1d703b6221a54dc7a10ec9287e50f8190951f22d49974a8785ea04ba542c67119c5298e0768cc694c31cc41804a4b9496081252bc523060e0482525c32f025d1f263e48822948b1cec1c687d29143140c4504a4386d60d8c1064a1d801e0a140ff4a15863a050228bc5ed0c26145a505c051037e2344299c1770be614ca503c45f08891d3e34286870b160dbc3a787370f550a4618083b506090a3614684070521280e24a932c8c330b7c27d85a08ac70f7c0e585630c3214824efc655138f083c1068301060a0f74171836b063600da4cbc5870afe111a4c3c28304fe00da4b8c3e70c3a1e34412495d80aa1384243470b88921c24385869708e9256e34c84e3090d0d361a6820e929308341f183630055250633581fc86cf0d9c10649318ff21ffc31985f1104a1f6a482c3ed0c4a072a481c5f10ff923761f38822919f096c12e827504de0acc01b48af84460da41064247848e4b32420c27710811b0633486c09083096412d84111081228617280b301cd226630b87cb1041222635083e307b633d243fc7d50fb61cb43ff45ad9192241c2d648778c4221c61f3882090db1a842638c23019f11142248613019d21ae28480ea90c7187c9b44841801e09dc5d28837108207fa42bc7df0e99212e48187ea90830ed442048498d360962420c2e3006d20ee2fe85329073215c492422d801208b40fe483784ee003c5d2836b03fd009e0648026906b0afc10748338bea01ca418c1fb077a07f2413c2230419131e02d84868987131c31f84c2900f188441147cf8c424df23cfc371025d1e5602982b50d361d063a081628efb171c985477384ba0edc12c476d8452082a067c581019d1d4e26784708e5f1a5432b416d84161cbc12e409584fa2fbc04a8a9b077205b400681a888a7129c22980728e8b016c3508cf50e83082c397c2590ddb0f6c356c3650cf11aae3508d628d1b132c06380c08cf30ba41db80368c9f14bc212464b84461a22323cd770306354a320c1d703b62d9a31cc1d703b20e640bb460d83ba075c306462f802607640ed925e8c1b0ad405e4605891a0242300c1d903b6047a2eec73d0a39172e36986d5078216d62fd87fa8b3f0adc107459d8afe165e30d80728b2b171c2444553892611b229ec31f05fd14ee39d83008a33015434e848889e71e1c6e944ab8d2e244224ec5eb25ba493c94287ed03260e0c13544758c3a0f9c3c6882088d7163c1ba814a886f10dc0318067138d10de5438065132d10c617980ea885f24443ff416f8c3e05ba215c2652682351c12044198cbe07e220bc7530782195c34b87fc882b171c9a34411809a09641ee825a88171c7420283eb0e09101638e870887f317bc2fa851e8763025c04882eb01d10e7e32c868f097a0be638e86d485b31a6402784af090d0a5e348927084db089c19f820c805700ac97a423f8056304a0f6c02b1bb903e6015934e81af00ac2da40cf8056180205ac02b119d01ce015864e806f00ac20c402d84e60962015c07300561a7407c92588057033c03986550c5e033c39880b5006e00b406b80cf00561cdc9d2402b816a00dc01680d70056033c3ef873723d9035e01580d71c8d045e14e8ba8806f033c39b81171caa1dc408b80cf006e1cc47284037806e045c72a802b1c8e02d4067883510661f7c61c82fb047d00de05a81171caa2014403803710d620d441987b106f20e0c3b881ed047f1dfc60741ed806e033c03988351066105420282f717e207b41a38449058613842cf8bd283db32dc41a8833104e1054202812d02560d1c5948a630586378c0dc835917a60a5c9784117816a033c40181170e62396208bc02b016a200c726803710d607b42888073106e20cc3ef91cf1b3a016408b83770dbe08fc1368b930e8202342ce426d805600dc07c8837106a10542058436847f07b4288873f00e601640158e4d016a1f7c3238641047e4a440f08548822f033c01580b5100639343ef88371066045c17c84311869045e0f680b5100600ac72687df022e10c411fc837106a20cc6518bed0e8a322208bc73f0a22191c32081170a9107b6067873d03da033c39b823e83db033c05a802b005a07b439587351c7e1f7c71c41ed83da48e471e41ed8e7a033a06bc7df1ca100de039805b019e195420a8405006e035c0f682c904b2190439e8639272a174c244826d000507b6067873d00e6016c32a86410c72138461184870ba6000c1cc826d1ac500de039805b019e195401b825d05f6083a01bc0d700e6016c067865500561054205803700061cf4398873705b20e7c6b1829303da166a1cfc0d7006e01cc02d80cf00061cf4398873705b21954015864b0c8218e41cc85d3022e31e216cc0b5005620cc32386410822102c008800d001e))) (q (ReplayFast.packedGroup 6 0x75c0ec817b0c761934321841308061f743ea81b50e52363c4128b1d0e661f6434e8d8308d2133c5868d21052713140248aca836b1f740d941058076075c0ec817b03ba19342098a6d14ea26240828a770e52061453c87b31b3e1f543f286f9052504160eb81d914ea29b40bd803b1b1618ec3268643080604146c781b514f21ecc35386a91b3e29bc53387d5104a1ccc3ec869d0d3e360c2628d7b00f60dec26584cf159634821bdc63b03ba075c0ec864d14e223142758335852a02f20dac1d703b205ec01d81051b1e102432187fd0ffe166436f8a7a820b07640eb803b02f606d40828a78852729a40618a710437028469041058c8610243fe86970ffe07640eb81db144602143a88a6b14e604840828d4e836b075c0ec8a7514da05ec01d87dd0f66367c0d9c69703631cec3ec40858ebe105a01dc08502c200ea0c4c85f0ffe1f620c3c64d08261be439440858076075c0ec808502ae29b206cc4090c861a5c43f408582ba00ee0eb81d9066a2bf40428c2d00760f641ea89d30fca2e8a01dc1d9066a2a8c0eb8afd0c9a104c0428c2d0e52061436b83b30bd61b740ed8a5101b230bc2be8361043607744f8803b039a061c4e98611102225cc4ba8917181613c41698c1f0dfa2e8a0c3c64d08261ca40ee89f103ae2bf40e687e50df22e8c60f82d30c1e13c446641858812190c3fe813f89561ffa042c1db066a294406c8c2f0afa0d8410d81d9154607744f881d715fa0734204864308260b7c27d80850dae1ff43ff872d030e04fc1d583af030a06245ed8b6326461d7c00e8b3d03d649cc145418783ae2bf40ec83d90b32274a09fc1b109f60b7c46683fb030e4c5c09f41b185be06c2042c2df0afa0d841d98085036306d40d983fb00724c5c1bd4085876617ac27d82df0afa0d844668631036220f401a81830109036610d833503b629440ec8aa303ba27c40eb8afd0076192420781cd0812190c48780d906ba0d4c1ac8b3d17ea2f6c33e8785185a274c27d861105261ffc3d586810dae1dbc60a85eb0af6279a149c1db14a2076455181d715fa073439f875b0eae309c36b85e50aee212a10dc33503ae2bf401d81d90812190c414882b1976274c36b87bd085d036619a83d3121e25440ed8a5103b22a8c0ee89f103ae2bf401d81cd0812190c20983fb252a4cbc01c931702864b7444b8c1512a62cf400e875d184e1fac3ff86d70cf617ac1aa821b185a077c27d86a901b22d8c02f829292a70cd41e9890f12a2254a1e9c1d715fa07641ec83d313a61e145fa490f83b20cd455181d715fa102432183ab07662f6c48786d692a7076c52881d9154607744f881cd07f6050c3408c1482874c5c01c857b02851fae39f87550dae17ac3f5495183ba27c416d82df167a19f4616494f83ae0d743408ad08fc3192420781d712ea25ac407876f0f561cfc3aa87e08f07192431d840f08061e0c5d487aa928f075c0ec83c9079e2bcc3c289d28f3b0d7416d801d07f6168c01c879c921f1d5c3ff480d83ae07640a8878513a607744da84fb074e19240e685571ba62f9459087d50e7e39743f5896712d224cc48b880d0c311e16324863b08061e145d48dd2905b1a7c3ec47e58c9a104c37d87288fc31fac5904143803e13e40a1879d8306036219ac1550669168e00e82db151e050a2ccc63b08061ef442f8ba8866b075c0ec815f82b629d2099c3050f1a0d7a01dc63b03ae100c0ed87ad007620840af87850f0604ca0afc03b0c8610243d687fd03ae076419a859902be05643d98a788b331eb431d840310421dbc41181dd03b21f842cc879d02a6265427d84f1154a1be455045998b32168a3f0c1d703b22c040a98aa68f3b07740eb89af09f613c457f86f915f5168e0eb81d903b6289c0a98a2e8b33168c2cc81cd121d0dee01a8183027d0cd63d6863b080600ec410876f1046190c20487fd03ae07644a8837b07021f8419a860b9586054458f433594621dbc0ee81cd03b220b41b0857d0f3a251c4a78953264224cc60587e5121e2b140a8860f0c16268455b8abf066a0b4c381878d15212b1636e81dd03ae26d430c82d3163a1bec57347e58dba07740eb87e502a226d430c84f1163a1be458947e58dba07740ec89a10c3213c456086f9156d1f861c1864308121eb43fe81d703b22f9456287e10fca39246ff869b10bd2f960a885eb164128c60eb81d903b628c40a88a2a921f20b41b0857d121e1e724a8c6dd03ba075c0e681d903b62bf44f88c3115462944617882b0bd60d842be879d129e25444998619185a1be460f860f09e2245a01dc1d703b2274c32184090f5a1ff45f1803b03ae2bf40ec814f154506f61a992f103792f8e0eb81d90f6a1ec40e7403b83ae07643d7803b16052f860ee81d90812104c1458293009a0246008809097bf360c67784991b152f4e32f832c97a30d2439b8304979f265c0394107820e109a5e3c2e105252f165e28ff10a56432a5e2c5290a5a3f9a5e0c38b06052efe1c4830283ab09840f241d183a20754034458986da044c2c4814a976f0ad41054bb18d361c225d6c5f303552ea641084ab1049131e35084c68a870bac075453f8a7e150c0394ba1895212225cec69b057609725cbc44709fe11225c9c72b10c92e3e1e28b8b85c20a225c4c7330d221f6a5c2c48909fa122a126c099011e17bc1264b8384ca) (q (ReplayFast.packedGroup 6 0x6c4359870f105a18ec2018821052622445cf842308960d7e32d87a10d050a4e0f282110365092e15b820a8367196c3d086848363248c4928b9f2426471c0f48523060e196c3b541078312075c0ec817b0076362c05c8d83020a0774204864303b61f743fe86b5124624945cf9213036235fc8e3842303ca07a4291844b04220c1c0238121198e353c0108107133106c634f879a8313190c05c864d097e062433381d9098a00440ee804d011e075c0bd803b030a195c34d824b1b1e19b43378d991aee0d24107418983b2193432180b9098a12fc00881dd009a023c12f81d702f600ec6c58c471ae60614082840903b61ffc6c9882d1b3e1f7c35a89251242484c48d92bf1a9e180429184790239061639b873b03ae07640bd803b1b3202e46c18d8b0c9218ec20784090c86104c20187fd1b3e20843988d930f561f7c0c28ca10b4a1cf46c3418583ae07640bd803b1b161f7c0c287b50ee230e20c2c1d703b205ec01d8d8b0fbe1dc464e40b983ae07640bd803b0812190c02d86a10d56122412f848d017206143ff8d9303121cdc0eb81d902f600ec09f8d8e8313075c0ec817b0076362c3ec8d9f0fbe1ad4492921312462e7c0ec81db0cae197c9578d731afe4afc2138d4f14ae07a20c2cd8f0d4211f4395813f8cda366205cc4df184502163218409010a1ffc05c8599027d04166c18d8b03ba07642468bdf092602646238be11afd02160828185074e02e409f808503ae07640bd803b1b1618ec0ee84030312363c41287330fb21a7434f8d831af606c40d986a70436348414980491596132c19a88c48527075c204864d0c86104c262828f15ad086e267829f118906ce31d81dd03ae10243268413164226dc56f85e1051e017c2b7809b099e13ac58b41b1874e07740eb841308061aa411d8265164226dc57585e10ade026c1634189836604fa0c2c13f03121a5c0d88185031304140eb8afd0bc207744d780b9027e02140ec817b0076362c31d864d0c86100c6c78825030e1a7434f87bd1b0635ec58183b30d4e1aa457c925d098a133c02f856e830f1ccc2048643031102e609f8085020a00ec0eb81d902f6102432180d910fe1f546c7869d0d3e061c58286e701722b8a0c3c1d703b205ec01d8085027e03646c784090c8621fc34f810503ba104c20183a7030e178410d89b905260b1c04d856f00be01841478ae0852735ec0eb840908262bb414e823b1aee2b84966828a84371b7c6c740b99b1e1b946bd8d8303ba075c2098403058e02e44d98acb009233bc5ef821a8173104c20182c3058e363c32184090ffe1954328870f01720a4c22a8b550d06081c3ab82fe852735ec6c18d8b03ba075c32686431afe12fc5a78493136233bc10dc0610ee9061e6c781d70dbe2c8a09fc03b03ae07640bd863b0806367c09f8187104606d60da87b30f622c8a0dacd8115f9061e0eb81d902f600ec6cf8d8b027e1f7c6c980850d521a9c31d84090c9a190c2098403030e086c57e8af915aa2b8c3d781b51609086e31d81d708121934321841308061ecc3d88b0b15b62b9c59181b590421c04381872b0cae199c33484bf18460a2a0c3c1d703b205ec01d8d9f1b1604fc3ef8d93010a1aa4353863b03ba102432686430826100c14a81b50f661ec44da8b0b15b62c8c0488821030e2c4a0dac29503ae07640bd803b1b3e362c09f87df1b26021435486a70c760774204864d0c86104c2018afd135e2be456a87af01222c1457d8821030f1bfc39586570cce19a425f8cf5051504fe0eb81d902f600ec6cf864308121ff404281050c76103c209840316422c0c3da83a71656208c41086dd027e061c1e583c906fe2bac57a8d7b0e061e341af8c231b0e16946c1418783ae07744db84fb05be0734926413f83b6075c51a835306c22bd43c28b2881230a540ee81d70996086a042c03b03ae07640bd81dd081219343218413010a1ff46cf80910e5204fc5908b03136e1ed459587e50df210bc10d8aea827f104c32681d70c86102404287fd007607640bd8d9f01221ca46c5863b08061f7c6c9818715fa1ebc09f8b04830f18ec0eb84030f661ec4591813f90421bd442f409195fe2c743d98b24810b075c0ec817b0076362c201813f0122200404282950fca2c5438187cf1b1e0f5439987dd0de61f64494892b0d3a1a7c8f0883f1b0635ec5e1846c810b024409f81d7010a2b940c38ae8810b024409f81050076075c0ec817b0812190c0ed82930d2e06d42178a33164a02143ff44f18206353a217c1d70df2061458b44178fba06c2149c091027e00ec0eb81d902f618ec0ee84090c9a104c2018729104a2bfc58a873307aa1f743ec869d0d3e13ac1498d7a87ab075c32684130e520f521bdc09919dd024609f803b03ae07640bd863b03ba102432686430826036443f87d50e521a7434f87dd15fe2c546bd84eb01222ba4149c0bd047601241478adc8123360c6c581dd03b202e4149848d09262f7c0488d7e852711b491988e4827f00ec0eb81d902f6102432686430826100c265837b027e036443f87291b1e1a7434f8b1d164e1bc46c18ae908d20b1c1498b0c827f132c0ee81d70c9a104c20b87290fca030c690813f136e0284575413f8812190c09f441783ae0f562048643164a0f4e2cc87fe8437030c10d4085810a1d4457881210202353a1bdc4cb0076) (ReplayFast.packedGroup 6 0x181c3d680350812017c00f803b03ae07640bd8643020e360c34e887f036217841d381930b62241c43941b1879a181c3d681b10b62242c18781b8836307740ec84090c86177c1e989a4820f02e4204841301a20a2c00f803b03ae07640bd840f03ba1934321840308ce12fc08281b1020e177c2ed8593134a26746c385390ffd06c60ee81d90812190c1d483a3134a264418f87fe820f04140428607010a0f3400f803b03ae07640bd80b91af6362c658863b03ba073432684130806041c97781b10e52363c4d1821b0eea1c4438981bd134e23244c988250ae21e344cf41b183ae07640bd803b1b1602e46bd81918dba062606c8185902a107c6cc4107807606e40424105810a0f34303803500be00ec06640d1806a017c00f803b03b202140ee89c5139e26341e68607019b1784045c3a7145900d600f803b03ae07640bd80b91af6362c0ee84090c9a190c2098cef051e099401a84c517be272201ac1d703b205ec01d801f0172104c204828f1b1635ec677826503ba27144e780350f5a26341d385e1010a181c1e684670b62242c45f8384806b077420486430ffa367c3d989d0803f00ec0eb81d902f602e46c5801f091a00d46c180cd009e022c6778cc709360cc46bf40cd891a07740ec84090c86104c2018489090a1a7434c87fd1b3e201c5a58d7b1b1607740ec8409082633bc147806304ca21d454587af1519022e027805519de03246904035891a362c0ee81d90812104c233849317be35fc04c8011051619ac298401f83ae07640bd803b1b1602e46bd808503ba1934321801f04be098c1328d7319de003c04c808f0092013c6908d8324da027404f81fb08da239c44a82230422075c0ed8a4b1aed007e01d81d703b205ec05c8d7b010a362c3268643019a007c6c184c50bce017c69080491af6179c69081dd03ae00d423788ef107e0cd412040359af6022c2f38607006a1aca045c923124a478441f846d0122090201ac03510ba4bbc0db401f819a075c0ec817b0076362c05c8d7b010a32c40ee81cd0812104c2338105051e01ec36d8d7f020e331c00f86071592348404e80d10482229444e8b9f123a109c2118cd50d6a178c2b985ac803f00ec0eb81d902f6041c66381dd0172104c2048105051e1b6c6bf80cd00f6022c6bd8085003e2b24690401f83b2076c04e8241114a2e7c21384230a46007c08f8a2b01fa353a083c0b908261024082828f0516033404581dd03b608c401f4105819a075c0ec817b007602e46bd80850c9a190c08384c9030a04140c493131a42027c9c88b608313076c51e800b085a331c00f8b5c830b35ec0838cef03b629040c29313001610b4663801f16d5061669080c9013e331c5be800b2721041e0ee81d703b21b6c0278d7f011e003c0068d731a9e2ae4690809d0482229444e8b9f23e2109c07f81e8820b021430383cd08ce075c0ec817b0076362c05c8d7b020a34840dd88811212041c09e9237048104f602a81dd03ae0cd2083c5df0f6616c2082c03b03ae07640bd80b91af602146c5809d0482227448e86b50f66041434e8d9e820b075c0ec817b082e367a066c03b03ae07640bd80b91af6021465881cd0812104c0ed810519de0a3c5448a3f16e22d7c2f08607079a0e9c0838d83030a1eb428c85b11a42242c48480cb019a21f460588cb027a06420c2c4090c861ff46cf87b316ed041e2f381bb1102493c07b8190820b35ec0ee81d90812104c04c828b167e01240278d210bce360a05cc1070312075c0ec817b007602e408281dd0812190c12f809919de06c40308aaf153e06143d687b30ffa2aca0d8c1d703b205ec01d818903ba02e408289eb140206140ee84090c861eb43d987fd140906160eb81d902f600ec0c481dd1b16097c04c8cef04d235cc0c284090c860f52083c18503ae07640bd803b1b1602e46c18105010a07740838d73188e33bc0d88d9f105a1f7435a892310aa4784236806d099607740eb809f1a42014c05f41b183ae07640bd803b020e35cc0d88189030a02e4082863b0812190c20187ad0ffa0a4c1ae88230d3607ba1aec3c918be1ed463641ef83ae07640bd803b017204140c28189020e35cc0d8864308121eb43fe835d16ee2d040f7865686bb06140eb81d902f600ec6c587df2482364a149c7ad0c76100c60d8b5f16760f240f79257104506c601d81d703b205ec05c8189030a0414204864303b60d741c381b1149e295414983d59b3e1a7c41689570ffd06c60d8801d0012331a1c3c1dd03b2076c4cc80f713010d7601d81d703b205ec05c81dd031204140428d4f00260d740d8899913d628042f083a7079a181c50f435d8312075c0ec817b007602e40828239010a076c5278a5514520f342f08293074e06441c388bd10e50a4e204864303b61eb43d987fd14b106c610881dd03b6007401f8cc6820f06240c281d703b205ec01d8d8b017204140428cb103ba0734204864303b6077c08387ff1b2620b46cf87df0d6a306c5598a0514b22ddc4918925079a0e9c5f08b9f242635fc21192bf03ca15ec1ae85a2820f077c0c4818503ae07640bd803b01720414083882d1b3e06c46bf8be116e22ddc3d98b5e836300ec0eb81d902f60614083882d1b3e06246c580b91b0604140d882930d6a0f264f487af0f62305a149c1d703b205ec01d8d8b0172360c0828185020e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7464d82df245106263368d8e820b075c0ec817b1962007c20781dd039a1024209840303b632845328acd165632a42f086070afa0d840c4873d1b0e16946c18105058e064e02a8ab8820b1a9436e871d020a329a0c4c4130806061c0ed8a65196207341008305040e2d1c00e82db118d061e06c82c2819b075c0ec817b022e00d420486430ff608e400f84130806061c61e80cd1b2619242078d990f5630ec3a18bdd0ef219b45fb8d8f05ee03620c3c1d703b205ec6cf8117006a102432187fb0076192420781871b321eac401880503121ebc042419189c62d920c4c1d703b205ec6c78cb1003e1a940e681db18622aa45298c390bc215f4082871d1869061e11c8185803e104c20180cd819a04ce39b80d8822f18ec20188210c76100c4118701003e041e39b927081a31dbc11c81d703b205ec6cf84090c86104c20181db100200d43fd80d106fe1ec452e8b210c2206ec4418885117625cc92886dd058608041a48c0906a60cca068c1d70ede104c2018afd07b218440dd888512e6494436e80cd97a20b0a042c771185d00d6398803480f70b7c38b4035806a007c330803b03ae07640bd80cd00f6195c35c86bb010a2d8a066c035003e198401d81d703b205ec6cf88f104720de40eb81d902f603443d8801f0cc2104c2018d8f100603346cc87a10f220d246bb82c3053a2f24080c6b70cad034600f86610e7e075c0ec817b19621a94204841303b6297c563865701a232842f587e90fde04044b48beb0fce0c7c0c9805f00c20a245c840d1803e075c0ec817b03ba1af435f8c61013221d467740cd83ae07640bd8d8f00f61ec44018d990cae075c0ec817b1b1e007c06880cd04761b9c5c686bf193103460eb81d902f6007c3498d8303ba11bc238848d0dca326456086bf00c60dea066c2390826100c477883f0482033416183490609033612f801f03ae07640bd81dd17922a5c35e806106f501ee00f81d703b205ec6198c2d0cae1a4c3478d831b1e1b9c372921c806b007c330823903ae07640bd8d9f081e102420984030e6203346bb807b01a21ebc32b86930d1e360c6c782c30b4a0a745d380351b0d034647880d0820b0b7c27d891e81a335dc11c84130806363c161811680f7075c0ec817b1b3e1cc400f8661081e1024209840300f6075c0ec817b1b3e1ecc3da80cd0e62007c204803501a20366347927081a335dc11c84130806363c161829d17ad03363988ccc81731a4c02784b10911021612f81dd03b20264677806500c22a7a01dc1d703b205ec6cf81dd0812190c01d81070ff61cc4042408b8756287a042c01f0812190c0eb81d902f6367c0ee803b020e1fec330840f0826100c01a807b9b0e16946c186930cad00ee0eb81d902f6367c0ee84090c86076c4d0898313e2286c3d88a190ff61cc41818575064213c45074035860615d428f401f83ae07640bd81dd0812190c01d8d8b017235ec00f803500f6097c13180991ae6036432681d9006a077403d825f03ae05ec01d8d8b017235ec1318d73001e023c0278d83009218ec042810503b201ec12f803503ba075c0bd803b1b1602e46bd82631ae6003c047804f1b060264246846d11ce486c0248d21003e27b411d80a8810b075c0ec817b007600d403d825f03ba362c05c8d7b04c635cc007808f009234840278d83099e06246c7407b806a017c00f80b9010a075c0ec817b0076362c0ee840908260344145807b091a2cfc0278d83092e022c4d089f1019a0e9c1e6813303262824439860f1165022e03d848d0172102420980d1051600ec0eb81d902f6362c01a8b3f009e360c2498d7f168a19ac00f863b081e0774321840308d2022c3d685a50ffa361c0838539104620846c987370fbe195c37f8a0c811700ec0eb81d902f600d405c840908260344145807b091a2cfc0278d8308d2362c24b805f003e02140ee8d9f0266266c04589ec826702e4204841301a20a2c01d81d703b205ec03d8d8b006a123459f804f1b0601246bd863b0c9a04160c884ea81170f34303808a80f7007c0ec81dd00f627ac5008105133101ee05c840908260344145801f0076075c0ec817b03ba190c03d80d98ffa367c06680d9020f041c3d987af13e9041e4f987b514410366066803b03ae07640bd8d9f0c8610243fe863b0806208c4108737003e00ec0eb81d902f6362c32481dd0c86076c06c8d930fbe26944c2862f0266353c2a681031421036620784090c9a190c20984030cd2195c34c8d83097e16946c385390ec61e0c28d40cd8076075c0ec817b1b3e190c20487fd003e362c0ee89f114321ec43ef8a1b1b261cc4334831f0a7a1e143b2407b81a200d403d80cd01b2041c31d84030d3a122c26f81871049041e06680d901a200d403d80b903ae07640bd803b1b1635ec6c1846f11de20fc1208107030a363a083c29503ba075c10d80bd1a41036600f803b03ae07640bd80b91af60774204864d0c86104c06c887f14361ca46c7869d0362285a066c0d1006a02e420484130516017c00f81d703b205ec01d8d7b010a033408341b18eea360a083c1dd03b226543d68d8b0486227448e810707661ad2083c1dd03b226542f081db12fe181c3248643032621cc48385af0a2218bc6a78101020627944f7831f0a9903360428607006a017c00f803b03b207740ed83cd020e03344bb4107810a) (ReplayFast.packedGroup 6 0xece294852b1ed50eae027865109be1594221848705b2122c2828b6683db012c0f6435d86ee0d721d4c6690b390256026809485ab1144229416d82da083a01cc2d500710e1e3a2820e870b1a4c5d043818cd22dd21bfc697166d0df63988b5686f71a3c20243798f2a20d21b0c68f08150d6634e859486ab014c30643538cbe192a088c39902210cd602b9394839f1a840e7433380a62e72194c05515910c3e3328a1c85ef0fb431242dd80ae18e216dc58309e50b5e2878430855f0f8444c42938d4233d2135c73119e508ee0fd800104b507be28180e6839f016c24441bd878a06ee2fb87fc836f1c7434241b58cd20ca40fc418b868e062c0d8ca430601062e1a38301060a06261da832c82df176431985d682bf0abc1074143828a2ce40b7812e827b1cdc1a58300821b1cc43b440d58be21fea03dc3bb0f821fea01cc6e90b4100d617183e3040e0b02019c50301d222a4073401f806a007c0b0801f006a055c01a801f03ae07640ae8a6c803f076400f8aa3006a075c0af401f806a007c35281d7039e28c40a8810d027a01ec1f88381128e06242be803903622f941aa8965116a00cc01a81cf02a2075c0ee89b51462043409e807b07e2007c352838100722f940d8835512d2050c583896712660074568867f18f606ea01cc035039e28c40a8810d027a01ec4a381890afa075c0ec83cf13a60f2c573837d03ba26d41d3801f0d4a18ec0e6864d031606ec27d81b510f21b3c58580630bd206dc49b803911ea245c06a849f099a026c2338b130e0613aa0dbc1dd03ae26d427d871a836b13ec030826b250a24bc38d418b83ae07744da863b03b2100c36386c30df61b24585809910462094031894b19f504f60ee81d7006a073c0a889b5003e0764417882b03762c8436386c9161602640318cac821b07740eb8035039e05444da801f0c76076420182d705a60b7c43c8ae703761aec364810d0df6208c41287330fb104360ee81d7006a073c0a889b505be06ec00f81d905ae21e43658b0b00c61b245f281b10d8a1aec1d38a310d4a103c20487d5036a0d5468c8969050a1f9c086931b0cae03d45778731065901ee0eb8035039e05441d38a31039a0764204864300f618a431585710aee15f42bd8b1b163206245838783129e274c60587e10f5a2f8c3aa87fa80f7075c01a81cf02a228c400f86a503b201ec1a9836106b22bcc0c48aef0f0a274c09e81b117ca1f545f1835512d2257c4b6818b0c122c6c3c381b7101a06ea0c5c1dd03ae00d40e78151136a073448b84fb101e06ec3b781b6827b007c32484090c86155c3ab8b890ff501ee0ee81d7006a073c0a889b5074e28c400f86a5039a0764434929507f623cc499814303de1e7403d813d119a2f942f488df0d8e06f40dd413d806a073c0a881d715a22c1c00f86a5027a1c5c33f81ba827b189c04d81d7006a073c0a881dd136a007c352863b03b2193420186dd09a22c4c27584670d26110458d860913a6208c41287330fb204f45858063093d01ee0e681cf074e4a540f78c0b12d621a4499884503ba075c01a8151136a007c352863b03b2100c0c580d50c4e0184031887911be1b3c36581b103761fb403d87ad036a1b7441141ef83ba075c01a81cf02a226d41d3801f0d4a076427a84fb11be06ec36386cb036221e4030849c831721a44668845031603520e7c03503ae053c57e41bd85be13ec55a41bb83ae07645608151163906de0eb81d9006a18ec201882113a628c400f81dd03b61c7433e867b008e06ec0db801d004627e20ddc1d703b22a040a88ad0836f339c671880319bd062601a8189185d06c601a81d703b2073a0c4c1d703b2182a0bdc04f091100d600f8035027f1cec14b413d8d221b3490441058f764aba01ac1d703b205ec01a813d1aed00d600f81d703b205ec01a8d7b0c76100c0828821027e0adc01d413f83ae07640bd8d8f03ae07640bd8105027d04f608281d703b205ec08bc6711b3104160eb81d902f600d46bd801f0e6e0f42068c1dd03ae2c4c504809d17750336410803a806b00d4066801f0c76100c06881331041034600f803b8d1e1c743834035819a075c0ec817b1b3e18ec20486430806208c01d80350ff60344082813d05ba1ed408b413d9b1e103c204841308060a7c690813d1b0616946c381858e6a1594290410583ae07640bd8d8f1b32200c082811785ba1ecc5eb410583ae07640bd8d8f081e10242098403053e348409e8d830b4a221c6c340d183ae07640bd8d8f027e075c0ec817b1b26075c0ec817b1b1e1cdc0688bcb053a0c141a48d7681a3075c0ec817b1b1e034414f939c81a3075c0ec817b1b1e20244058cb1039a076c06882dd15fa294461882d3053a1f8c0de8d7706922fd2068c1d703b205ec6c787b117920a745e88d76819b08e40eb81d902f6367c20486430826100c08b803b006a1fec06681050f6a06146c782c71006026c06841858812190c08b80350ff603340eb81d902f6367c01d81050f6a1ec400f8649081e1a3c0c28c9d020e1eaa0c2c6dd0812190c08b80350ff603340eb81d902f6367c01d81050f6a076c3d88a5d06f20dfc658801f0d4a07341b0818519320b7c27d924b00f5061638e801e81a303446cc410586f20dfc0eb81d902f608e400f8649081e07340ed81851b321eac08287b314be327c1b081890dba)) (q (ReplayFast.packedGroup 6 0xcc026804f00960004183856f0bba1664239824d088e11245cb844b08b619dc26580e90b2e194c2168425091a236c04c921303b2068c0f480732562149c272878f0b3b19c43378fca849b0c1c1e4856d04990f26216856d079219c47c984931f1d166624f845f140e132c23985990b2f165c2ce81e9112247842a98fb70a523ec22ccc54f04224a822a7c555149a079c44888ff0b3214542b680f10a9e19c47b945999f76124c7d8447388e63e122b7c033009a013c0258001060e194c1d9832d07fa0efc1e083bd076a0b04182856f046e1664216848d013203a423f82db172d16667ae80ed1ee115be3298651093e117c503812b0996186c28d8041008a0384108867509d6079c38388910f1a11d48f083c90fb219c42c884711f1d00ce98180328a4f168c7c944bf9122223c5cf891b0e9615ba216c427085a236c7c985b11f1511fe38c80e908b21a2a126c5e50ce21662019c033049a0db41b18134849b106c24f832d07fa101c20483bf077a0ed42238449172e116c074814b0132178c25f824d0c6605f40e58130886303bc7b64033a60600ca1e9c65124c100ce2ed8033060e194c1d9851b0a4e177c19683ff06d60dbc1b192b3086211fc33883d3079210942b487910896208c34586f90889177e1df83b5060a04b40bb45278bbe0ffc1b683630a4d177e019851b0766176c18386530ca20cb420383bf07820ef41da83050bbe15b41e487670ce210c22efc6530ca2000c4a1800501d20264126848d0fb210b42184033a60618242ed83070ca20ecc019832d07fe10341b5836d06de0d8c29392b308fe0f4c21385df091a137c24343d391b6484c0f480ef07a511fe7b58f671ec211fc7b745278ad6149a2efc651084e1094246844b0bbe121a019c3070ca6101c1df83bd076a00cc182848d025a109c0bb88db242607a43bd83d28c133e0424e83f109a1176e98185da8b3316647e045eb8ca619441c8830507c609722edc5db0ca619442f4832d06c60c141cd84310ce215b41e444319f2e10c47c845e987120ef412d45dba606176c3298651065a10341b5836f06c60c141cd83990bd2135422084df162117a624584870c2617bc2e945e59f2e14a47c845e389ba0f3a04bc08f2486025a2efd3350d1517761de828a88ff098c23f418b83164cf43298319068e1904182820f041a0f74112803688ff1f7c23f45db877a0ed435545d98fbe1eda2ebc1e90b7f1ad42d9c915111916c613192bc8b5f0cb41cd8363117116b61a592b28b47098c7c545a187c600aa2cec59707a6098c2948fa48b3314a47e645979f7614a47e244a587d61e421f6c3db006d0f3e25283ec87670ecc1e7459587b615da2c9c6530b2515f63e2857c8b2715644cb851c8afb0eec3fd457b89162e142cb433d867a1e7c106457787ba083a2b8c1db03b20472173c44105ce15c22bac2e501d115c6220868b0a021bf4394456f9f8a471c7db42e785ce1a2a2adc5f10fed15461438281006d153e7dc85a71efd0b6616c8653243d062e329818a8a37146c7c245318cee1e4a257c349060111ce0788f7086b33e5c3378fc88107350433880831f9505ee7ca8d290cda3e64041c56502f6129425785dd010616fc239935700e505ee2b2804f0ca619440bd848706b216cc2df84d500e61e8c3c788dd0f2512762988f8085b30b6424e866f0ce204f47e545318cde3e1a28dc0ef1eb913c60778f6a89af116c2af8446893b3e5409e866d1f310fee2f685f509110b6616c8653027a0fec33885230ca63e5c29492a31f210fee2918fcd0a524a8c7e042d9827a13c416c83fb09ae19c43298d290939135e3298d49093b4b142b391bb09b2139428e85ed179d0fee1fd849d0ce215547cb8f8f1f22112422384cb0896109446a88d711d2246c26b830b1ebe113c7b985a708e1135e3bb874a893b0fec2aa8fcd1f723e647e0849d009611242238f7f0996112c2d3842523ae11c224ecfb90cb2127c7e38e770926084c526830b26063db21fdc3c90ce23e3c7c883fb0a2a03c42c885a501de3dcc7cd93371ebd0fee47c91d5238e19647c943c99f8203bc7b6844f01e23dfa16cc6530ca2013c26b83c90a46137c16c848b090e0fec29884430c26146c24e45318ca214c21fdc5231a8a14bc1fd451b8a3601ca24ec49d1a8a033a24ec5290a5e12721e4c13d0a7a0f242aa86710ca2135c0278d4909be0b6424584430a63116c33980730c2e1c121e4c53d0a9e19c432884d7009e35247e684df07920b642458fc70b7e171c03985311f9d153e02786510ce23f0426f848b090e164424689630a2914f6328804f1a5213d2298c7f70ab24d5c3ef8c7e89af013c26b84a5090d146e2ad851c8a330e6c18144f1827a13c227ac4df090e13ce067848a89e33e04268c6711f110fe62e3835907f2122a266c5ed00e513162258bb8893f117c223449da6063d9224bc399060511e6225845f0236084c73744698aa218f42a744539236223a218c5291f1e3e6c7c9842f8b4a4772216c427149a236c10992131ce6471473644179a8a0eac7df440b8ca2137c2438a07091a109c52688d70426246c73988571cf10f4e1e98fa0880b098c9078af687f7076c0ec81211a390fc626f922c87db12bc03943d585ca023a1e9c2631f750f3e7b2852f1f7d00ce0278651090e00cc04c43cd8b0a110a1e4c4df2709) (q (ReplayFast.packedGroup 6 0x7f437681fe85570ae415545a9901e20442d385a922cd20468b885ab22c1203e84090790b4a41da406c80d20a641242d29046901b43542d585a9219d202e350805b07220acc12e4809802e25023d8d10f21fe126c78b46e78dce448482d85ab22191b9e37385a90b4a4162373c6e720c90fee1fd87b0900f140437e9372900b19943694801863e19a40fc47eb8fd605ba28dc0570a3605da3fbc7f12202441c2968ff88fe31fc49ae8ffc8fe314bc295911c8fdf0ce41b6812e8fd7174c2f784c68fc709d418b87eb04b5087610e87e28fdb1cf418045ff8bfe06aa3f5c65506051fa61cc805704a91f9639b925685e70bcc07347e3854e082a3f0c3a906051f3e27292028f974acc1ce893a844f196411347c18cb21c7436a86d1078a17dc3fd47b18afe15ea3d7c5ed0afe184c03947a3892a11ba1b4c36306d21d923cfc61b09d51e7621e843b0afe20ca3cdc45925561a0a3cacff701de43ca313c5290c4d1e3e32d84328e9f08c450a4197809e01647784097832e025a044c089022a20ea242c4ff090916ee02c85ba89e7013c27947358ca61d3a0b1c05302c50f5602d83d487f31a741fc42b58cb60ad2399c65b0e690c9e0098326849b1a7c126403989de00e20dbc659036d01de00580768af301642bc447380b211ca1bcc0570e650d561aa83788f1b076c0ec811f1aa51e1e1b582368b1b0fa416443cd8b1a0f3235fc65b0d7d1e1602784f485570aac01b47838e5a1a44432477b85d20f1414743b386aa014c1d947798fe21f423bbc02100d91dd6858866121691da626f84488ebb142c9a846778cbe19da3adc2290419058e34f81628eaf0134420475580a6096a3a5c30702491d162708448872f1384222432980aa0ca215ac72b1535089e38e868282c70d5415a8163176e09641cb82270cf115e634e857888e71a7423947438b4a124c43747418d120bc439447358e561e843b142218e6e0882399c69504f60e3c12d471b84be34ea38cc48d0db11c5e17780e88e27187440f45bb8d2616ea388c803114d1c1e38e86868e070a6c7de47018e3a0afa37dc4951e351be611181fa87631cac1d846f384fa0e7a2ddc4d509ba01cc25685bb09111bc624a826110dd1b9e2d3911685cf0b9c0f246e5853a18a236fc61d1045192e325866f0ce2462a325c64b22211b3e36786d78cde19c48ac46cfa1ee19b487d46cb8ce219bc8cd46c98d9219bc33690628d934284338905e8d8b19b483743b18f420ec43b285f70a951b0e3ee87b68d7f19543d0928b0f7a1d92216c30708591af63d0835f0d120bc499a432784ea0c9a242c63f0c6e14142e9848482db0adc34d816c8d771cac1d8c7a10ed1067e0cf83b08d7309dc0ff46b78f421e3a354c5ab08dd06f63b481bd0ec91a9e34e92588d031cec939467d89d2281a33bd2cd044607f44a481fa8ceb290c015464b8cda445231ec3e110490afe27482bf0e1620d2041c69d010513d634c84f48c73124c99346318ada27ea315d23b0d6505ee25a817a882f183420b462984c609022a9c9ff0aa5189e297900c8bbb19642ee46258cb2196c7e2460d89264d2a305c59903d1136e27384db00e518269a588908af31734244418384d2126c0c18579084d178e0d48426810713cc2e285b901050116022849e89e7122c2f1848888bb11742234329865213ca302c4e1065221b22f4c65b21f1157622d855d088d13ce4ae84e109e5179670c846e879f19741e745db8cb2176a2efc6590bbd176e32f85da8bbf196c89245dd8cb6454a2edc65b21c1158e32c85628b63196432d90348b5f196484245a38cb2196c8c3459990aa22422cbc265048515e6995806e8adf196432d90988ac7196c8c9454f893609a4037453d84ca4732293c269257d146e1e1825a83df0bbc0f744798a5611e225fc52b0a5240d224ec6591e3511fe87a82691e2511e6294901288e71734245442d8fba175a20bc2631969102e610874c87ab194427183330576122c3e5870c879f196c32c917287931f7c9af43b3856a1d044b043ab8082349c01f42e78b661aca16cc52f232509361cd825a83534aec46a418b85ca00da049c57f0a95023e04780930bfa06a2019c2d9031600ca0bdc4bd00e5046630a9376808b281c114820b041a0b6c173403385b2196432980330af20112041c04f079e01cc26a8486808b00cc0228083060e04640268567093e11ca08cc033008a020c18388a902f619c41d5856508e600cc3298307008a020c454817b0756159428e8651049a003408c83b304e20f5412c43b3860e025c12f8c7103d2224425f8b9f0f32109c23f860487573ee473b8fc70926084c526424d8ca619442f4832d06da0d8c45c83990ac604ba0bdc0331152011404183070ca23e5c7c98f8f0926471c21688db11ae484c48d81e90e9a097c3ef825b1f360ed498185ae8107194c7c086711f12159424f851d0b120d2c09a404580660c1c022804f0a2219440bd86710cde020c26f848b0b8e102c20b8fcc82f714f40bd40459f02349424e867107563e22019c3070066013c026824d0766146c02283c908e711e422340458066012c027824d0766146c0008307093e117c2a782110086011406f836d0add0936019804d009e012c00083070b3211cc12684470892132c2cb8479889610b4212811b11b6484c0f4852708f2084c2498e728adf) (ReplayFast.packedGroup 6 0x75c20181d9081205e41d0869d0916137c033801f080610240eb81d902f20e8434e84890006076c09782fb1192190431d864d0c86209444387d10cae1b3421a84c9001a11ec03bc4810ce23902033c1dd03ae104c20186410546019c02a80bd117602fa033c88703b6075c4858413080619041608649081e07740ec84090c86076c04e88c900ce01dc0048007000a152c144847b0f1a37ec69c8d091ac236cc14d8261169a28ec0818a8280cf027432488c90546190420781dd03b2102432184130806028c36d800d001e152c46f8413081e08dc20182c100ce05443c68d611b66084c079829b1a7103ce0ec81db166a28e40818a7e8147190415188c90146104c20182c102a203cc54241518c76100c7048dfb01e235ec2e688210cda380c34c84df0e1903ce0eb809d0002104c2018641058207740ec840901e60ddc0bb815101e21204690862f05360a246b98cef055f032413089c282a3103c0ee81d703b2102420984031a7234246c3829b0192263c0a889ac81e7075c0ed812f1192103c0ee81d90812104c20185d11a72342414d80c912fa263c4d689d5055e278c07b814f01e618441ec888103711746000859103ae076430080f10f1a0bd4190862f002a05dc6778d7f1ae6364c2e884a08c0316443c686010ce234523c6c0ef0ce235b2300c1d903b618bc09085230a2a17443388dbe8ba323e48f882612631028e2098403058207740eb84091baa37ac6948dc719ee332c06480ef1aa618bc1448da304c2270c4d5866d0146377c26f89ca813b0a8c97d809d05461024209828f0d260a24332862d1179120607780f11a9d11ee20784090826100c46f409d8826100c32082c1054618b4001847b0902027469c80f11a41027603080659a0e03c4677406183ba075c0ec806510c202745a480611525027604e80a116110a8e32085910c76075c0ec86430826100c0ed80d1110e17442e782a3254e4acc4b788f500a2012c1a581310582155448786010a461e343388e411a92345448b88eb11fa145248bc591122d1e362098403058237546948cf70a2a23ec47489168c0318046ea80ef0f191806300840f081219bc3388e5309562f4c63e491f81de341a48bc46f08e2132c032490f9c6219c46e7490b8aaa04c2484c1dd03b6010221bc1dd03b210dc55689f700c22da237cc65f0df1094e34f8253056e1d9a483c4a9032922ce000863b03ae07643218887120e05e445988130b9d241e63e85d491eb000431d81d703b2190c00f81770ba123ce69a8d2d170634f237ac7910dea1a0a464c1d703b62322450c49905362eca033ccc301de3362032c1dd03ae228403288f300ce26ac05189c291e707740eb81d9131e028c4c4406583ae0764032809f00c6299a450c8f300c62282479c1dd03b2272c033899a81a3190406848df97563752464c34b025d22d693380ed1aed107e6e78dc71bb2107c6f548a183ae076454a809d14e10a2e44f889504090346145862f1142175406888c918fa22d2464c65f051522fe6f98e1f0b82385245acd6701da363a2eac63b0812190c20185d491430a2c31780d103ae102420981db110e04bc4a2828f1142359c0778e3a9143199431d864318fa22842e782fb003d22863478170909f07740eb84e9017d17561d085d5003d07ce45a8d5681a30a2c42780d100a2104c204804903e60a3a44ccdfb01e235ea0f9c63b03ae1024321840303b6221c09785d1003e0bec0f583a081a30344145862f03e5213e068828b0c5e104c20186dd058607740eb80bd03e7347444388be83d71a440b840d18c76193436e809b09d6104c20182c303ae076c443812f03d607cc15180d1109e0e743378dcf1baa16946f7484f8cde373c6ea85a71aed0a8e31d86430ba20e742e741f38c76190c00f893d0b9d07ae427828b04be07740ed81f303d600fc1518241114a478417a866f003e373c2c88752909f103c204841308062262151c63b0c9a1b7404d84eb0826100c161840f081237dc6679265099e0a8c4274899853e0a8c932484f83ba076c52489db003a2cca068c1dd03ae213c068428b8826102414488a111320a2c31d8643052e232246ecbcd04812266209840905160a2414b8898919b03c46ea48cb81da3542464c8870b9d23160ee81db08be0102449d2bf0a5e224a45fc0ef1a7122f631d864302e21a9c39e85d29177138c16148b581da35ea44cc01f0c9218ec0eb84090c9a100c44c48b38c76075c0ec86430ba2173c3e681769143192431d81d70812193432184030e761cf42e7801f113307b41d04897a41a4aa2442d2df26310eae0ee81db075515062a0854500e5220e39b830090ff197434448738026197c439487d90ba083c1f4803690f30c7c334810c90eb12548ed482f8cbe08ac4174873828219e40ff48699142011a432c58b1ba5217610682e3041d215e1dd83a0895f1cdc257484b84460502422c65f25d521062bf85f700e520f61f183dd07fe0ff4196873106091efe1f281348d171efc410438d871a24f20c5c3e30315143e34582f38a1e0bca41dc04d04ee09523f0c731063e1f82419c2e926e920be17581fa905b197c0ff482b828a04721f6c36307d9168639889c6849b0d8c12685a124a520a619d83130601204615e834c8c5718ac120480f823a048c2fc81aa8fdb1cc418143f3930e0fca376c7ed13fa)))) (q (q (ReplayFast.packedGroup 6 0xa5e39c829682a300140a8823116b60a8622f80428163004c15040718996188c0588503120a072c9b4840107ca0f7c07480e71672001c0a2848b00e20134027811f0a2e13ac2918413081e159c2b6820f0faa00ec26684f309eb4164338908a89e713cc82e8671213513ce2a984dba0ae19c483f44cd89b603c427984f5099a0e0c8b844f58aa64654338911889e7460c338910c89b703c48a6867121e513362d48ba301e24cfa245c503115a03a2244c69d0651120618283010b2a0ed401b41d98ca607648dd401d803a1bb223dc01d0fc110de00e85a0886b007433a418b803a062a155c01d0555107e00e879c882700742a0440f803a21021fdc01d07f5102600e857a849b00741264403803a1eba1f9c01d07e50fb600e83ec87f3007443943d9803a21f20bdc01d02f50ebe00e867682db00740b643ab803a16ea1d4c01d0ead0e1e00e84da8107007404142fb803a13ca17ac01d07f10b7600e878485ab007427a42cf803a1542161c01d0a7d033e00e80ce855f007446742a3803a261a150c01d07510a6600e89de8517007433c423f803a0b520f9c01d10d9078e00e83868057007401541dd803a08fa07cc01d01f1035e00e80d6816b007405a4073803a01ca01bc01d006d076e29491da83b3159c0ebc01d089218545cb851d0b2613320e6c4a90cc6115421c419180aa06420e3c051038e49ba0dcc59923c9054e2d2846e82a30024422414f80f61b4a09dc05512b5045e130884703a9040e90792a881e70c1c3f640d1914a248c9b180a38dc61aca04ec2b71091024633088f0811712643ef8a0480ef053c03440678fbe175a01ec03d00cb098442340618e760e6c182401d9192221c00e806101e23902030c887003a190433888cc803b190400e82dd1aee232408b40238d364aba00fc21303cd007600e80230c9a18ec033864903ae07b4000801f03b604bc17a85710c82103c2048413080622d400e80230c9a18ec033864903ae07b4000801f03b604bc17a85711192221c03b401d80460004033801f03ae076c09782f50ae200746758887123d008e0eb81d900ce05e400e888700060194006840f0812104c20184811b0e03b46b0401d83ba075c20984030046190400e80bd109e0b0a00ec641003a0004462401d803a332c4648a84803b104c201801d0586076c0eb809d004604bc033801f00c2232417d884f0dba014406c841f0ba9018604584130806007416182950146075c0ed8023025e0cbc033801f06ee0244000805105ea15c4030826104260a2c11e4091909e008a045c4130806007416181d703b6008c0978067003e0bd4427800100a215c40f9401d83ae076c04e8023025e028c0688067003e077405e800100a20bd42b881f303ba075c06184cb0826103c11b801d00c3232c6b9401d84c2018407981dd03b2076c1098647131a00745124061803e0ddc0ee81d703b22cc45678a7d1376018c0a9925d1b05008e04e80a301a2019c00f8377081e075c0ec84130806076c0488023197e3494696864104c20b0411b8d290486084c44e8b31159e29f451b8b2d23e2181c0ae85e1053203dc04581e280470244051809d01a2019c20781dd03ae07340ec84090826100c0ed8641058208dc0118cb324ca333c6d38213019227044c58979135226f44dd85e1075e054c30382cf0542287c0dc813b25e1008e20980a3081e0244320823708060b040818061013a0344033801f06ee07740ed81511b46332414d80c9137a25f4011845513ad05460ee81d703b2098412188a510aa0544665829b13862b4c54180630bcd054613081dd03b603248f2897b137612340118455086d0246048806082070184051809d01a2077420984031bee34d46d786410582373c14d82af19ae024600584651211018602f80a3013a0344033801f06ee077432686430826100c260864105820244081806109960eac0a88df71b9e335c1518dae82a312540a843ab83ba37cc6e58cd31b560a8e14d82ae82a3104c207823703ba05446d18cc91b4e0a6c06489d882a3103c0ee84090826100c0a89265199e084c06489be82a3098492e41038826103c11b86430c9a017c26080d1197e34946948d2d1a6a34c41308213092a2cba048c4130806190416086430c9a027402f84c101460344033801f06ee07740eb81d9020634946968d351a6209843788495075627245a488d924ba00040bc80908207076c0eb809d0262019c00f812f05f6232420984030c820b04321864d00be130405180d10c76076403084cb09d6221c22089090002001c45980d902f211ec32d85d50206360c6ae8e0f1c4a38a46d7852b0305040e32186490a9622fc44c849511420a6c71b84bf175d028e32081d703b2019c08181790145040e04e80d100ce007c0eb81db000204bc17a882c8147040c033801f080602742ea873b027a028c06883770c7607740eb864d0c86104c32f81ff0002003c63e84c1058602f42758887052e05440308d351a7223cc2d38d2082a3340c68a8cfb0b82342a081c067003e075c0ed8a86814702740688067003e075c0ed80170cd62a1c0ff409d80ce007c31d81d70812190c20181db119204bc17d809d00b20e8434e80a30906244414b86ad09be2092051c067003e100c204809d00b20e840eb81db025e013c17d80a281e7298c66140a38d3a2c3a04ec067003e) (q (ReplayFast.packedGroup 6 0x984495492f87f616c449789498362177a4a3c65106510fee07680ef0ac60fec2b749418ade03c449dc1d90ac524ce32d86591d8924be2ed931904c24c0c495c6590cb63d3a04bc00d012d06c61a381b09253194c32880570bd6162a324c90b060103ee1ee864881ef03dc07d8a46821f0db4087814a924300bc28680ea8a131424072491f893609a40dc8b4285f31a3c32c82f8922f133c14f921c90530e4441480368363217432981b1090114f624c853c921f1cec18287d906060f041b1803686270e3401b8313067214ea053c4cb014d0dc682185c1208d0d9e1b883668e83196432d80448c471d0434141cb8ada48b424581450c46072a257c4af0692242e4538304826f343c09b490985c20b9404740ad860602b4441464d863a21ec50a88830c9a07fa37ac6510de90ec632d83b0838f18dc0e347c18d1e1f0235ec65b0d790076009801c894f197425346ad8e761ab20b4c54702d10fce1ee83f28d6f1cac35b42f58cb60bd221ec65d087902c619580b08f9f1a5c3e747e387121f8a35dc65b0d7519361b2864c8f8b13a4222463b87761f122c3c5870c7515f62f8857c8ec71e84395865b0ec60f0435d47938f2618743c848c3854e00b2436c347026915de2bb865310d90c261318891114a07940f4824304820d5c16883090796230a481c50d01c923e6134931888230b141728411059123de1f483e3025d23d6314920d03cd23ce30d861d0e1910ae24d842a91bf186c30e870491b309a4130915082f705ec36846db81de3bb206bc0d7261518f630e863c8c2f1f6430b87d28b8717bc30980728a4314842e180728b17015c1cc83350db6096a104c34b0e6e2e642c58656817b0d1c02881bf067a04bc1a787bd072600dc10482ad05de02f23dec10f05f90d3e0cc838b02ed0cfe1a7833f006d0c6e18a831b006d04163de8104919f015416a48cd892a076a2bbc0130aed146639d85188f9b06443e6833287bf11541ef4041828a0102465c85123aa01bc21381811701232613491fc918b120c24380590ba501060008040917f0f9401b4593a17a430429490ba8af7164c2bd914a8f8b1f144814089877e022245ec017075d22e639e834711720c022c1c5810b06089a1afd36b063a02b429d42f18f4219441af868905e208da3bcc72d0d221de245dc4830806112245cc8a711711b7e26a931e87c31e4c3c883e10dbd229e1da859510ba229a1c6c319071922d624d8269197a109a290c5210a3e22ce2b0853700e5229e521803689ff13fc28680be8817194c328896f073a0c1c20547598ca61e4c3ac830087bf197422383df088922860a2812e803b0c7400e4899a656109a2bbcc45068e0c742bb45b789ca16da059c5030165221e190813c910317e42a4487d8642298243dc31d251921ce18e813c90db0c7490f486181da4032427d093211a170484147e1862200aa03ac22900e91f2639d87e08f2f0ce418982fc8177015405d451d8a4214743b2c449172e18542f6899700e5162e32a84490f2e18841f086ff0f9100b634a802c85170f741454083809e020a1f6c3b507d914962c587aa88cb1974207c00b093e149443d8a070afe17d430d840f00e50cc622a8565088d0bd63d0872b0d7617dc3b240e7809e0bd2056c3db03fe07f41b2828a80eb082c232800b0662010c2848003015a01d40734209855a0822424c3fd080e0b02423c49b04ca1ad23f0c39b0aeb0c0c3f08304887b4a643eb84550c3610f20b4c7310cce1dac00a87ed024a0eec0b485fe816702cc2ba484585c608dc1ff82c090830984120460789be07ca16bc4e90c0e0b5c385451b899e146a3f0c36305261aac444802a8f7f0d0c1c882fc864f004c19381fd03fe0ba401b47af85de038a3d3c0c90f3b1264215478d892a331221ec015087610f427e84128f0b4da409b4777882e41aa3abc04b2429172624d8269049111762af845c87f7194c2e483fb0a411c1e5038eac834f069c08f43fb8ca619442e4805907f6147a378c8510eed075e32981d70a411bb618282fd0caa02d412d46db86062db401546cd8e76015c959824d092d134e2779230807313bc374803911ee134a356c3950fb60f9c182410980620dc4084814a8d170ff420382c681cf0b9407344a788aa1f5c94c84d70c3613541618073094e10e21f5c3eb104119e63688b8f0da919de32e91ff16aa0dcc33ad2e92531179e13281e9112222348f091c1122a179c237464d87b60a2a324c3bb006d11ee23d826a88c7118c93f46478f4e01ca321c00d239119062a58ef120860994825463b8bea163e282807286eb163c1ba87aa8c5f0f843454627876a0f7401b4437868e10da2bbc1ff03fa0bf42bb828a8c231cdc478460789d24e244fd46018e3a4c3a2f3c265157a1ecc12145e1880e0ff412d82550d360b222ebc6590e0d17560df812e8ba3160c09a45bb88b201ca2dbc4d900e5072e3df81ca8b532f1486290db0a5e3faa2d0c0f11fa5164e31391370a5a40222bdc479227912fe80d84bf205115c61308f1a8aa706fc0bb4551a132098c838454b8a9609a4130906c8a973bec1318ef48a831854224453f84c207a228dc49508d9145e96291bb0ace077426b861502322e5c2db807289e70e6418244cd871e146a245c1450261107e1c188a6881f13f4230843a87bf186c21d84fd083d046628e81190a41) (ReplayFast.packedGroup 6 0xdb60769078813f168480640778956233c34c84df08e601dc16e87690c0e25040aa8813082a11142c08943047e16e4241848d0bf6027c353420781e204a60778fd4813f281c222890308961b7432986730cbe1f443ec8709051a24141bb8295040e04a421182df048a161c04f88a5113a16a442a91f1123a07a435a87471e723eb48f28eb085bf0b6489b409f8b0e027c31582df13990b660779008825323548e082450af604a4166c0ef0b4104a60948f26840f081c846824981da40a211fc0730992184c241420781de03c47ed41a581e203bc7ef4183897e060c8b4852d22e5060e29582d882b312b42b04129a26e451c85e906b03064032067d22126c501de26f869900ee120c2e285b9088a1da42c085ba80ef0694246815909be11cc2718699119e1114224856b0abe158416e8607019e10a411f84ad0bfa17ec48880770e761f4203bc11f06da1124095812900ee15e20d3c24904c609847a1407790321114481844b258a0c1c36e8377076a229c3e3828f006e195c1668721063a0f4c14a8077034e108c46a88db2382484c12290f31d52007c85e41a7a20244dc75690c5079a45a203bc1a700ee081c12484d30c160f0a269c0291e2a3c9473183cd842623d21e1c1e9111a470411e8f9d23ca3a9a103c593047a229442a8b9f0786108c74891e51f0501de103859300ee0f0e78785291e0901de13280770a52431a103c20704d209841e785292271081e014853b04c614a479241a7813e03c4320409f95b227345c38b7b0c1e027c26941a582b2137c23984e30d320b742228769019e160428284570852069403985fd2445069631987cf11e618740d384c90e3e1b1c3ea836d0c4d056627184df02b20ff42038779024604941e683c30772069435582070ac31114224856b0b1d081e26f83cd0d32233c24185c5088a1da4039850b0e1204ac1608207041910a622284290ac1056627181590ef3137c9ab80831025161e13282631e09158622293570a0a033c2c385f50ac2187426487790a91204e26f8699128205544a188bb0bea1322271c00105a9056626f84730d32048c09283cd010606ac5d685fd0905055626f86990cb20dec300871d00d205541f588130f761b4425184ad088a116c039415589be180432c87690f1223c2034c69911be1da2031c06909be018a034c069224219bc8ce406380d2448413081df00be08e45038ec100c64c648cb866f11221a4c32c919d10aa0ca438e837b1f8619e424691e480d309846f0406384c2018c44e91f1123a079410880690bde1acc8b880a78e1e2d52034c063113e486c24d849922e246140348fc30192029c4a0919c814f0a7c68f80a880d312648c2849b126645c2031c06304c2090414a80691122253a034c26104860ddc120829510aa478403791e503023f0c0538069230a11bc2c881591291029e130894e80d3090414a888d122a1acc38780690d32138c3844069911a245435982410dc64672031c26104860ddc2468499230a25444458891243601a40c08063129606041bb9315233a055434c909500b205dc24381af014d25461308241052a253e47c81e52242084410540698932461424d917104c2215403480c912663f0a4a5c1551f86425402a85529293362484a428fa53e0a3c17687089283137c3eb43b38d2a0eca49dc4550f8924ce27087d685330d1c14c473384c212542f78840885b1aec2168732925f124c35a43418cb61cc414c9333066e0d0401b831b06060eec3b5492b86421fb22f7c8a5113a21545cf91f100da108c2e8c02103c914ee7968f0f04c63d3a103c2070a7507263d583750ba106461c880368277015409d819109c617bc16580c50392174a440d10b0b4a4402424c8490ce219bc7aa48499e4219b478e4197832e3c1a312c26302cd177e1538389006d15060788efe893b194c328839b06061f6418387dd26bd0fee2b58540805319641fd81b1005212722eec55509410fee32c83fa8bb703bc76e45cd828a203a016c02d006d0fee32e8f3483b3048c08e8997110100a62ed84d70bba00042e68f4f03b23d0c29483fb0896117c22c84251cce234c10985df109a03bc08d856b00523b9c078830700e604e477d819b0239176e5dc85da8bbb07647a185dd0bbe399c45680ef1dcd177e2e68f4f03b23d0c29483fb0426111c225811b060e04f42ed45dd8ada176e3388f508b9b1cfc1e745b1a38e124c65e45798e760c143ec87d50d2e25c20b4c32102d10226000839d12de15e42e6808902f9168e23a8877089115be18c8bc08ac7212494f43fb8cbe196478543cf92820f3c495844f0b610f3e49781b10bbe0fec312829b00ef01dc2d183cf092a176c9a6884087f70fec4a4451f995e21021fdc93b12662d64495851f0ac60fec2ee4563914a22442ed81d50406210228fc0770b462d6449583cf092a194c5cf91e1084e148c237859119aa147c2b143fb915624a400383fb0add24ee49785db042601dc2d183cf128e24ac8e485db079e01dc2d182131276251e24a860903a924ee495800d0b6316c4077893a80ef01dc497c5dd125225021fdc0ed0b6101de03b893307f616c4003862d1281029600292fa80ef176c4a38625125e013c02c892b0ade252413080c926320a6c44588912436215403b80a4925f251c31285db125e22348e083fb0b6206c42ef93032552))) (q (ReplayFast.packedGroup 6 0x1c3c34142878cc61cba11ac5d7046a089a07cc2dd01f1075e331926a831f136c0eb811b051614440b784c5214e1694831866f0d92063c84d8493085e076c291852b214a13247ef418fa14e16943528659067e1c7434790a50a52076c2468495091e124417c87c101de1b4477f828719023f7c0c787fa898b075c145851102de046c33886e70cda1b2483284c520ba124c21781db0a4614ac8308fd10993196c398887d12560c843c7876b07b61a6c42b44c58d4a196438e868f067e418429481db091a1254247849105f21f0436880ef1de60a1c64087fb1fa2063e38a81a3126e2aec3f3818e895f18041bd844911be0faa252c37b10ee00ea24ec6610e621cba19fc73101210c2624a934a85170a2c2219092851719c4221905a84db183444841d7867e136c3d6811b04da365c6cd90510516426c24981d7214a14a40ed91c70b22235c5cf891b06121274839428b8516418a136c11b04da124c27684af094a19c4830852903b6471c2c888d71236127624e8680895f13b432d8681094b19c482a426d827e09b219fc33f03ba424a126c39b049a0c0a19fc67103ba416a161c37712550a2e33790a10cb231f2136c67120b9075e25586c8809f0adc01d804f06f504d609788630269046e0eb826d023603bc2bb8fd684db0a2c08d83490e6e046c4858882844b1e84395865d253212943cd826d0ad2089419f82c30ec512963eb92990c361154333820b16aa1a2440385010c8e0b0c25b8438867f0cfc01b84a5041d128e39b84ae8517411c08d908b051619b48438347094513061a3875a8947046c2cf81d320d10d061a0878e86d708a422f85d6851742142d7836b210e046c999871d0d1e075c0778fd710224cf466e8347006e083407dc31905fa0a2c07d86d28907175c43281b686d719b484541058e561e8442f82f110fe0ffc1b2836b0f261e4437a82b5020a208a228c4551771046e0eb8451023600541ef811a864f0c743df83268463005c1ef4151802e11ea03cc0150cce0c844958547024a0ee496d80790005046e08d815109e9037e06f8233007d05460eb8451016f02dc45640af801208c4503815126520a8405782f280e322b445080710081046e27a907720b2128c844834b1d16046c82381d70906220a08dc34b0426075c2948883060e131408d44a389ea41dc251831f027912b62ae83b089470d2c25144a98d76035415a44a3a0b23a2c82382130e6e075c441887d060e0c547eb852b0236112c178847c890f17ec2604483863a11460778fd688871cf42b3851c87ef1cf428b41d7a106159c84181d70caa14720ebc1d707ed10261a3826a816f15b491681cb016e122a116c3230459100e031866f209906ae1cd8b9880f317f403c81aa87e315641c343cd910243fa1e3c621103d0f0e337906e809f188402743bb893209940f2889102ce21548f0936c876b487c453927a83770f1c2ff41198cb21b6206ac3bb0375031636a86d1078a0352061c4e90f8a1c24386850b05ee208406280c30802281c02480ea81af14dc45980d70a42046422142fb85f63d0c13090d685f709942148f0885d30ba464b423f8c6618dc31a86130c360bec11f43858c7e19142a682dd88a210e427e931e851f4ad431e9342839b115432e862282ab00f40aa419780b2065c0d3c69300b20eac24341978d2612b425185c3081105ae32c872325d905562b2863c80ef1a4c0e684a90dbe100c1c28483000211044834069a582014416580bf05ca2432031c03d01e21a6426f84e305ba181c0aa844507e201a433f8673051e0b5402c8641140e233c01e82f31282018c146870f0896119c2cd8077209614140cb407780ee3bfc3388ef280ef14147bc8e8f20ba032410989ba80c70a3450380f11d1241147ba8ef70c8203244dd82130b36415a027c78b10e100f626f869900c6120c22287690b0200f42fa8560807b132426f806316ca11143b485810d32120c225848d00b2013c61183c3079a01dc27183f10ad6158403483b50bfa17ec387867f0cf619cc147803d08e605ac18381a68993137c0318c23079a132487984df00c62d9422287690b021a64241844b00b2013c61183c3079a01dc27183f10ad6158403483b50bfa1c3c33983af086600f2264c4df00c6308c1e683f1097f19c48a6406382aa018a23ac86120d50a46338909280c7018c16a84df088a016c02784e30d32132433f865f051f07ec418828e819f126c067406380ee0b5402c83c3079a1da430985d30bda17cc26f84450896016c02784e30d3212fc0aa803d0e1e1c1403484750f1220741828291074100f6239803d228e3c9c2148504807b134c03182610a0a42348c98383120200f444e902923e2249c0924473a1ae3c2485e847304ca06a2282c49b0351134e7a58f471e863be43ef8429247a2402264c3f100d112fe34c878e88e7435c24d8f08885309a41318f2687a7453c3ef914a835306a4211406980ee137c34c87090e0a01a41f543c387860f3626f92c48787055426f86990786120c03b84870ed2184c46285ed0be6164402c804f098e138c4a0916922e23ccc89b907904ca0e0c12188a312b203b42ec901922da0c8409243c38786123403b84df119e0b5416e86071282016489b91691f5245c4799907904ca0e0c12188a510aa470c38343c389be12b4224855f0ac10ed625684a300e5) (q (ReplayFast.packedGroup 6 0x3ccc8b08fa922d2126411e8ead01da050c16a41578556095a021c0f10086082402ec6711e91010e09f80ed01e200f40a6805d1eca3ec47dd849504d21cec0ab84d704124d2c14c889100864d220abc92b06ee0e6c11f8fa11ce2084c312405d807a053407880ed027e055c0dd805d0e76125426b82090532010c3389195047a3afa021c8ad000e117c503804103de010a02ec495029a24ac1cd934b1122229403a805c837703b40788209030b19c48174157a04245fc24d823d1d6a072c0aac6712305017602e9147115a23e475440e789363032041c14d0b2205840ae81570fb61f6448281bb14d900f601e808302a900f601e808306a9021e3378ebc807b122404380e701060614044803c85ab19c48b7423d84d206e447c40878112021a01ec03d09a5021e0c28083010e1cec11e85c7237508f67bb8ef9007a08f2043c7c920d6171c043408381060b521c6c06320dd0b5604482d5071a100a16ac48905a90f0e11992ac8113016404442d5871a0b5402c83d500c60fc216ac38d0786022416a83f187e219bc7bd43f1847a19bc77e423d85360804130823d0d910f0e1c683c30113022400143c38f920b541e143d580b6016403183c2871b14441c643b380c642fa1c6c18501e20d56031866f21b10d065ac8e7c857b01540f0414382864062156cea91d7a1b9475d4143915a0d2c0a18b98847b04f45cc830706ee07a4906823c851f19bc815423f800e08fa021c50f00850616078818484a70a6c314423f871a0c842e6418f8d3a063a041c4d701050616337815500c606143e49148830b018c2448fbd0d4e0a6c32c919104c618a444e80ed23e240ac0f2931904223af422f92ac82ab1a7448885c70e720a5c957877d082a018c11f8185051e17dc3ec81550fa1063e1ea87cd0cad05ae19c830080eb098412181e906ee0c1c49e404f84a6013c0c7816b00ea4cf41a3820f041a217415985df026a00dc37682fd0b12000418c846302950a663d58dd306de0c02129c18f17b205ae0c784a302d509361a3864882d7013c0c7816b117212420b5c18f009e05ac12686770fae201c66e424d809e063c333824c82d7013c0b58253087a19dc38e866d24e9094e0278663049a063a0b5c04f0cc615340c782530532198c94c84550cee1f5c0b5871d0c3613ac1568439096e0fc42c342ada532265c4598568853341ac39e88f10d89094e331824d8e62068614c8656809f0d540274163855a4cc207dc6910e760e6c030927d127a093419b8162809f0d040c7804f0342419c07d92f920f503ee833907f09ae0d1c69d866d04be098483e82f91dee12f42ae40e9856e3372027c04f0a62063c07d80e8808b08a43b6804508be281c32d88070d0d03a607481a197b21202074c11b0ab20ecc33682530b4a4cf426b8437068e33742ad804509ea217469d8135057a250c12f85510a96052c01b80e903b6068494443b382360ecc12942bf8f8a0afc33f8d3e876710dc1a384f5106a105c336909681f7063c07d83b309034cf426b834719ba1d6c42e81350566052c2ef803703470c6417e40fb8cb2013c298818f023603ec83990a70b4a10dc85281db01de123424a8fdf1dfe4cf426b834719ba4c0c3d5875b041a217469d80490f361c5c240825f0caa0be404c86d90d16068c3fd40fb8236063c0278531086e14ec3368659267a135c1a38cdd0eb6083442e81350902052c32a855b0e3a204407d80368ab733741a390a3213e156c34585a511220f6447f85dd0319156e1a38cdd041a4dbc10885950ab514ee21b87010cda428c84f85a503b603bc24a8fdd0c863bf2298c2a7031d0ed612f8d3286e3186c11384ea8683013c822834120a214440c7811b06e2412c24982a7101a19b4826869b0f1e076c8274371831e0f4409f85308683414408d818f0a220ed4825849306e22034336904d03b6476c827852306810ed6288818f023604fc4068437209e19b482681db091a125417c8ef110224cf4167404f809e0d56251818e86930d2403042a78e760d1c1da4253a0ea105c84e416d809a22a20b1c163041602d605a825682c70a9c12987f5006d013e0b1854d031e046c29d909320f2013c846841720d6161c0b682b704960d54026876d04223ddc77c891f1d19013e849858107a2013c2c3c66d211d16068358569212515e61cf85cb0da601ee03d82fc8ad30d1c26b8d3b04be098477c866d211e159617c8561873e15762db85608ab7079c18382fc82c715340c7855b03ba424c83c813f008a213c8468e8d20d6058c7bb866d211e05b4125804d0422247c77c455b831e153408d872d0f06196c93981dd20f21ddc8464559a0fe426c20b90728a9b412429dc8b9031d14de2ad8b768a6319b4826804f809e167a296c24311c217621ebd1c707ae1d32290c24d00c114762a3816909764b92282c00b000514065a9894c820b119422a810487c31e8439583e109fb1cac23e922d0ada1bfc35b44f5a0da41c4294842e89c71cdc1f0418f8412063a26fc2690b7e0792104c737069615b45dc853104110f865cc834b07c1136e2b6834b0eb20822269c66f211d0fde131829b07ed10b6249842d0a4616c4262d2d70fba0c1c15a43f78c52483498c418f898a063c1fb905b01de10f47e844c981de3f42262c671031e0fdc248d09301de10f47ef448f86ee0bf216ec7990517) (ReplayFast.packedGroup 6 0x2dfa299c73106a90d3699e834c87fb1a8402d83fd080e0b243b944cd80ae47e40df88d1076a13342994547900616ac2a3431b86362982097c693172500c6018812e820f1a4c0834547870623b20b4c0bd0bb901e600a854700f20c8496381688bbb4cf41a381bf1a1e296a271c5dd1fc50626271813d17321e943d081888bbb03bc857457d87322fba19dc33b17dd00b6155802c823312c413e8118867712c405c827d0afa0462180c33b06011766078811a8ba703bc7f445cd81e241322e3d25b035917160778fe4897303bc7f1419f8022012c25c819e8b8740fc0068f588b7f3d8c2278ecc82f71eec0bd45bd889e0a5a2d0c8d1037e0fec2d045bb889e3cea2dcc44f009d16c633690dc8b5f00041ef44878e3a121c17c45938192164a2d0c5cf0be605da269cbb909a648b22aec55d05f1166e46f83ea87630c1c1d84593923e09a410886b314061c3c97b458f8192146c42c80a88b1719b48a445038cda45ba10dc261092a086a020c1450082111428193788b1303bc7fd44bd81de409a195c32b0979161e5de804e8b0316943d1456984c2090a2b3c7750cd21994892434d806e0acc1a6455ba29219b48a640e1893e117c50380450eb608a43b6812b01c221a22acc0ef1ffd152e2a590dc8aa319b488d454da2ae19b48ae454b8cda43622a1d35b0df50c562d5838317050c0618a8300810b02144e9453b98521dc46154539a26a018c89d453584ca09a48544449801e1ae21f5c37b07d618021e3c713078e1122298c6790b6a1b4a292c6930651121e24386d28a4319b47ca451f8d2649c226ac4d50f01114e2298ab08a2f19c48c7450f8cda42da282c5250d0913d633890d289a7132c225878c897b0c8c8fa44918e3a19da191c1fd106607fa0a0c32302811226338866f21cd1206338866f22f111563ef892e82230e6402b92d102221f8c29944398d360d5220ac94d09324d8c05093408693003c23d40af801202bc00140fb869203ea17dc23905f5100e1c4882887e31ab448740978096025a1eac407121102b639b80ac844b12642f34105844a04121dfc2b30bbd0eee32f8b50800b077c002402f8d3600ba1dac05703c10e1e33b81cd266a10343d5437f8fbe0f5a1b5d13f0cda44ea1b1c32d077a17821aac4f30b160f8c19a4341892a251c9a6851e808b0dac022407f8d9a0a5a017c8ab09d21f1402982bb1762030412c850b005e01fc2a143318c6243720ddc73b03750ac61a08ee0855b03b4027429989fe01a208ac05103c20452147c0510a0901d6338901e807f098424a92d6800b001403a8051007e07840028075007e04568fc80d6807f00fc002807512de01449608115037e4a9a034c1bf00d101f629492d6807f00fc002807500a2000c03e801883bb0c1c4b741618ce2409a03ec39d00a206fc26b88d1254e16f403e83870359050e3379010807f001401f800500ea2ef406bc39d12de01440df8a0b077e4a9a03ac075028600f406b414380ea0a6401e804f01da197463e843d051d01d60ee800504da0cc401e804f02860a6400280751d5a44dc109813f22d20eec0768f330c86406203ac005053200f402780750d2e13a43e28c7d0ce60dfc382870910320ac418980ed030901d609f816101da08fc03a828f0cde190c7a241619d764d8415640758426045c0b0807486630774002867d053200f402780ed007e0a3a119c8cb1139050e002803d0532050c33889fb0ace18c48c14143807a0a6433781432301037600883de807f001c39d81450ec20c4c11980dd007d0a861bd83b505f101d63d188e511de47c441f8074853300f414bc0f1009d09b6029808283df22b4503845f008207bc95641b9892a06e40f2417f8a6605fa12bc84104a712549a64175a3b211b2002c13f04a605d401e8005009e0e74338866f17323f2a0bac005027e05d4129c73b0d2e00f4002804f073a25bc23e93651032205c39d8697073a094c08fc4d7128601cc2de819b0fb21f2c0be85f7023d094e4b792b306c61a5c1ce832d080e243c2de84d7128601ca0bac03d009e0e745cc803d009e25bc1838253053619bc0ba86712345094e36686d682eb48443144035806a120a0aec0ef2015047e000811e82b7082432540f9a3c21d4a06bc2970e724abc32e833108aa1a5c07c85390a6a19dc06b8727266a1f5a002c03d000a050e39c851681bf1f4c2f887fe810f0a6c043921b0156056c0ae921c810f227c47382572449010e0769020800b03c401e80050086021c0a18fa0810f3ec409f8fbb04c603b47b280df087a39c47d4826d2631001601e80f1008604fc0a18175047e0014104808704a6098c67c40878ce24652002c29b0e76084410980870d2e4abc0028ebb1d5a4d841294005800a281c15084cb018e02a490d889f11ce091412bc16108e1021e1088213010e03860028a07093e0a8430d80e109d508fe10484be82eb45fc8a1825304c622748f880ed2632408475a80df8e7600140a2876101be0c4a0a1c04d01071cec2904043807a010c0a180f102ea3ec47dd808308ca39c2041ced104d2126410983bb01063e820bac0f10286010c01e823e81071cec34f839b06060c1c0f48891010605d211fc65d08ca31f40e5823f0cde3d1211fc1d7093208f404341d78cde46020e5c66f232106ee9b283028287010c39d81d6808700f4021813f01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x128405586d50b2216940d781ed1ea5101601a871b05f10f6620b8341068e34ec12f80ef0651079e44888a503ce1014122432981c240d41678eea851306340758109051203bc1a38d3b04be098413180e120463b8c167c39f09ae1572144c0eb052d0636075818d02120a9c14480f1009e10dc0c1832901de03844088529202e169421781db10ea403c24682cf1dbd0ca607780e120250a26075818d02120a5c070815c821303ac084819301e2013c075818d0ede060c1ec8341082e0d1c0d883fb0cda135c66e820d0c92217421b933d089e1eac345865505123d343cd85310cfe0ca21ecc0eb068e0fec3368d3b01ea098479f844f2049064e0758192855b0ab414b41a3821203ac0c1818d0946451415380f122be0fec21b804f0b4a113c24781db092a3cba084c4c102110636075855a821303ac0c1820f0ede0d1c0d88437267a33740e4820d0d164dbc3cd821107b216540c682fd0ad60c1c27581e7088a22442258b9f172a1532075c06301d60424281823909460d1c1fd8d3b25fe068a281c4a3067a4532075c1090a0608e4336834707f634ec97f80ea8a070424336833d22911296251915e891f128c8ae4405860e123a084c06309461014084823901e233741a383fb0d1634ec99e84d725fe0f641308263031a3bfc0cb8f50821303c466e8347041a217419e868b058e41cc99e84d707b2165447b8059021218b2202c405047203c43368cdd068e0fec9b78d3b25fe165447b82611dfa01643de440581e219b420285f300b233741a384d726de1d6c087c59511ee043c17e4405871a33741a3813500b6202c10683670a8d0dae077901e855b0adc34d833481c30d1c408933d01c1074e18383770809068e1308f48814b128c0528fbc81c34ccc0d18036808f011c07041838306074c1568fa901d23e741a380f101de34ec7ba82610b7d0ab625185ba83a7060c03b84a31f5619b47d7407780ee0ab20c1c4a30a06060c1b585bb226e018c8b080451d5a0a9c1a3843709ae34ec0e984a504be45a42b28f32894b45b489b917104c208a469d9169006b00d4252418386d6140c2dd82a70bfe15842d2860b00c64ccc022834710224cf426b820d1a7600dc108825f04c6060c17e838b052d060e99e8437060e0c640f3814b112221b48f088ff0aaa11bc28a848d05f2060a305d33300c60d1c408933d01e203bc01b804f2012068e1c581a28ac3018c89a806312860d1c0d884d70c9234ec0e9865504be15848b145ff8b7645044a18063068e06c426b86491a76074c32a825f22ee158617c8561090d16ee3eb8cdd086e1bf433b45858efe1dc4603450381d20daa107c347267a083c42e820d05660efc1a686ed05fa015c18c837086d7128c1b582ad0a060a9c1b582ad0b0a17fc8bc916522fa44fc26785a5053e03c407788dd009e407c13085ba8bff19b489d8de107f603c4130804f089e3cda156c437055916162ad85038a0645aa2adc5f3052d0cde34a839900ae0de419a825b11860acc21a8037066e4b0a1b5c4a300ee078c1b5913f068e0fec69d92ff04c23cea1b5c36b1bc209843368f3725fe0fea0f1c80b00b6078c1a3933d0ab51376078907e867b202c02d85f303c607cc26e9369068e0cf42adc20d0a8f0efc376449f868e0dc205ad27d0d2e0adc1cd824b016a146207dc0fb0e760e6c34f927900c1058e131816310724792167d33d059d121646588e4883b3dbc2278ed686e3083c09a8367029618d42c2878485e7165c6a391c282ef250c2434109821205da114c8c909321f7c42a892302c504ae134849b00d902963368fc0808f127c3a082290eb6117c09580470d0e02941794329888e0dc422242cf859e0be215fc05911590ab6221843d0cba4a643eb83850f3d060644c91e4827316c47f7406b80c601da012c523024a048c0c0813900d610740124031854e00c20c9ccc1052d058e13186b481d709847a240e781da424205ec5b121b100c601880bd0652190c15f80e701d62f6402784a30ab6128c1e3816f02c6064c1568f450a8e3d22156c5ab07060d042b488a5114647844ac8a990f721bac21e916a8327128c8c0866d2305058e8ce866d234103ae05e832901ce013c0b782bf21be436486784a317b20f1c86e85472179039e0188643065202f4989860500aa14942708745002a001c222844b090a058c0758193018204b414a820d0bfe08441568f27228e44dc21480e6865302f41948296817b02f40184607a29e3d2c1a091848bff42f48628f09019e435a156c2fb1a75071e30a81c680632f6415f860709460ca41e382ad20624034815902f204200c4027816f0a8d0ab619480310559151e2d583831006151c38884cb0dd20a5422285ff1935181e1948031052d18062d891d28bff19fc105445384c6114c95f45058a0a1a1a2fec7df116916c622185b08bef082486e45b18b62082407785f68be7015c1cc834719ba083415986ec8b6308242d8416984123fca018d2c102d20d1c0df803104190fee1a38cdd26de165441e82fc86530ca432a824c81771a8427080bb07f61faa1c3c5f30b9d01de3eb86df2532129c22884d700ee0e1a2e3c5c7059517ee1a280368bbf0ffc2ef436380ae0e6424b8b6d06c517de3368ff286771a5419d45e780222a722efc40d06720c6a208c6a1017209f4258835b082202522eec335178e) (ReplayFast.packedGroup 6 0x24ac1bb844f122e3c048598b83012242c2055c03d008a02ac856806301d342cc104850e815700f402290b90b4a42d421e90ab0a5221d49718f00812f198c055403d812e00f426d8488812f025c01e869b00c614cc14b4097807a12ac01e809700c60cfc2e9892b064219c425490d281c3199c2074097812e082407786711fe5025e0318297007a0cfc4958377089e082433890ed21863c4487185a5170500f604b80e1041200f427a40e1814a025c34b80e1007a1cec07480fb01e2013c1ce896f16da0cb420383c107e229142c888150ce203aa07dc097007a0a5c04b839d0e761a5c09f81bb102e047a074c097007a03c4077804f089e19c42d68ff2812f025c070867108ce03c4077804f01d2169407d844f02d103ee10480eb9e22433446690ea81d3082487640e18ce210f407784511fe502d638e868f095d02ae25b854525b5025e33880970153018c052c209091102669b1923b108d025e10490d280ef2dfc19a81f304e60b241d5814911ed01ce39b835480b3104c2318072808f1c74329869b17de09f4379814e808b011445c84a300b101162518077006606c41a388b921ba011c0318cdd18fa2044074815f052a437c85e831b008a412409a880d02de0262022c0e110220d1c0af831b21b6192432a8063036231f486f90cf218a337486e85a908d24cf40228943039200dc09b838b05ee0bf401583c10a76021486b87df191e1ed48ee408580c60b3c24340778946144403b804700660a9c042809701c24ce204bc4c1012e03bc0708fe8812f20441a3885d063603bc99e84d701c2250c01b814b178a04dc7fa838b10da187c2d2842f05fa01cc43a8fed077a0e7c76d40858a220a5c03bc063008d01662dd80478066011c7c4866d1f0d011e02380770066021402c8097017a43648628e93219e113c2678f090a36125406488e711ca486c42880a923ca0a5414f825f0fd242f204bc059010a01dc01980972192434466090e90b4a03bc09c8347089e21f478688cd21c9025e02c808500ee00cc2d8844f0be619b486690d321863a5478884cf053e163a02cc08500b217cc1a38cdd26de135c08740858066152c14b807700660d1c19e837125fe3374153820d10fa4dbc09a84d5078e1c5c2ca82fd0226021486c904921ba3c2485e8e9321be0324401838313e9021604b80850b99025e0789050810b03c48228e871de2414c82780c9100614a450940339172021405584a3068e03ac7d88183006633741068649052a084439880970b3e3e8420b81e726963eec2468404812f02ac04280a480671cec05580eb010a3ec40c180b51f42105c1a08fbb1da21e0c34880330cad0216055808501d6060c04b810909460d1c074914d082e0d0469d919501f63d2204bc4a301d602ac042810b054e060c8cd91a1068e3374267885d052a06348a683fb068234ec5ea80471e92097c04b418d808e083a085c2092305042625191828133107c1ba8584810b10dc042818301d602ac15381090ede03a4085834719ba0934408815f041a0a5432a8211031a064c20b83411a76079c12f934b091a4cf44a18405006e4dec7a1819d0131064e1a3820d0422057c4088cdd0362106c8a5933d01c200dc806857b07160c2c17e837f149a10d41e08719228d063666e8295068e03ac3b7804f02de04d42d58375031a161420f418d868e057c4088cdd026a0d9c01b876f06ea06c40558183031a451c0238227093e112c18c91e705fa3c9c1db82ce831b124c30683d323d2248c357844b0515042e8a78607082e0d1c8cb8d3b01f7097c1674085830603ac055810901f6162c20b818d010a1cc433081a0810b060c07580ab054e042407d858b06821dbc1e381930cda3d141a38cdd07f64dbc99e844f0b2a23dc1f481c9009e05bc17e83830b56042c04241938156064a07dc437030603ac05582a7021203ec0c6833701d602ac027866d068e337442e82b3026a0d9c01b83bf05fa03b418c902a832719b48ce40fb8c1a19b4491893f233a466455880fa831b19b48c84109868e042407491431a76097c13082631e7a0b3c8bf41098cda460207dc66d233a4664815845507de09a47a24097812e013a055c18301d602ac0c980fb0946063411c8341021207b476a85bd07f504260c180eb0156064c07d818d082e0d0408480f101de013c20e85a5068e057c4088d3b0636097c19481db01c2123417c8f66831b128c07580ab031a156c7d340fb84123ee407d8cdd056e3e7c1a38d3b04be09841318ecf059e3eca07dc66d1f6903e63988321092d02d6251873b00c20e6c05a869f0d0224f43b3875f01f502ae251818301d602ac0d781a3054e03e40f6c34101e203bc02781ed0b4a0d1c66e881102be083414a831b04220a2423b81e681f3060c07580ab035e068c1538239068203c4077804f03da16941a38cdd07f6083414a844f04223d5407c81e685133d5c227903c83db3d642e1929c834706bc055818301d6068c15384a3055a12942d283471022057c18d848f0a5203bc43a80f1202a16e479741af815603ac0d784a3068e34ec1308f4101e2013c22784bc835f02ac07581a301d2128c8a240ab886e060c0758109054e06341448417052e0d041ec834703623374126820d1a760a5432a821104be079c42d8b9f11fe4d2c5ca848d0896111c22285550ad6157c26584d90dfa)) (q (ReplayFast.packedGroup 6 0x4cfc3d3866f22d223c48b541af8132110c118847b06da0004337822d22d5026604c81af003a19c407782dd8412409a0d7c1af0132007416e80ef068203bc00e8671060203bc3378671003a1694055865f068e079c1aac20920750d1e1049036835f00741a381af041205821a3c099003a0b74077832706830824338903c866f0fd421043278a5219c417b88750b4a0c06104903e85ef082477642dd813208c400e80ef0ce20936104901e835f03bc04c40e7891a054a04cc231013206bc0078443003a039c8109031205a197c0fe86710cde40bc1808737205247243ef80ad1eca0c1c18b824d2552489412f837703f60c1411585fa849b124c452889d173e24744898c010d5e1d2422582dc81cf08c404c844305ee06bc1268443128a039a126c4430cbe2514338866f049a0d040f382d58412466a126c52f001e110c076909505aa424a0d7c443003a406407681ae8133110c04c86710412467a04cc44305ee0074221865f064e0cdc77290310ce219bc1809029049209943ef8fd908aa02644918925053621548f0883f1eca093496043378cbe110c29786710cde0cdc19e849510ea05d421388d510a623a41a08603238209949b184150072178a1a0c20923290cf61048f48866f14bc194849502ea132c10480b523350ca67a486111e890c9e1188443063719c418cc20922dd0c56028822c85ab1f7c16a83d683fb197c188822f03f90c06817861120550bde338810a85c7082475f42d5860e02b2124c31504910b3e156880085670c5c5e042ad83e208ac5e08036854f09bc1158800853b0c4401b42998a460e02145c5ab23cd0a26115880104fe0e9494f80c08363012c007892907321f8c41b84f3107606c41f180368507460c8ca902f0a7a424a0aec15d22850956000822c849b00049b18499129a0a5434693408467018c76185251ce908b60df87c509d20a62087c4d7021d056680b85812015043e0d383ab02b1007600e810e841f4cd428384c6821f070408741f3a33646442b686388383197c0a041b184de07ec1718254829f197c224413180ae09d41c785e0821f043c09886710cde018c439919a8263043c0318013040221cc316811d81e21b22087c01308f6197c08e81c1002607cc0a7831d036207fc187825f021e055433891a1232a124c13e844f2125043e0e0831d061e004c0ff825f036204c40878671235a46948e484931f9a054c8f192a8821f0c7418781b10ce2043c2d280ab01e2251484d410f8ce20c7418781c1234e02ac0788591214e043c4aa413181e204c2106d1e102a5053e0f981b1041a12fc08e831d061e053c2d2867122aa02ac8ae41f3823a07cc18e830e83e708b433881f3041e0474009843d063a06c40ff916f22ea45ec12f85a50a5a0e0c227907e845b19c421e81c110e645f2107c43d0ce221cc89f41e7850a079c18741f3887a19c44399164823b197c0d8811d03e6083c116805d00260c740ff825f03621254126823284fb0e0c2d5886e849b232c44e8901255219c484992c11f8108b610781b102a9083e107822d023a06c40e0824d04fa19c47ab427d8b4a004c0d880ab0ce23d440c18540849b19c47ac420f83e608b408e8013063a07fc12f8495041e004c18e81ff04be06c4119c495063a0704009866f119622749548243048219c41bb82951f9e46ac3a782d705f908b60d8822d0ce23d02116c1f3023a004c18e81ff03fa06c421e8201045a19c48c6800301e2046c02881831f72130c8c4877b0ac60a6c3ef849b176908b60d881c10a2d07ce0d884bf03e604740d8822d0ce23cba116c013063a07fc12f8495041a083e2d284850f4508360d881c10ce2457a0f9c1b1029f19c48a2411d887a04740d882d4823b10f40d8811d0ce23cea08ec1f3087a083400981b1023a19c4759814f01e2032414d907f0f3a060c8ba414f9f5e4b0426e411d80260c7408e814e841b10f40d8867122c907ce0d8843d0ce244fa0f6c5a510e9079e347871d0b95071e4688051037e154c0cd85cf0c26122c0e341c9893609941198596803b197c00e41c18cbe06ee009835e8363004c32641af928a41e20d1c69d268904c64a2811a824719c4240806322c90476332822d028a199400981ff061e047409182830546203c2fc85490afe070409840df81be1f6a0d0cc7d217d067e14e8702833b1a842ee418d80ae17620afc073052d025e1bd8621007501665c58530802b147400a818d012e016431a815e832b098444b81d4832703c42c34059802a01620c6c4b308c206520c1c0eb063a043c0ff82fd02df0d0c151416989960d820afc4910e3a16dc40d930e821f0c741c9810e829f0c74191882a8297018c8a441498cd605060758326827303c48cd40bb888602ea09bc41b0a8504d62218384823f18fc0cf41198e6e100a089c0451089043e07583f882131a4c08c40fb8e560c0207cc031215d03ae11781408067077c019403180620112068c26501a102ae29491dc807b00f40228f810412134203fc7310cce495a01ec03d0886011485786710bed00f6022803d097202ac0758045007a01fc3e490ac80ff03ac055846700fd03ae01e8045215202ac02280f1208202242d690ad216e13b409f90b08157011401e80eb015603c407c904081d700f402280ab01d642b403190b309b6143a075d0b92152169407890410e62) (q (ReplayFast.packedGroup 6 0x69e004866f034e06ac864843d0c0106ae0048671007a06ac21e8631219906ae004866f034e002401e893b2671069e01e844321b224ec86241a58c221c74347859a83470c5402740398012435c01e809b04723c2424a91e7198a180c2398039019d067e24a820c81bf001406f419186ee0c1c0c5c48305f905ae1308d0082b31e8c8f1884082af229444882611aaa15a2081c0511159037e18385cb04be040a06bc34f0bbe062a06ac0930e62467a049d19501b2466a047c009052d02363348325045e07e2026c27503690076026808c8013007409f800880c30c440b5401d803a0024021c73b03450076004801d0736010c18f87ec8087002439d801d0d3e010c1cd80df00c2023c04988251262185a049c00903560072047c73b0d3e010c1cd868106060c440fa815680c30f9c0304043862e2efa00ec04300124d5436b808f0012010c00e85ad0599023e0048043088600742d6847480870024221801d0086024c645808f01de03c47ed811b0b823f7a049c0d7008608240d24043803a110c0048043011e0c7c645847b0fda49540078377072a177c01b822b1002097c12188a510aa19c406a408f863e0ad435d82f502b21fcc3a887c30d7e0df4049803704562022021c0090412110c00e80d7109e023c02140d78012064492a800f000208249aa865f003a4acc4b7839d02fe0c440f883e50a0a00dc39380d7025a070c8fb4191801249540fe8209032204e401b41918cbe08ac0fd82ed0a09056639d8395068a0bfa09cc395068649ea06ac2831e91023e07690290b8240ba004c08f063e1cc400482a701aa09e44008bbf0fda08bc0c840d5811e0024153831f0cd21cc413587ed07220e2401b83690f52035443c41298cd203de3989256811f002422186710cde03dc04782790d2a19946898129247e06bc8cd41298cca1a5413c871d05f2172c40281ff0b6a00043f140f780121a8432f83a9029e088433786710886080403181390d91023e33880090886007407b808f0252056432f819f247e069600e86710349067e91f9093233e460c8d09195205e14bc2d591dc82b304a400480f7011e06c2094c00901ee023c00e8671088604a40ac8231040d056634d865f046248fc8b7412982520562047c01d011e19bc33884430402044409881430d362e6c8cd80ef2075050e0a18d1281ef0074004808f0cde19c422180f7033e069c0178008836319bc33884430d36069e0d381af81e219bc00e9274834f07cc8c0419f80a61f8c00e8399141503de004801d011e03dc0cf812981e200741188128833f110c017815881ef014c3f1839902220ccc0e280f704de0aa43f440f7806e03dc0fe8737002e12020acc66f046245aa0a8c5a51199053e02d87e30d4204445bf8143866a09bc1f480370fc20ce4961408f801e09dc02687e3011e194449485eb04b2053c1ea829c811f01343f18277001e0ea441b8ba50caa06c404782ef006e0e449ac883a81ef0e642798b6d117d038e1cc805702f9002607b80ef0012038c00e81428013018c00440e3801231ac0048443003a038c18f815102b219bc03184ad02e319c481d415182a2038e05780f7001205640cf801d088611a4031820101c605c4162866f00c640747b490391d023ba414d8529019203c421589dd1fba40cc07285090c8a069a0b8c66f09c2000403180f102e23f72071c01d088611a4031820126260b14337801d203a3da481c8e811dd214a414d80c901c5067e00480f702b203c400e80170cde018c3168fdc81c7277441780e2830f19c43378ec682e3171c0df84ff08890586349817082bb10ec94d843e82b303bc07bc00900c601d6221805d8ce219bc16a400988860074004815d00ba002400e80750e620c7c07b847b04d61fb4007837707b6058480b8edf0b4a056447580f112b23f4c3db82b30fba177c1c082ad006e148c400842f04fe403a0b0c0ef01ef110c004807504d60d2c25f40758012007403a80f702c203c44a28fd282c303bc03a40f780ea0174004801d01de0c9c80940999e5e184479540758012110c11f405d88860024118801d05bd002604c800900ba007418f813d02c1017604c800901de110c18f813d02a9002604c823100ba01d40c38009100209ac1b2831f0fda0f6c23d8731003a03dc07882ad1fc103de135831f0fda0ddc1ed847b0e6200742d280f101ee12543d188e511d647544ac87b70fba0a6421340f786ca003c1568ed8801309ac18f87ed07b600741db83a1063e1fb41bb825f0486229442a847b0012003c07b8eef1d0a125403691e524ba031c7b784cb035903de18f87ed06ee097c12188a523c209ac1ed847b001e16943a187a301ee3b9a0c3c075088600748188349063e1cc4221801d04023b9424a847b0002002413587ed1cfe0f6c0c3880106ca0ab47ec82490cde0364815418786ee3b94398825f076e090c92e88a50996215403691e5018e3d940608289030e4a7a03ac01d063e04f403a405d81de017207bc5df0545017604c8349035e026422180ed04120a4423d85df04d60c7c3f683db0e620b3c23d826b063e1fb41ed85df0e620acc01b820906ee002400086690886007412f83f305460bb41758243037a498c452846b10aa017424a925d00de132c07b870b033d06be07780990692026433487310462110c1008f3308f6002475681af1f52) (ReplayFast.packedGroup 6 0x70c7c841b588863e4429481ed1d9603bc7af800d253a110c0da8f908163221c05841c381de3d7a058c4431f223e6439881c31f1e19b47ca833f1f26124c23e84ab0d363e6c7c5815311ca47548d78f5f125621f41bb80b10e86098c01e41c584123e640e1c0630a4106f6083865b12560c8435384a8836b03c47b941ab8446092a0aec1ab036a005c0ae41b5835601147cb843d1ed603bc0768fbf00723df439e83631f49057600483af1f2d047e08f815c835706ac7cb81b500723e920dac4431f7e06d476983ef09e106d60d58f970ce23f340da80631f6e134c7d641b586b206ae22181ab1f7d06c6111821d04f21a5411d8827035f0fb40fc41ab808a03bc2bb8f6a834f0024002803c834b19940dd41a386e608da0cfc8b90061029607880a4832f3e340648f14832b157c0cb419381de3fe204ec05b013905660ac905c831f0024002826d007900b6016825b04ba09ec155409d8216027415b824704b90626139858d02fd061e078911c82cf16c4859415981e2446209cc139062504ee0778ff682172f6402240c180a20302066c0312151025e04b80cc821319dc0e68729081a19d2081c0f11fa1037e078905481b703c426440d581de400a05cc0ef200902ce82d80a581da3ff2016c389072200b204ac2bb031e04ea043c00900f73fe4077910080eb03bc88e405581de401a024c35b021212c405c93850be2025420880db016500e6337867100720804024805500ea01ec10982090b3a0a6c0b5884901e203bc364844f207501ee03a8055009219bc33882010412061c07880ef0d9240ec5de81ee80eb01d402ac0490ce200e402a8087014a082403180050472035414d888504be040c19f868f01b2196438e8035073e1b4c06f807a82070fdc00480f101de013c227903681ab018c00480f101de013c2278f6c814b00e4024808700aa19bc3388005088608e41048fc10536221412f826301aa4654049873f0d1e196438e80350af1021e02a80630ce2002404382090326018c00480f101de013c2278e82810f01540318671088600241048ebf1f82460c5038bbd0996021c027405580c619c4002844300aa106c0818213014a0824085826102d6079414d88911f72067c7e7410b80c63b5414d8943110a097c13180291ea21a3c24340a58ce202947e091831e920a6c399410380aa018c338810301de0824085826102b207bc7b68167204d05660028eb91cee3b242d2829b02b1059e12992a882170bdc0f78e6a8207015403186710886040c39b8fc123063d2414d82568207018c02a84430012036417d810302ae21545cf810b061245fa085c66f093604ac211842709f215cc22688c1126e186417382030c55040e004844305f63b4479e8f4326c24aa202ac67100aa084c08180ef0412042c0b5829b1f5e10f47b6410b85ee10f479d410380aa084c0318671088602947e081951e910296109800500121cdc06c82fb2632059c446837723824a3495483071f623f0c7dd82251da10156338805501de08240528eb303de407a052c43d08ca3a0a02ac67108860694104846522dd012633786710072040c024806309c2015429280a52606068c01c81030092018c2708525014a01549818188814b11142258213003619bc2218201014a042c07882090d9211642e3410b80123d148c882fb0187126c55540a58cde080403a80a502d603c414a820905961b22052c7d71e6d0126081866f0ce200e405280c300924c0c0858189034703bc1aa4189800a110c00481890d95042e06180492606084c33880050f8a112c08580ef01520d1c5bc82dc82171f142258671000a110c0858209232a02a632c80a88217084c2218b790215030e109866f0ce2080406182091092251c8c540c38012068c10986710886030c39b9183128e3d22061c2130036110c00480d905f64c640b3888d06ee47041828241052a0b5a052c039020619bc05280492606030c0d391f91925069e22191f922d5030e0528049260619c406180ef23f20932061c6710412110c49d916e814b084c3378671000a110c00480a500ea030c130816701e203bc1bb804f0412071c81d40c38cde080479b845110910296109801b0012068c4fd8005014a09840b58167052a0ddc16b83050caa1cdc47980c28207026c33780390206018c27084450896069c0d580ef140e3a0432180630cde08cc73482630936033c1018c0c835713840318a070fae3aba0d3c66f0886281c75e41038072069c08180ef0c862d6433882091d05040e3378671001206ac33e80f101de013c0818354835706bc33781b1030e3adc0d58e68836300240d1c0f1034506be0d780492606017c07791f9056106be3378009035e03c4077804f051e040c33e901c835f0024078804f00a208241168186834f19c401c81a716b206920d3c66f0886069c0d781b10cfa1b2c0d591808363110c33e8f44835f19c42218eb51d7e39940d5c3090e6e055a0d3c443034e19f4232916a834f110c75e893b1d59069622182e281af06fc16581ad01ae21f2054c9fb09d20692052c44312763cca01cc009015200240528671001200f401c80492606069c004803d01de18c47f941a7801200f422183308073069c3388009007a00e431890d28073110c004803d0f8a112c01c81ab23ce169c0d141ab807a18c478840398012433c86e81330071)))) (q (q (ReplayFast.packedGroup 6 0x3bc28a8555088e112c65584251ff105e62d288fb238223a40a98471091a132c15040c78afa113c22187948183196401e864302ce1a3c38e80d913f613a42c188df0e0a05ec1f5406586960192050c00f050a1be2034c1ad088a1434034406d899601b412080c701420a54060803e80a301442a94173801210f4196408d811a1cc41c982cf08f504a60b98209025240120b9c4431ffa124c7f18209200a05cc055846f23d2005433688e508961cc4800878f0cb647c422292570dee3fdc34382631b9105ce2218ffd08ce169c2d2804f200e13b43668ff68253110c7fe8493083603c47e889451dba19b48009355200e054c21788e50a461fdc48e838102521f7455e8116828f22bc34240c59e3209a488c869504be106c104911f00ea19b488d865902ed01d610480c5223d019e880803b089e1b3496883991e32448407c892b092a01d40b181470e6e4a341e8830700ce44620b1c25f04d2344c34a9118828f447c184866d1122248c88d81e903ca115418382110316446205fc0511232308c154817310d602fa08dc6970e11045e08d81170275046e03182090d9d045e08d90a90026045c0a2c47b0029046e08d843d21dd046e01d849500be110c879811b21fa16940f6815303b6148c47580150bd22564398892b06421dac092c3770d85046e22190f3027e43d402c811b002a12ac21686ce823714a407892d703ba415208bc03b088643cc32f811721de14a40f681bb21f9045e00983de81a7234402881bf035a0b2c0bc82e507ba0ee401b87ef01a625bc80340d3837e06b416582e507ba01440bc83b9006e051c19c85d480cb1cdc1308883060a0c1c1bb806503d101de87e81572171009632f8182802b110c88e80f120c2005485a80ef20060c744b7913100ee034c88387571e3e12540a988eb11fa23948ea885111ce21342d28013258200fc0ec8337028a3a84064802480ef01dc89580630075034e221911d01de10f4801401580ee44ac0698443223a03bc8018117002a441a08bc07521f2110c88e80ef200603c4830844f1e3e098410480772256018c01d80d30612251c44888a5042207a40c8856881ab0c240ab40d38886447406a807521f201dc8958063007644941318de5087a441c24980d31e3e045c2f782430c1a046c44883a303d1046e3998263092617bc12183cb0c1a251c4918217042a1acc92684f709de331208bc0d31e3e01dc89580630076449421e9107092601d487c82631bce3794306934d128e2244120824303d2040616883cb07460d5c46340d388864474006929d01a501de104811a80eb01dc08090610d9a015c1cc844300ea168401f4075820241849678209225e110c88e807700760e6402b892900ea42d408b91070cda44ac34d80ef200622b400687971d423c7c0168309092a44944918592822f110c88e81e101a901d60e080748203110c0c3407780ee01d6801844300e901de1f7811700ee040478f411b8cda44ba03bd12500ee045e221911c80ef0cec78f80ef2006040489286a100c61814078807720c1040603186a500be070430283fd033a034e0789060818b018c2a8405988fe098c2b8403b836600ec02c90fe807700ec2ec80d307321624398844f0189034e4958588818b43c416180c5215a106c78b832104c2045c0f98211020100ee01d9112818b110c88680d3222603bc06240d3836600ee2c4803b036503160e38ffa80b310f42c4403b807642b400980588077082401d8059824a176201dc03b087a43fc29485d9000e3a64006843d0c963c5c87f86dd01b210e488787b101a643c201dc43d21fe14a439f86550ca61cdc39d80f1222e046c092844f0002001c78b8e9902c600fc325803b0bfa443a01dc4d703be05dc05a825f0b6e13940cd803b091a060201dc71d0da203141e2817d01c60164317803a82c709543254125887a43fc294873f2582058c0fd896f089e19543298737222a07bc9678e99024a42b40c1866d03a5049688a92c1024a00fa0fdc43d21fe058c2278f17092e0c0c87883770392443c10480d90c95058e94e843d21fe0c7485683070a52058c78b90ff0412445496790f104c219b496b911101b21ec20b1c43d21fe0c7485692c1007e14a439f86550ca61cdc39d844f222a07bc74c92cf024b04943369110824b43c478b826121fe445c88984d702c605dc05a871d0b6e066c0fd87c10da204942ab9277036d07ee24685f50e964b5a0b1cf17221e1ec43ef816283eb196c92b41b388864432080c65b0122192c15a8101036507ce78b824321fe443c3d881c90bde001c74c41d3a1e23c5c87f910f0f62034c29185292226074c2958ffa83a7004c19540d384ca178c21388d510a647049a091e50482165c069861907962fca0a0c0ef02823fea0e3c01308f504f609e81d31731071688684932231070e1e99146836b1ac42d981e882bb1eac1a940b1843e290c0fc403f838e3e340e28f8f0162057401f81b51f3500fe0e38f8d08863e44058815d0a5207cc7af81c3038a3e3c0d2803d01e23dcc4b786cd060e3e2c01f844f1d95070e2218f910386110c7c881c51f1e071c7c68f93016205740788f73015616947cd86cd1f1625bc183839d0b2214a49b58955007a00fc76540b1838e3e342218f9101de02c47af41f3888603bc7c841f18e560ad417a8bc112de1ff20e3c43d0886) (q (ReplayFast.packedGroup 6 0x47c448e80511ffe09a45a186b30422029a028c0ef000501061da85e70bb6000a00cc3b50bce020401d800309321564005c3991252015c34a8379093a48fc689833502fe09cc1f484cd09220b22001c443010200ec00c80030bce3c6424c91190d2a198c91f800b20b614cc04284912235002e221800a8007006400185af0105000e22180190bce3c64040803b002e03e40018e9b0016416c0b18051007e479442888e51a3e11b2005c43d0149000e00c85e70886115c00588ab01ae000c0208ffc80a30e6403488d100a2139c1c34019802e110c07c8239010201ec00c816d1e32019c456805303dd019e040803b092a110c7fe80a520b60e640b183091126224400a80f303d1006600b844301f208e4040807b0076019c7fe80a501ae416c00c86cd125215f4104801d2232447c306893f0cda2ac488d80f70029019e2218e9b0472020403d803b00ce0fbc82d8f19018a12549a5889103d207941838519003a1aa414586f111c9005e221823903be044400b800d03823ff200bc0170222110c0a48ffd01e24b3c7e8411181de110c06480ef0222003c06b41118d3600bc07780f50886029482d81310286044206bc0f508860294967905a81a7113c8024081888602040f180748193446c05fc66d0412447a042c66d247e447a040c0850101025610f8146810b14440428030810302041cc80f10412025205dd1230cda449a04ec0f1012b018c36440818d560a4c170825f012a0204302809d03d20c1c3df8063059102762ba8731002a02742948891173e23fc2138b95091a112c0e7859125c2128204ec17900b6078435080ef0cba018c800923f0139025602d823903be099c00640818a2208e401e809502ce0af40064077889e39ea022c045034e020401d860900ed020602281a7007e00f43e480890e7643cc82d826102ae029442a8b9f23ca108c09c8e9b08960f0a03bc045034e00f402f873b01aa43cc28c8307018a07a202acf19089e3ff200ec4430003000489080ef087a401a000d12100aa442c00090b9002600740a240018176113c79181df000200ec00e801512561cc41cc830900ed009600980248003032487e808109c202fc0008443224201ac88580d30a56401c00e801501e2035c83240c988864484035910b003a005435080f10a66419205fd31301024b9c87e408180d6442c05f8f2301023a9401f80c900c644b414f842b2252110c89080f1021e4192040c443224201ac88580d30a56401c15f808081a7007400a814f003a005405f8f2301a644cc0979129093609a426288b4803b110c89080bf0a5200720a7d0b9088644840a7847a817f110c05f40b5a45a02d2016c69b005902a609f80a8830319940d8417d801212220a0c0090075047e04d803c803b44841049133003a00ec069c0630cda44b200ec209226603c483280ef08363c8c24a88cd084e19b42c888d5225a214c474846d0996281c22280d3016a3a94225803f2252047c8e1801c817f02fc890411fa00e08248998b9511aa19b4429912d00c600ec0789065089e3c8c3c688cd0996164450380d3016a3a9401f88c9225102fe07780f1200e113c83240bba24202060789064803b43f4006c113003a014c040800d16e64c3408f803b0d421aac270895d017e020c05d411f9156004c98685db1156004c0178053092a047c3aa83770282020c455814f802601520a0c5a502a6076c475801512b21b0407787b9200a200c800411f8d2a046607780da801b044c040801d115600bc0b390b3001a3c0408f803b092a046434f90b90b4a19b40ed90b707c2005208cc053005e1d5412c82a92166059c3368119216d047e302801c81030074040811f0c0a00ea08fc11f0d4a1a54455802f02ce0034780849504da42e42d281db002a159c219411f915600bc0b3800d1e021254859826d217216940ed91e70cda005422590b70d7a111206dc1291ffd020645581f704f24c34017826d010248fc302803b026e195c398801503b61694896866d2265007601e80db0039020632a8251049e020206dc27904ee03c407781c11fa23ffc494814f0252050200ec03d003a036c01d81c101e203bc7e881291a263ffc32a886681b7053c0e080da803b007401e411382f201ee8778209221200ec221910100f60704078905700ae0e6408f87970d2a00b4336910480f7110c03d4097846e044c200809682f7169c29e84990bc9047e85586cd0732442c0c99103089e24ac78a935b002a09a40a987df2469039e88480e7023e00ea0bcc11f0412442208fc66d00c64412073d10909da442a063c499044a24d417940c1a00202763369004810b087432f805b0d4206c4111809d041e021441381af0d5502161118685048e22bc157404b87fe103416080968023113c09f84430d1e0cfc32c80150c22031c65587f70022235446d91c111d2039c8808ffd0096123425a81e70182224c12f808481cf113c221833f19561fdc00888d511d2470446d80630076031c32c813f01de401c073804a8023031c19f844f027e0044054803e8097484c227844300c600ec09f804b01de401c2d289e10541012e00a8ffd05f2079c12f92bf01f10046221804b1152026c008801502f244047fe864f023e109a0bcc063007605e402a411f8896123432c82f9044e175c0f382810345004633184bb0022047a0bcc5a502f2) (ReplayFast.packedGroup 6 0x2e7c42a826100c60084012849b006a2e541e780650cae1a4c05d4035805609840ab8855173e009424d802100c6112c0788065088e1b240ca80ba804b108c8f2844b072e00fa010c4430056004c07a80f9004a416c02a80350076018c15f808922363a6c00e866d223e1cdc08381bd02ae446400a8855173e126c3ef812b0846008426f40358886004c07c80f5004a416c02a802b01aa110c00980f9005603d4012905b00aa00d401f821b22361254022801d089e001439b8731002a07bc0258e9b0452446201ac44301ea009482d8055089e004c07c802b01aa19543298085062a446a012c443002603e401580251e32098401a803b092a09f4000873b01a900d62218074804b190c01292ff00750096221814d002600ac0028209223e19b488d8025067e04fc01a80b500962ce42208070804b110c23380f922320714276826300d1004e104844300ee0c74009802b01ea197c0dd81ff003a097c04580630076009478c8055061e416c0e2827c804b0c74009865f0376007423d801501ea169407881db015602540128016812b3bcc187905c811701dc424808b089e047203bc01300ee00ec031808b10e618b404e408b8886446c3368873223d01de221801308f6005418e802b092a01dc33281a5015a07fc00e825f02a2232c88f88e501d619b423682a302d2446a03bc4430056004c18e807712de4dac1bb81c902b101de221801308f6005418e802b003a054488c81c906ee21ec2218467087a017c261802b092a004c23d831d000a197c50a81ff06461dec26b825f05d2210c9a682fd0a92090c2d185ed06b900ae002843d01ea01dc0bc803b012a415c22792d90412442433691050056004c057831d08f6197c9aa8a1525823a5c0ff8015003a1ebc0cb80252206130c3bd808a805710f403b8209221219b488280f5012a415c96c844f02f200ec0898005005642ac13080970e761cc404c80a9013f07bc0254099888600541e6801d0076440c14684c309321f7c29b8b70812f42ac884866d220a036488180e70b4a089449a8b82812b10f400280f1005501de21e80050cde01dc01c853880ef001401c80768057110c8808039226d0016221843d000619c40028319000610f401584670412048a015c09500060024078802a812b000c21e805d84121202002c3ef0886000c3388005067a110c02e802f0d36018c0028003012a19c4337843d0412460c7e081ef092a3afc11e8213012646540dc865304be05da02ec443000a0174001400580060024078800500c600ae34d804f00ae0e6419a8d1305721e5c155802b069e0664961812d024e038c3b28120800b03c400280030ce219bc04b82092141025e30283fd00060024087819c800b03c40018009009e056c0018095000a19c43378209109246ac1cc85a5125623348d44095800619bc004843d007a00bc3218605219205f478684d321a102467898081889e037a03bc0f5087a119c04b8094805300a404a808100ee026419091cb0ce219bc398809122b6457c06c81f081230c8422786710cde1cc40048201013e02443678f2b0d76148c0f6409f8642113c261809f03e2455204fc5a512560c84227842f0926148c14687310cb607c43b590c31e5e18ec1348b70813319c4337901109fa4052014c0950012020403b802920123f9423c8005202e10bc807866f0ce2404409990148053113c01480978ce2082489f4029805219c4104915c8053002429480971e060014798842f00523ca433786710131025e2948009092a23340f684270b2219bc33888d71236025c002840b0341025e269915e812b110c04a900900f643ba04ac443010201dc04a8ff7006210dc80984791982405c2d281ed01563b7c050900e812b110c22780950062020a04ac44f063a212c041c1171e250206221900d010201ec8794081888644dc8a18077201a113c7938495001242f4002866f229219c48a6873701b215bc8a3828d098610a421681c30ff22dda03bc4430102110c03b823f21e501de07880768103027c221807b8aee00c203bd0550012013a034c27d003900ce019803e80b705bc135404b8cb21c7402580970a0901263ef86b0805b1814001802d008219bc2218076805b000c10083fd005a012402d86a116fe0e640c48334805b000c100860507fa18143508003001208040168b7f066a01a40ce402d805a110c020807781da03bc847406980d209c444482c880d3000c10083fd0d4200245bf8335033a4b0c138883d0591019e13480ff01fa07a42cc854e80a303b4020404d81de0106001866f000608240b8402d8cde000e0288003008206040348827005a0d44020800304460604028821d009a14140338728805b00b40584069808206ac001404d8006010410e8223009a0d32033c6450a160572028c65f0083042c001402d8cbe0254457875d06a50066052804e802f124c09b844f1ffd003678e844f2001002e03b8e608007020400b800b009e03c4001400b8006005c11c800b007a003401783b502cd002e02b8003010200ec11c86cd12520e6400e800b00f6006424a80410d2a15f491f8f2101de19b476e8f1d0f2e00b2020c081007608e4005807b07321b3400e80190926000c09b844f0ab10066040803b0006169407781db002a127449580da80170ed42f386cd003a000c040803b0082002c00c815311ca))) (q (ReplayFast.packedGroup 6 0x4e03180050059003610484430026000c0068213002e22440028671205e05948cf40178886000c0aa8443173e000c00980050cde19c4365902f233e32942978093232a109c3298047092a0ca2009c4430e62000c0fa81d70886127439881f50006004c24981ca8027110c398847d001a006c20d80030012080400980fb05e2112c22d842311b6484c00f80050761004e221873103ea1b2c001400d8886000c004803d005e001405e400b803a003400285c5000a0074004813b075e00140148009001e002c11192cd104e0f8c009802502c2149403182c70e4a09fc39a8418802700a40048013001e002c96682230cbe001420d801708b200ac00c933b0946102403193730a0900ae077801c8053001400e800d0b89009600e8013083603bc00c401d8886003485e80091b7243ca009c4430026003485e800921e622f489b40138026001416c8443001a08c40664013801a00243378013217d0036104844303be00c400384bf088603bc0ef8031000e00140064019a01600a4804400d8ce2082480a4007800e0032008d0010cda041c802400d80220064077800c80231cc4012400d8032015400e81df006603c402782090022003433680d31e41004610480030152004402581ef1db9009600c80ef0cb600cc478800500ca400200ec01901de007400180051fed007600e8007007600640158025067e005407788cd067e00147fc86630c221242012c019000e00ac01d8261004a132c0228841114a47843d1800501de1f5c7fc404584c2001c01d802500321bbc0224025803211c48f08005004a1cdc07780c0808b00149a9402b807616940154007800e018c00c810701de0014060400780c6001c891866d00890076003801901de007200cc443003201d401d40198886006488080072232082402c911b067e124202cc443017d006622180c90886001400190f303be016478c8467000e4464008801880b3110c130849500b2055c42a8b9f00de109c00280fd1ff90166221849504c21cc400a889300b10156221800700aa04fc88c405581de04fc019c007003b00147ff40078886001c00e9101000a064a00ec6a503be00cc035805f003a000c32e843d01e24a6409a804f0212073439b92af05b64acc351401d8412017c035803b0066005402a82630cba1f5c63e86770996007438787df0b4a1ac463a847080bf110c035803b0066005402a826301ba10f43eb8f191ffa132c28092be8067082403c873100aa098c0ef8067006647e4034802500e247848028f2100d600ec02f849902a60072038c6670cae1a9400184a7127600ec27686a280d3110c88f866d1276446a033c4430e62199c02a8067223e19b488d806318fa038406e803b003a3a6c0638f1880cf01e405c806700d600ea033c0550e62098c0ef84ed003a169401291e11a3e11c202fc03b23f20454790817b009d0156221800321e6001409d40078886001c00180551e2643cc07780811fed0156002805501de017c081805480bf0014003805f025200ec031800d00cb19b4104900480bf03bc02ac44300aa1cc439d8015003a114c02cc0051ff9015622180550076018c88d866d027a447a02ac2630c1a009644888a51af1001e221849b03be000c29a805f004a00140058007111a23540f48427060e1fc439f8055124a20fc2b483770fd9015644681e903ca0d5c24d88d5084e108c42386b3075a30dc49c88b700ce0c32003c49b10a6470448a934103a2153c12085690d66492427d82d3074e0f2c00385c9181a0d5c926400789364d0416984fb0c3224b449b88b111820a948e18007089a2e7c2b98426804b017c352849b0006016400580550076034442a8b9f0256108c0128427089613e42b98397089a00fc471829f262a032c44d816b113a08648f8835703d1015624d860d269a248c0518840808b0824893402b827e0072010c18f231d005e22180310446082c22288070775004e01e802f09d21f5c85d400b8886000c04190f2800f229444881d50a7e15a40808840800b110c03d80070072110c003866f000a002c031814b00263cac22780f10719004e0158005000e0024337800b0766018c36780131d56084c00b8fa3123e041c8a8401780120ecc03183970a4a112c8a888d90185004e15f80b68017001c338802b000a10f407a802904124512003c443000a001c87981170121001e0098045000e00f43218f00800f0114003803b004200ac009800501ea0154005873b0e6e1cc400a80f103b6013c227801710920c5404f400b800a00ac0098021000e0154022800a80ab110c01d80f50b4e16940278001089e472c4b7813f002a0c1c02c801700f9002e01d843d0056001407a80f10412013c2278849062a03644a181ef051a016478d84c3002e0394005860d23d2272444885d0808b001c01d80210056004c24a8035008a00f40ab8b9f23c2109c28987a2808b00ac0108007007600d402f801301aa03a40788315208100d639d8731003a054400a40078056004c0318007007a42cc32183970a4a3c0422590b1019e126c13286e30351001e03180210056001c39d87370e62007400a8529006a21242fe80f10176043c3644035889e0272003d2ff000e018c1048848800f008402f8157173e00d40228007262607ba022c06300563a7c336851f1d463a740de849b240e005201ac02b02ae) (q (ReplayFast.packedGroup 5 0x110c009800f0282002403180110a4614ac3f890010cd20c7c086866d0f424012008c003001e05040318009002a03bc76e900100223ffc24d8427173e034200ac00f18d60502007c009001e005400280ef1dba03c44a28fd0802b1694004815103da1e8c00a852311d600d418f838112b20494181400f8886001400480b30886002400280170fee005400783070032251478c40198006110c1bf9119092a21d4213817511aa235c26591c112361d343d98245052a1bbc1bd911a801f110c0048017002a003c332830f1e321254213817511a6235442688532382110c00184cb00123c6400c825f00d900662218009015e3a6c78c81ff03f2084411584451242112c01381ad007d003e0018443000a00247fe91190fbe329446a8915108e24bc78c825f001e20b200bc443000600140048ffd06920c7c78c87ed092a0ddc076905b002e44649a68596802f0c7c3f6873100c2016c0464013800a110c006803109c5003601c8002801708e4001c00d0016000c0048013002e1a6c0318019000a19c400d804f00e60daa00dc0f10033110c00580030026003418d40178016000c009800d00b9004e005843d00260134232800b0006004c21e8017011e000c3388009005e00f403f869b087a063c0398d1304be03bc741903d207e4c642488677111a40dc38789150091004e221800b000610f400b818f0012004c027892900321a6c017807f0fca344c01e825f0ce240bc8cf91a1092219dc18591950e1e1f7c0da40198886006424b839916da0a1c00180091252006c08286ca8037002421e840f040204d40b984070e521e1c5aa40198886000c39b86ca8027110c0058003087a004c07680230e6e0612009c43d00a10036005800d0032004c2218003001200f4029802f115a013405e40138026006400d801f041205b4001818f0012001433880f1009e0084077801d207e1cc40a8903c8043000c33880050db5007e1048003003e19c425e401f831a22b200ec057087222b4020401b888605b40018209000a19c4365845d23063d24817869b0f1e117c184919f046a224429391948033006422180030ce20b8a00cc00300120014338801301e2013c49480ef00821f94741401780c600b2006c00b001a005c34d801a802f000c006801700320014338801b005e10c200dc005009900660018009023e084c04d80170026063c006801b040200143388019009e0e6468983350a66097c14a82e103ca222c446888f112a245448d8205065e0bf418383bd18e220f401b82c906de0074010918d079206dc8c4401d81de40f481f81b708aa40da00cc0f10019005e0098003001a00240af400d801a) (ReplayFast.packedGroup 3 0x3400180070001000e0cf81df00030034002803d0002000c21e893b02cd001600082670b5e0002001c443117a00c2000c0131b72000400980050886021a000c4430026002400780010006010c0a040038026003c002800b0006002408c400b8886002409f80008007110c00480010022110c0018009007600147fe92550e7607ac88c81c5002a3c64261826500160c7c49e934d2401002e001800b0886446478c8265000a1fc423481750bc62dbc265870f0dc24a7c08d911a802b110c00480ed128a416a008c4430012010c000400f802600442218009001e01d40a04011800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41102 : (runProg 6 (evenMask 217) (s41102,get4 s41102 0) p41102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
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
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h75 h89 h99 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41102 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3211,Z7223,(R u65 Z20 65)⟩,⟨Z936,Z4871,Z936,Z936⟩,⟨(R u96 Z1645 96),Z5686,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6476,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z286,Z3462,Z7452,Z286⟩,⟨Z1137,Z5083,Z1137,Z1137⟩,⟨Z1912,Z5843,Z1912,Z1912⟩,⟨(R u116 Z2674 116),Z6760,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z471,Z3708,Z7590,Z471⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5265,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2064 112),Z6064,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2828,Z6946,Z2828,Z2828⟩⟩,⟨⟨Z671,Z4742,Z7799,Z671⟩,⟨Z1482,Z5486,Z1482,Z1482⟩,⟨(R u112 Z2273 112),Z6312,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3022 u57 57),Z7082,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩⟩,⟨⟨⟨Z160,Z3260,Z7265,Z160⟩,⟨Z1018,Z4903,Z1018,Z1018⟩,⟨(R (R Z1734 u2 2) u33 33),Z5728,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2435 112),Z6564,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z310,Z3521,Z7484,Z310⟩,⟨Z1165,Z5140,Z1165,Z1165⟩,⟨Z1950,Z5868,Z1950,Z1950⟩,⟨(R u113 Z2726 113),Z6815,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u73 73),Z3814,Z7617,(R Z508 u73 73)⟩,⟨(R u89 Z1343 89),Z5305,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6110,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u116 Z2873 116),Z6969,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z714,Z4763,Z7832,Z714⟩,⟨Z1516,Z5534,Z1516,Z1516⟩,⟨Z2310,Z6348,Z2310,Z2310⟩,⟨(R u116 Z3080 116),Z7111,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3331,Z7398,(R Z189 u67 67)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4961,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u99 Z1796 99),Z5759,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2479 112),Z6646,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3613,Z7509,(R Z349 u67 67)⟩,⟨Z1195,Z5183,Z1195,Z1195⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨Z2770,Z6868,Z2770,Z2770⟩⟩,⟨⟨(R Z590 u11 11),Z3849,Z7651,(R Z590 u11 11)⟩,⟨(R u89 Z1397 89),Z5388,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨Z2958,Z7014,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z762 75),Z4794,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1558 96),Z5564,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,Z6396,Z2333,Z2333⟩,⟨Z3138,Z7156,Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z261,Z3394,Z7420,Z261⟩,⟨Z1101,Z5053,Z1101,Z1101⟩,⟨(R u116 Z1856 116),Z5810,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2553 113),Z6718,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z392,Z3658,Z7558,Z392⟩,⟨(R u96 Z1229 96),Z5221,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u99 Z2016 99),Z6020,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u51 Z2793 51),Z6907,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u9 Z637 9),Z3874,Z7741,(R u9 Z637 9)⟩,⟨(R u32 Z1432 32),Z5456,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2226 99),Z6206,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2991,Z7041,Z2991,Z2991⟩⟩,⟨⟨Z894,Z4822,Z894,Z894⟩,⟨(R u96 Z1602 96),Z5621,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z6435,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3164,Z7201,Z3164,Z3164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3225,Z7228,(R u65 Z64 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z4878,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5700,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6486,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z291,Z3488,Z7465,Z291⟩,⟨Z1142,Z5093,Z1142,Z1142⟩,⟨(R Z1922 u97 97),Z5848,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6783,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z496,Z3735,Z7595,Z496⟩,⟨Z1325,Z5277,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z6076,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2836 u115 115),Z6952,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z679,Z4751,Z7810,Z679⟩,⟨(R u89 Z1497 89),Z5492,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2281 112),Z6324,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3037,Z7093,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u48 (R u32 Z3274 32) 48),Z7273,(R (R Z165 u2 2) u3 3)⟩,⟨(R u116 Z1025 116),Z4912,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1749,Z5735,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6610,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3527,Z7489,(R (R Z323 u3 3) u5 5)⟩,⟨Z1177,Z5146,Z1177,Z1177⟩,⟨Z1956,Z5872,Z1956,Z1956⟩,⟨Z2749,Z6822,Z2749,Z2749⟩⟩,⟨⟨(R u75 Z545 75),Z3824,Z7626,(R u75 Z545 75)⟩,⟨Z1351,Z5310,Z1351,Z1351⟩,⟨Z2144,Z6118,Z2144,Z2144⟩,⟨Z2890,Z6977,Z2890,Z2890⟩⟩,⟨⟨Z720,Z4768,Z7849,Z720⟩,⟨(R u32 Z1523 32),Z5541,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,Z6356,Z2314,Z2314⟩,⟨(R u116 Z3093 116),Z7130,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3339,Z7404,(R u65 Z221 65)⟩,⟨Z1071,Z4971,Z1071,Z1071⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5792,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2483 112),Z6678,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z354,Z3617,Z7527,Z354⟩,⟨Z1199,Z5189,Z1199,Z1199⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨Z2775,Z6883,Z2775,Z2775⟩⟩,⟨⟨(R u75 Z595 75),Z3859,Z7669,(R u75 Z595 75)⟩,⟨(R u89 Z1401 89),Z5422,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2183,Z6162,Z2183,Z2183⟩,⟨(R (R Z2968 u50 50) u57 57),Z7020,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z768 75),Z4804,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1573 32),Z5579,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨Z3146,Z7167,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3403,Z7426,(R (R Z268 u2 2) u5 5)⟩,⟨Z1114,Z5059,Z1114,Z1114⟩,⟨Z1873,Z5814,Z1873,Z1873⟩,⟨(R u113 Z2557 113),Z6727,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z404,Z3665,Z7563,Z404⟩,⟨(R u96 Z1238 96),Z5231,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u99 Z2022 99),Z6032,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2797,Z6913,Z2797,Z2797⟩⟩,⟨⟨Z652,Z3878,Z7749,Z652⟩,⟨(R u96 Z1446 96),Z5464,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2232 99),Z6220,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2996,Z7049,Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4848,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1606 96),Z5645,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z6440,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3180,Z7207,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3235,Z7234,(R u65 Z68 65)⟩,⟨Z989,Z4887,Z989,Z989⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6540,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z295,Z3495,Z7471,Z295⟩,⟨Z1146,Z5103,Z1146,Z1146⟩,⟨Z1929,Z5858,Z1929,Z1929⟩,⟨(R u113 Z2712 113),Z6796,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z500,Z3759,Z7608,Z500⟩,⟨(R u89 Z1335 89),Z5284,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,Z6088,Z2083,Z2083⟩,⟨Z2843,Z6957,Z2843,Z2843⟩⟩,⟨⟨Z694,Z4755,Z7823,Z694⟩,⟨(R u89 Z1503 89),Z5502,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2295,Z6336,Z2295,Z2295⟩,⟨(R Z3047 u115 115),Z7100,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩⟩,⟨⟨⟨Z181,(R u112 (R u96 Z3300 96) 112),Z7277,Z181⟩,⟨(R u116 Z1031 116),Z4932,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1755,Z5745,Z1755,Z1755⟩,⟨(R u48 Z2471 48),Z6622,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z335,Z3536,Z7496,Z335⟩,⟨Z1184,Z5161,Z1184,Z1184⟩,⟨Z1960,Z5895,Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),Z6845,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3828,Z7631,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5322,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2159,Z6130,Z2159,Z2159⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6981,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z738,Z4775,Z738,Z738⟩,⟨(R u32 Z1534 32),Z5554,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,Z6372,Z2319,Z2319⟩,⟨Z3109,Z7145,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3372,Z7409,(R u65 Z231 65)⟩,⟨Z1078,Z5007,Z1078,Z1078⟩,⟨(R u99 Z1845 99),Z5798,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2507 113),Z6692,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z360,Z3632,Z7542,Z360⟩,⟨(R u32 Z1206 32),Z5203,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1997,Z5984,Z1997,Z1997⟩,⟨Z2781,Z6894,Z2781,Z2781⟩⟩,⟨⟨Z621,Z3863,Z7678,Z621⟩,⟨(R u75 Z1406 75),Z5429,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨Z2978,Z7029,Z2978,Z2978⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4811,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z5583,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,Z6420,Z2343,Z2343⟩,⟨Z3152,Z7189,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z275,Z3437,Z7431,Z275⟩,⟨Z1124,Z5065,Z1124,Z1124⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5830,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6741,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3672,Z7570,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1245 96),Z5243,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6044,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,Z6932,Z2807,Z2807⟩⟩,⟨⟨Z659,Z3884,Z7753,Z659⟩,⟨(R u96 Z1456 96),Z5476,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z6232,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u51 Z3004 51),Z7068,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z923,Z4854,Z923,Z923⟩,⟨(R u32 Z1628 32),Z5650,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z6448,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3189,Z7212,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3252,Z7250,Z87⟩,⟨(R Z1014 u52 52),Z4896,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1658 96),Z5721,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6554,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z299,Z3514,Z7480,Z299⟩,⟨Z1159,Z5111,Z1159,Z1159⟩,⟨Z1934,Z5864,Z1934,Z1934⟩,⟨(R u113 Z2719 113),Z6810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3763,Z7613,Z504⟩,⟨(R u89 Z1339 89),Z5293,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2121,Z6098,Z2121,Z2121⟩,⟨(R Z2865 u52 52),Z6964,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z703,Z4759,Z7827,Z703⟩,⟨(R u89 Z1509 89),Z5507,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2305,Z6342,Z2305,Z2305⟩,⟨Z3052,Z7105,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z185,Z3318,Z7287,Z185⟩,⟨Z1042,Z4938,Z1042,Z1042⟩,⟨(R Z1759 u97 97),Z5750,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2475 112),Z6636,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z342,Z3572,Z7500,Z342⟩,⟨Z1189,Z5171,Z1189,Z1189⟩,⟨Z1968,Z5942,Z1968,Z1968⟩,⟨Z2763,Z6861,Z2763,Z2763⟩⟩,⟨⟨Z565,Z3832,Z7647,Z565⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5362,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2170,Z6142,Z2170,Z2170⟩,⟨(R u113 Z2936 113),Z6998,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z747 u11 11),Z4783,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1548 96),Z5559,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩,⟨(R (R Z3131 u53 53) u57 57),Z7150,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3384,Z7415,(R u65 Z238 65)⟩,⟨(R Z1091 u81 81),Z5027,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5803,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6704,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z379,Z3639,Z7548,Z379⟩,⟨(R u32 Z1216 32),Z5215,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u99 Z2009 99),Z6002,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2785,Z6902,Z2785,Z2785⟩⟩,⟨⟨Z628,Z3870,Z7683,Z628⟩,⟨(R u32 Z1425 32),Z5442,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2217 99),Z6188,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2987,Z7036,Z2987,Z2987⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4817,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1582 32),Z5597,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2347,Z6430,Z2347,Z2347⟩,⟨Z3156,Z7195,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z282,Z3455,Z7446,Z282⟩,⟨Z1128,Z5071,Z1128,Z1128⟩,⟨Z1905,Z5834,Z1905,Z1905⟩,⟨(R u116 Z2670 116),Z6747,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u9 Z462 9),Z3697,Z7575,(R u9 Z462 9)⟩,⟨(R u89 Z1287 89),Z5259,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2048 48),Z6052,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2821,Z6939,Z2821,Z2821⟩⟩,⟨⟨(R Z666 u73 73),Z4735,Z7764,(R Z666 u73 73)⟩,⟨Z1475,Z5480,Z1475,Z1475⟩,⟨(R u48 Z2259 48),Z6300,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u51 Z3008 51),Z7077,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z931 u81 81),Z4863,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1636 32),Z5671,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z6464,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3206,Z7217,Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3222,Z7224,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u51 Z943 51),Z4872,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1646 96),Z5688,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6478,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z287,Z3463,Z7461,Z287⟩,⟨Z1139,Z5088,Z1139,Z1139⟩,⟨(R Z1918 u97 97),Z5844,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6762,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z472,Z3713,Z7592,Z472⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5266,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),Z6070,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2833,Z6947,Z2833,Z2833⟩⟩,⟨⟨Z676,Z4746,Z7801,Z676⟩,⟨Z1486,Z5487,Z1486,Z1486⟩,⟨(R u112 Z2274 112),Z6318,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3031,Z7085,Z3031,Z3031⟩⟩⟩,⟨⟨⟨Z161,Z3261,Z7267,Z161⟩,⟨(R u116 Z1019 116),Z4904,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5730,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6568,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z320,Z3522,Z7485,Z320⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨Z1953,Z5869,Z1953,Z1953⟩,⟨Z2731,Z6816,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u73 73),Z3816,Z7623,(R Z509 u73 73)⟩,⟨Z1347,Z5306,Z1347,Z1347⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨(R u116 Z2878 116),Z6970,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z715,Z4764,Z7844,Z715⟩,⟨(R u32 Z1520 32),Z5537,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2311,Z6350,Z2311,Z2311⟩,⟨(R u116 Z3086 116),Z7114,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3333,Z7399,(R Z190 u67 67)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4963,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5760,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2480 112),Z6648,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3614,Z7510,(R Z351 u67 67)⟩,⟨Z1196,Z5184,Z1196,Z1196⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨Z2771,Z6874,Z2771,Z2771⟩⟩,⟨⟨Z591,Z3853,Z7660,Z591⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5389,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2179,Z6156,Z2179,Z2179⟩,⟨Z2959,Z7017,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z763 75),Z4799,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1559 96),Z5565,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,Z6398,Z2334,Z2334⟩,⟨Z3140,Z7157,Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z262,Z3395,Z7421,Z262⟩,⟨Z1102,Z5054,Z1102,Z1102⟩,⟨(R u116 Z1858 116),Z5811,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2554 113),Z6721,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z400,Z3660,Z7559,Z400⟩,⟨(R u96 Z1232 96),Z5224,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z6022,Z2019,Z2019⟩,⟨(R u51 Z2794 51),Z6909,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z646,Z3875,Z7743,Z646⟩,⟨(R u96 Z1440 96),Z5459,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2228 75),Z6208,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2993,Z7043,Z2993,Z2993⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4825,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1603 96),Z5624,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z6436,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3165,Z7202,Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3226,Z7230,(R u65 Z65 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4879,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5701,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6488,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z292,Z3489,Z7466,Z292⟩,⟨Z1143,Z5097,Z1143,Z1143⟩,⟨(R Z1923 u97 97),Z5849,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6785,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z497,Z3741,Z7596,Z497⟩,⟨Z1327,Z5280,Z1327,Z1327⟩,⟨(R u112 Z2073 112),Z6082,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2838 u115 115),Z6954,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z680,Z4752,Z7813,Z680⟩,⟨(R u89 Z1498 89),Z5493,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2285 112),Z6330,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3038,Z7095,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z178,(R u48 (R u32 Z3280 32) 48),Z7274,Z178⟩,⟨(R u116 Z1028 116),Z4916,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1750,Z5737,Z1750,Z1750⟩,⟨(R u48 Z2461 48),Z6612,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3528,Z7491,(R (R Z326 u3 3) u5 5)⟩,⟨Z1178,Z5147,Z1178,Z1178⟩,⟨Z1957,Z5874,Z1957,Z1957⟩,⟨Z2750,Z6825,Z2750,Z2750⟩⟩,⟨⟨(R u75 Z548 75),Z3825,Z7627,(R u75 Z548 75)⟩,⟨Z1353,Z5312,Z1353,Z1353⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨(R u113 Z2921 113),Z6978,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z721,Z4769,Z7851,Z721⟩,⟨(R u32 Z1531 32),Z5550,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z6362,Z2315,Z2315⟩,⟨Z3101,Z7133,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3341,Z7406,(R u65 Z225 65)⟩,⟨Z1072,Z4978,Z1072,Z1072⟩,⟨Z1818,Z5794,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6680,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z356,Z3618,Z7528,Z356⟩,⟨Z1200,Z5191,Z1200,Z1200⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨Z2776,Z6888,Z2776,Z2776⟩⟩,⟨⟨Z617,Z3860,Z7670,Z617⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5423,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2184,Z6164,Z2184,Z2184⟩,⟨(R (R Z2970 u50 50) u57 57),Z7021,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z774,Z4805,Z774,Z774⟩,⟨(R u32 Z1574 32),Z5580,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,Z6410,Z2340,Z2340⟩,⟨Z3147,Z7168,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3432,Z7427,(R (R Z269 u2 2) u5 5)⟩,⟨Z1119,Z5060,Z1119,Z1119⟩,⟨(R (R Z1892 u33 33) u53 53),Z5815,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2558 113),Z6729,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z405,Z3666,Z7564,Z405⟩,⟨(R u96 Z1241 96),Z5233,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z6034,Z2027,Z2027⟩,⟨(R u51 Z2804 51),Z6914,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z653,Z3879,Z7750,Z653⟩,⟨(R u96 Z1450 96),Z5468,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 (R u75 Z2233 75) 99),Z6224,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨Z2997,Z7050,Z2997,Z2997⟩⟩,⟨⟨Z920,Z4850,Z920,Z920⟩,⟨(R u96 Z1607 96),Z5646,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z6442,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3181,Z7208,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3236,Z7235,(R u65 Z69 65)⟩,⟨Z992,Z4888,Z992,Z992⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6544,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z296,Z3496,Z7472,Z296⟩,⟨Z1147,Z5106,Z1147,Z1147⟩,⟨Z1930,Z5859,Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6799,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z3760,Z7609,Z501⟩,⟨(R u89 Z1336 89),Z5287,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u9 Z2090 9),Z6092,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2844,Z6959,Z2844,Z2844⟩⟩,⟨⟨Z695,Z4756,Z7824,Z695⟩,⟨(R u89 Z1504 89),Z5504,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2300,Z6338,Z2300,Z2300⟩,⟨(R Z3049 u115 115),Z7102,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩⟩,⟨⟨⟨Z182,(R u112 (R u96 Z3306 96) 112),Z7283,Z182⟩,⟨(R u116 Z1034 116),Z4933,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1756,Z5746,Z1756,Z1756⟩,⟨(R u112 Z2472 112),Z6624,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z336,Z3564,Z7497,Z336⟩,⟨Z1185,Z5163,Z1185,Z1185⟩,⟨Z1962,Z5907,Z1962,Z1962⟩,⟨(R (R Z2757 u50 50) u53 53),Z6846,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3829,Z7632,(R u75 (R Z561 u73 73) 75)⟩,⟨(R Z1382 u25 25),Z5332,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2162,Z6132,Z2162,Z2162⟩,⟨(R u113 Z2930 113),Z6994,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z739,Z4776,Z739,Z739⟩,⟨(R u32 Z1535 32),Z5555,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z6374,Z2326,Z2326⟩,⟨Z3115,Z7147,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3375,Z7410,(R u65 Z232 65)⟩,⟨Z1082,Z5010,Z1082,Z1082⟩,⟨(R u99 Z1846 99),Z5799,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2508 113),Z6694,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z365,Z3633,Z7544,Z365⟩,⟨(R u32 Z1209 32),Z5208,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2002 u35 35),Z5990,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2782,Z6898,Z2782,Z2782⟩⟩,⟨⟨Z622,Z3864,Z7679,Z622⟩,⟨(R u32 Z1419 32),Z5430,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2188,Z6182,Z2188,Z2188⟩,⟨Z2979,Z7030,Z2979,Z2979⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4812,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z5584,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6421,Z2344,Z2344⟩,⟨Z3153,Z7190,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z276,Z3451,Z7432,Z276⟩,⟨Z1125,Z5066,Z1125,Z1125⟩,⟨Z1899,Z5831,Z1899,Z1899⟩,⟨(R u116 Z2666 116),Z6743,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z3675,Z7571,(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z6046,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2811 u53 53),Z6933,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z660,Z3885,Z7760,Z660⟩,⟨(R u96 Z1457 96),Z5477,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z6294,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3005,Z7069,Z3005,Z3005⟩⟩,⟨⟨Z926,Z4857,Z926,Z926⟩,⟨(R u32 Z1629 32),Z5652,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z6454,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3191,Z7213,Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3254,Z7252,Z141⟩,⟨(R Z1015 u52 52),Z4897,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6556,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z300,Z3515,Z7481,Z300⟩,⟨Z1160,Z5114,Z1160,Z1160⟩,⟨Z1943,Z5865,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6811,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z3764,Z7614,Z505⟩,⟨(R u89 Z1340 89),Z5298,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2130 u97 97),Z6100,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2866 u52 52),Z6966,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z704,Z4760,Z7828,Z704⟩,⟨(R u89 Z1510 89),Z5508,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2306,Z6343,Z2306,Z2306⟩,⟨Z3075,Z7106,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z186,Z3322,Z7288,Z186⟩,⟨Z1044,Z4952,Z1044,Z1044⟩,⟨(R Z1761 u97 97),Z5751,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2476 112),Z6638,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z346,Z3575,Z7502,Z346⟩,⟨Z1190,Z5173,Z1190,Z1190⟩,⟨Z1969,Z5951,Z1969,Z1969⟩,⟨Z2764,Z6864,Z2764,Z2764⟩⟩,⟨⟨Z579,Z3842,Z7648,Z579⟩,⟨(R u89 Z1390 89),Z5364,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2171,Z6144,Z2171,Z2171⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6999,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z748,Z4784,Z748,Z748⟩,⟨(R u96 Z1549 96),Z5561,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,Z6388,Z2330,Z2330⟩,⟨Z3132,Z7153,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3388,Z7416,(R u65 Z239 65)⟩,⟨(R Z1093 u81 81),Z5028,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5805,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6708,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z380,Z3641,Z7549,Z380⟩,⟨(R u32 Z1218 32),Z5217,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2010 99),Z6004,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2786,Z6903,Z2786,Z2786⟩⟩,⟨⟨(R u9 Z630 9),Z3871,Z7684,(R u9 Z630 9)⟩,⟨(R u32 Z1426 32),Z5453,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2219 75),Z6196,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2988,Z7038,Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4818,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1599 96),Z5603,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z6432,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3157,Z7197,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z283,Z3456,Z7448,Z283⟩,⟨Z1130,Z5072,Z1130,Z1130⟩,⟨Z1906,Z5836,Z1906,Z1906⟩,⟨(R u116 Z2671 116),Z6751,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u9 Z465 9),Z3701,Z7576,(R u9 Z465 9)⟩,⟨(R u89 Z1293 89),Z5260,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2050 48),Z6054,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2822,Z6941,Z2822,Z2822⟩⟩,⟨⟨(R Z667 u73 73),Z4736,Z7766,(R Z667 u73 73)⟩,⟨Z1476,Z5481,Z1476,Z1476⟩,⟨(R u48 Z2260 48),Z6302,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3009,Z7078,Z3009,Z3009⟩⟩,⟨⟨(R Z932 u81 81),Z4867,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1642 32),Z5676,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),Z6466,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3207,Z7219,Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3223,Z7225,(R u65 Z62 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4874,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1647 96),Z5692,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6480,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z289,Z3465,Z7463,Z289⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨(R Z1919 u97 97),Z5845,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6763,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z475,Z3716,Z7593,Z475⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5267,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6072,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2834 u115 115),Z6949,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z677,Z4749,Z7802,Z677⟩,⟨(R Z1489 u25 25),Z5489,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2275 112),Z6320,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3032,Z7088,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3262,Z7268,(R (R Z163 u2 2) u3 3)⟩,⟨(R u116 Z1022 116),Z4906,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5731,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6602,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3524,Z7486,(R (R Z321 u3 3) u5 5)⟩,⟨Z1173,Z5144,Z1173,Z1173⟩,⟨Z1954,Z5870,Z1954,Z1954⟩,⟨Z2734,Z6817,Z2734,Z2734⟩⟩,⟨⟨(R Z510 u73 73),Z3817,Z7624,(R Z510 u73 73)⟩,⟨Z1348,Z5308,Z1348,Z1348⟩,⟨Z2138,Z6114,Z2138,Z2138⟩,⟨(R u116 Z2879 116),Z6972,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z716,Z4766,Z7846,Z716⟩,⟨(R u32 Z1521 32),Z5538,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,Z6352,Z2312,Z2312⟩,⟨(R u116 Z3087 116),Z7115,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3335,Z7401,(R Z191 u67 67)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4964,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5785,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2481 112),Z6652,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3615,Z7524,(R Z352 u67 67)⟩,⟨Z1197,Z5185,Z1197,Z1197⟩,⟨Z1974,Z5964,Z1974,Z1974⟩,⟨Z2773,Z6875,Z2773,Z2773⟩⟩,⟨⟨(R u75 Z593 75),Z3854,Z7665,(R u75 Z593 75)⟩,⟨(R u89 Z1399 89),Z5414,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2180,Z6158,Z2180,Z2180⟩,⟨Z2962,Z7018,Z2962,Z2962⟩⟩,⟨⟨Z764,Z4802,Z764,Z764⟩,⟨(R u96 Z1560 96),Z5571,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z6400,Z2335,Z2335⟩,⟨Z3141,Z7164,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z263,Z3397,Z7422,Z263⟩,⟨Z1105,Z5056,Z1105,Z1105⟩,⟨(R u116 Z1860 116),Z5812,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2555 113),Z6724,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z401,Z3661,Z7561,Z401⟩,⟨(R u96 Z1235 96),Z5227,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 Z2020 99),Z6024,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2795,Z6910,Z2795,Z2795⟩⟩,⟨⟨Z647,Z3876,Z7746,Z647⟩,⟨(R u96 Z1444 96),Z5462,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2229 99),Z6216,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2994,Z7046,Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4827,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1604 96),Z5636,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z6437,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3166,Z7203,Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3228,Z7231,(R u65 Z66 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4881,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5704,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6492,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z293,Z3491,Z7469,Z293⟩,⟨Z1144,Z5100,Z1144,Z1144⟩,⟨Z1924,Z5850,Z1924,Z1924⟩,⟨(R u116 Z2680 116),Z6786,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z498,Z3756,Z7605,Z498⟩,⟨(R Z1330 u25 25),Z5281,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2074 112),Z6084,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2839 u115 115),Z6955,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z692,Z4753,Z7815,Z692⟩,⟨(R u89 Z1499 89),Z5499,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),Z6332,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3044,Z7097,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z179,(R u48 (R u32 Z3283 32) 48),Z7275,Z179⟩,⟨Z1029,Z4920,Z1029,Z1029⟩,⟨Z1751,Z5743,Z1751,Z1751⟩,⟨(R u48 Z2462 48),Z6616,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z329,Z3531,Z7493,Z329⟩,⟨Z1180,Z5148,Z1180,Z1180⟩,⟨Z1958,Z5879,Z1958,Z1958⟩,⟨Z2754,Z6841,Z2754,Z2754⟩⟩,⟨⟨(R u75 Z557 75),Z3826,Z7629,(R u75 Z557 75)⟩,⟨Z1359,Z5313,Z1359,Z1359⟩,⟨Z2146,Z6122,Z2146,Z2146⟩,⟨(R u113 Z2924 113),Z6979,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z723,Z4770,Z7852,Z723⟩,⟨(R u32 Z1532 32),Z5551,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2317,Z6364,Z2317,Z2317⟩,⟨Z3105,Z7134,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3352,Z7407,(R u65 Z226 65)⟩,⟨Z1076,Z5001,Z1076,Z1076⟩,⟨(R (R Z1843 u35 35) u52 52),Z5795,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2485 112),Z6684,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z357,Z3619,Z7529,Z357⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨Z1992,Z5980,Z1992,Z1992⟩,⟨Z2777,Z6891,Z2777,Z2777⟩⟩,⟨⟨Z618,Z3861,Z7671,Z618⟩,⟨(R u75 Z1403 75),Z5424,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2185,Z6168,Z2185,Z2185⟩,⟨(R (R Z2971 u50 50) u57 57),Z7027,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z4806,Z777,Z777⟩,⟨(R u32 Z1575 32),Z5581,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,Z6412,Z2341,Z2341⟩,⟨Z3150,Z7170,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3433,Z7429,(R (R Z270 u2 2) u5 5)⟩,⟨Z1121,Z5062,Z1121,Z1121⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5816,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6736,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3668,Z7566,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1242 96),Z5234,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z6036,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u51 Z2805 51),Z6915,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z654,Z3880,Z7751,Z654⟩,⟨(R u96 Z1451 96),Z5473,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z6226,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨Z2998,Z7051,Z2998,Z2998⟩⟩,⟨⟨Z921,Z4851,Z921,Z921⟩,⟨(R u96 Z1608 96),Z5648,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),Z6444,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3182,Z7210,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3248,Z7236,(R u65 Z70 65)⟩,⟨Z1001,Z4893,Z1001,Z1001⟩,⟨(R u96 Z1656 96),Z5712,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6550,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z297,Z3500,Z7473,Z297⟩,⟨Z1148,Z5107,Z1148,Z1148⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨(R u113 Z2714 113),Z6804,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z3761,Z7610,Z502⟩,⟨(R u89 Z1337 89),Z5288,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6094,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2861 u52 52),Z6961,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z697,Z4757,Z7825,Z697⟩,⟨(R u89 Z1505 89),Z5505,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2301,Z6340,Z2301,Z2301⟩,⟨(R Z3050 u115 115),Z7103,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨Z183,(R u112 (R u96 Z3309 96) 112),Z7284,Z183⟩,⟨(R u116 Z1035 116),Z4935,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1757,Z5748,Z1757,Z1757⟩,⟨(R u112 Z2473 112),Z6628,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z340,Z3566,Z7498,Z340⟩,⟨Z1186,Z5164,Z1186,Z1186⟩,⟨Z1966,Z5934,Z1966,Z1966⟩,⟨(R (R Z2759 u50 50) u53 53),Z6856,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3830,Z7644,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5333,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2164,Z6138,Z2164,Z2164⟩,⟨(R u113 Z2933 113),Z6996,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z740,Z4779,Z740,Z740⟩,⟨(R u96 Z1546 96),Z5557,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z6376,Z2327,Z2327⟩,⟨Z3121,Z7148,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3378,Z7411,(R u65 Z233 65)⟩,⟨(R Z1089 u81 81),Z5024,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5800,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u113 Z2515 113),Z6696,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z377,Z3635,Z7545,Z377⟩,⟨(R u32 Z1210 32),Z5211,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2004 99),Z5992,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2783,Z6899,Z2783,Z2783⟩⟩,⟨⟨(R u9 Z624 9),Z3866,Z7680,(R u9 Z624 9)⟩,⟨(R u32 Z1420 32),Z5440,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨Z2984,Z7032,Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4815,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),Z5585,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2345,Z6422,Z2345,Z2345⟩,⟨Z3154,Z7192,Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z277,Z3452,Z7433,Z277⟩,⟨Z1126,Z5068,Z1126,Z1126⟩,⟨Z1900,Z5832,Z1900,Z1900⟩,⟨(R u116 Z2667 116),Z6744,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z459,Z3677,Z7573,Z459⟩,⟨(R u89 Z1281 89),Z5256,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2045 48),Z6048,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2815,Z6934,Z2815,Z2815⟩⟩,⟨⟨Z664,Z3886,Z7761,Z664⟩,⟨(R u96 Z1458 96),Z5478,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z6296,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3006,Z7072,Z3006,Z3006⟩⟩,⟨⟨Z927,Z4858,Z927,Z927⟩,⟨(R u32 Z1632 32),Z5658,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),Z6456,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3193,Z7214,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3255,Z7253,Z158⟩,⟨Z1016,Z4900,Z1016,Z1016⟩,⟨Z1723,Z5724,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6560,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z308,Z3517,Z7482,Z308⟩,⟨Z1161,Z5137,Z1161,Z1161⟩,⟨Z1946,Z5866,Z1946,Z1946⟩,⟨(R u113 Z2724 113),Z6813,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z506 u73 73),Z3810,Z7615,(R Z506 u73 73)⟩,⟨(R u89 Z1341 89),Z5303,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6102,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u116 Z2867 116),Z6967,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z705,Z4761,Z7829,Z705⟩,⟨(R u89 Z1511 89),Z5520,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2307,Z6344,Z2307,Z2307⟩,⟨(R Z3077 u52 52),Z7108,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨Z187,Z3326,Z7290,Z187⟩,⟨(R (R Z1063 u5 5) u17 17),Z4955,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1762 u97 97),Z5752,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2477 112),Z6640,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3589,Z7505,(R Z347 u67 67)⟩,⟨Z1192,Z5177,Z1192,Z1192⟩,⟨Z1970,Z5956,Z1970,Z1970⟩,⟨Z2768,Z6865,Z2768,Z2768⟩⟩,⟨⟨Z581,Z3847,Z7649,Z581⟩,⟨(R u75 Z1394 75),Z5368,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2172,Z6150,Z2172,Z2172⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7009,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z749 u11 11),Z4785,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1556 96),Z5562,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2331,Z6392,Z2331,Z2331⟩,⟨Z3133,Z7154,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z244,Z3392,Z7418,Z244⟩,⟨(R Z1094 u81 81),Z5049,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u99 Z1853 99),Z5807,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6710,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z385,Z3654,Z7550,Z385⟩,⟨(R u32 Z1219 32),Z5218,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2014 99),Z6012,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2787,Z6904,Z2787,Z2787⟩⟩,⟨⟨(R u9 Z631 9),Z3872,Z7685,(R u9 Z631 9)⟩,⟨(R u32 Z1430 32),Z5454,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u99 Z2223 99),Z6202,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2989,Z7039,Z2989,Z2989⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4819,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1600 96),Z5607,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z6433,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3158,Z7198,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z284,Z3458,Z7449,Z284⟩,⟨Z1131,Z5073,Z1131,Z1131⟩,⟨Z1907,Z5837,Z1907,Z1907⟩,⟨(R u116 Z2672 116),Z6754,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u9 Z466 9),Z3703,Z7577,(R u9 Z466 9)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5263,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),Z6056,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2823,Z6942,Z2823,Z2823⟩⟩,⟨⟨(R Z669 u73 73),Z4737,Z7768,(R Z669 u73 73)⟩,⟨Z1480,Z5483,Z1480,Z1480⟩,⟨(R u48 Z2261 48),Z6304,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u51 Z3016 51),Z7079,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z933 u81 81),Z4868,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1643 96),Z5678,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),Z6468,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3208,Z7220,Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3224,Z7226,(R u65 Z63 65)⟩,⟨Z967,Z4875,Z967,Z967⟩,⟨(R u96 Z1649 96),Z5699,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z6484,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z290,Z3467,Z7464,Z290⟩,⟨Z1141,Z5092,Z1141,Z1141⟩,⟨(R Z1920 u97 97),Z5846,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6779,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z478,Z3733,Z7594,Z478⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6074,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2835 u115 115),Z6951,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z678,Z4750,Z7809,Z678⟩,⟨Z1490,Z5490,Z1490,Z1490⟩,⟨(R u112 Z2279 112),Z6322,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3035,Z7091,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3264,Z7270,(R (R Z164 u2 2) u3 3)⟩,⟨(R u116 Z1024 116),Z4910,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5733,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z6604,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3525,Z7488,(R (R Z322 u3 3) u5 5)⟩,⟨Z1175,Z5145,Z1175,Z1175⟩,⟨Z1955,Z5871,Z1955,Z1955⟩,⟨Z2748,Z6819,Z2748,Z2748⟩⟩,⟨⟨(R u75 Z544 75),Z3823,Z7625,(R u75 Z544 75)⟩,⟨Z1350,Z5309,Z1350,Z1350⟩,⟨Z2141,Z6116,Z2141,Z2141⟩,⟨(R u116 Z2885 116),Z6975,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z719,Z4767,Z7848,Z719⟩,⟨(R u32 Z1522 32),Z5540,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,Z6354,Z2313,Z2313⟩,⟨(R u116 Z3092 116),Z7116,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3337,Z7403,(R Z192 u67 67)⟩,⟨Z1070,Z4966,Z1070,Z1070⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5788,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2482 112),Z6676,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z353,Z3616,Z7526,Z353⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨Z2774,Z6879,Z2774,Z2774⟩⟩,⟨⟨(R u75 Z594 75),Z3858,Z7668,(R u75 Z594 75)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5417,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2182,Z6160,Z2182,Z2182⟩,⟨Z2965,Z7019,Z2965,Z2965⟩⟩,⟨⟨Z765,Z4803,Z765,Z765⟩,⟨(R u96 Z1561 96),Z5577,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,Z6402,Z2338,Z2338⟩,⟨Z3144,Z7165,Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z267,Z3399,Z7424,Z267⟩,⟨Z1112,Z5058,Z1112,Z1112⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨(R u113 Z2556 113),Z6726,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z403,Z3663,Z7562,Z403⟩,⟨(R u96 Z1236 96),Z5230,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 Z2021 99),Z6026,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2796,Z6912,Z2796,Z2796⟩⟩,⟨⟨Z648,Z3877,Z7747,Z648⟩,⟨(R u96 Z1445 96),Z5463,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z6218,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z2995,Z7048,Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4837,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1605 96),Z5637,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z6439,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3179,Z7205,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3234,Z7233,(R u65 Z67 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4884,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5705,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6538,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z294,Z3493,Z7470,Z294⟩,⟨Z1145,Z5101,Z1145,Z1145⟩,⟨Z1925,Z5852,Z1925,Z1925⟩,⟨(R u113 Z2708 113),Z6788,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,Z3758,Z7607,Z499⟩,⟨Z1333,Z5283,Z1333,Z1333⟩,⟨(R u112 Z2076 112),Z6086,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z6956,Z2840,Z2840⟩⟩,⟨⟨Z693,Z4754,Z7817,Z693⟩,⟨Z1500,Z5501,Z1500,Z1500⟩,⟨(R u112 Z2287 112),Z6334,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3046 u115 115),Z7099,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩⟩,⟨⟨⟨Z180,(R u48 (R u32 Z3284 32) 48),Z7276,Z180⟩,⟨(R u116 Z1030 116),Z4926,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1753,Z5744,Z1753,Z1753⟩,⟨(R u48 Z2465 48),Z6620,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z330,Z3533,Z7494,Z330⟩,⟨Z1181,Z5160,Z1181,Z1181⟩,⟨Z1959,Z5882,Z1959,Z1959⟩,⟨(R (R Z2755 u50 50) u53 53),Z6844,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3827,Z7630,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1360,Z5318,Z1360,Z1360⟩,⟨Z2156,Z6124,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6980,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨(R u32 Z1533 32),Z5552,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2318,Z6370,Z2318,Z2318⟩,⟨Z3108,Z7135,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3359,Z7408,(R u65 Z227 65)⟩,⟨Z1077,Z5003,Z1077,Z1077⟩,⟨(R Z1844 u52 52),Z5797,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2487 112),Z6688,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z359,Z3620,Z7539,Z359⟩,⟨(R u32 Z1203 32),Z5193,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z5982,Z1993,Z1993⟩,⟨Z2780,Z6893,Z2780,Z2780⟩⟩,⟨⟨(R u9 Z619 9),Z3862,Z7672,(R u9 Z619 9)⟩,⟨Z1404,Z5427,Z1404,Z1404⟩,⟨Z2186,Z6174,Z2186,Z2186⟩,⟨Z2976,Z7028,Z2976,Z2976⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4808,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5582,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨Z3151,Z7172,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3434,Z7430,(R (R Z272 u2 2) u5 5)⟩,⟨Z1122,Z5064,Z1122,Z1122⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5819,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6740,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3670,Z7568,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6042,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u51 Z2806 51),Z6916,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z658,Z3881,Z7752,Z658⟩,⟨(R u96 Z1452 96),Z5474,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6228,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2999,Z7052,Z2999,Z2999⟩⟩,⟨⟨Z922,Z4852,Z922,Z922⟩,⟨(R u32 Z1627 32),Z5649,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),Z6446,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3184,Z7211,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3251,Z7237,(R u65 Z71 65)⟩,⟨Z1003,Z4894,Z1003,Z1003⟩,⟨(R u96 Z1657 96),Z5720,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z6552,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z298,Z3510,Z7479,Z298⟩,⟨Z1149,Z5110,Z1149,Z1149⟩,⟨Z1932,Z5862,Z1932,Z1932⟩,⟨(R u113 Z2718 113),Z6808,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z503,Z3762,Z7611,Z503⟩,⟨(R u89 Z1338 89),Z5290,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2110,Z6096,Z2110,Z2110⟩,⟨Z2864,Z6963,Z2864,Z2864⟩⟩,⟨⟨Z702,Z4758,Z7826,Z702⟩,⟨Z1507,Z5506,Z1507,Z1507⟩,⟨Z2303,Z6341,Z2303,Z2303⟩,⟨(R Z3051 u115 115),Z7104,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨Z184,(R u112 (R u96 Z3310 96) 112),Z7285,Z184⟩,⟨Z1036,Z4937,Z1036,Z1036⟩,⟨Z1758,Z5749,Z1758,Z1758⟩,⟨(R u112 Z2474 112),Z6634,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z341,Z3570,Z7499,Z341⟩,⟨Z1187,Z5167,Z1187,Z1187⟩,⟨Z1967,Z5938,Z1967,Z1967⟩,⟨Z2762,Z6859,Z2762,Z2762⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3831,Z7645,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u89 Z1388 89),Z5339,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,Z6140,Z2167,Z2167⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6997,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z746 u11 11),Z4782,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1547 96),Z5558,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,Z6384,Z2328,Z2328⟩,⟨(R (R Z3130 u53 53) u57 57),Z7149,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3380,Z7413,(R u65 Z237 65)⟩,⟨(R Z1090 u81 81),Z5025,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u99 Z1848 99),Z5801,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6700,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z378,Z3637,Z7547,Z378⟩,⟨(R u32 Z1215 32),Z5213,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,Z5998,Z2006,Z2006⟩,⟨Z2784,Z6900,Z2784,Z2784⟩⟩,⟨⟨(R u9 Z625 9),Z3868,Z7682,(R u9 Z625 9)⟩,⟨(R u32 Z1424 32),Z5441,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2211 u11 11) u35 35),Z6186,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨Z2985,Z7034,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4816,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1581 32),Z5586,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2346,Z6424,Z2346,Z2346⟩,⟨Z3155,Z7194,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z281,Z3454,Z7445,Z281⟩,⟨Z1127,Z5069,Z1127,Z1127⟩,⟨Z1901,Z5833,Z1901,Z1901⟩,⟨(R u116 Z2668 116),Z6746,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u9 Z460 9),Z3680,Z7574,(R u9 Z460 9)⟩,⟨(R u89 Z1284 89),Z5257,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2047 48),Z6050,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2816,Z6936,Z2816,Z2816⟩⟩,⟨⟨(R Z665 u73 73),Z4733,Z7762,(R Z665 u73 73)⟩,⟨Z1466,Z5479,Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z6298,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u51 Z3007 51),Z7075,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z928,Z4859,Z928,Z928⟩,⟨(R u32 Z1633 32),Z5662,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z6462,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3205,Z7215,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3258,Z7255,Z159⟩,⟨Z1017,Z4902,Z1017,Z1017⟩,⟨(R (R Z1733 u33 33) u50 50),Z5727,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6562,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z309,Z3519,Z7483,Z309⟩,⟨Z1164,Z5139,Z1164,Z1164⟩,⟨Z1948,Z5867,Z1948,Z1948⟩,⟨(R u113 Z2725 113),Z6814,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z507 u73 73),Z3813,Z7616,(R Z507 u73 73)⟩,⟨(R u89 Z1342 89),Z5304,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6104,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2870,Z6968,Z2870,Z2870⟩⟩,⟨⟨Z706,Z4762,Z7830,Z706⟩,⟨Z1512,Z5531,Z1512,Z1512⟩,⟨Z2309,Z6346,Z2309,Z2309⟩,⟨(R Z3078 u52 52),Z7110,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3328,Z7292,(R Z188 u67 67)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4957,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1763 u97 97),Z5757,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2478 112),Z6644,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3596,Z7508,(R Z348 u67 67)⟩,⟨Z1193,Z5178,Z1193,Z1193⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨Z2769,Z6867,Z2769,Z2769⟩⟩,⟨⟨(R Z588 u11 11),Z3848,Z7650,(R Z588 u11 11)⟩,⟨Z1395,Z5386,Z1395,Z1395⟩,⟨Z2176,Z6152,Z2176,Z2176⟩,⟨Z2946,Z7012,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z761 75),Z4790,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1557 96),Z5563,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z6394,Z2332,Z2332⟩,⟨Z3135,Z7155,Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z247,Z3393,Z7419,Z247⟩,⟨Z1095,Z5050,Z1095,Z1095⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5809,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6712,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z391,Z3656,Z7551,Z391⟩,⟨(R u32 Z1221 32),Z5220,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2015 99),Z6014,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u51 Z2792 51),Z6905,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z634,Z3873,Z7687,Z634⟩,⟨(R u32 Z1431 32),Z5455,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z6204,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨Z2990,Z7040,Z2990,Z2990⟩⟩,⟨⟨Z883,Z4821,Z883,Z883⟩,⟨(R u96 Z1601 96),Z5618,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z6434,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3163,Z7200,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z285,Z3460,Z7451,Z285⟩,⟨Z1134,Z5074,Z1134,Z1134⟩,⟨Z1911,Z5841,Z1911,Z1911⟩,⟨(R u116 Z2673 116),Z6757,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u9 Z469 9),Z3704,Z7589,(R u9 Z469 9)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5264,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6062,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2827,Z6944,Z2827,Z2827⟩⟩,⟨⟨(R Z670 u73 73),Z4740,Z7798,(R Z670 u73 73)⟩,⟨Z1481,Z5484,Z1481,Z1481⟩,⟨(R u112 Z2269 112),Z6310,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u51 Z3017 51),Z7080,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z934 u81 81),Z4869,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1644 96),Z5679,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z6474,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3210,Z7222,Z3210,Z3210⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41102 ok41102)
