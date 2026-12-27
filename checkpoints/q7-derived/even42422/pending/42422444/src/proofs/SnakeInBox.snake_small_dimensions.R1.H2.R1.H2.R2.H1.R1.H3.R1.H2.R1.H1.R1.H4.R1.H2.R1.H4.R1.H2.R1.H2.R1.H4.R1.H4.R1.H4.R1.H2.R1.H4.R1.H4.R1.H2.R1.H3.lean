import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s28912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297915701458217795608) (lf 57349) (lf 57349)) (node (lf 64324987412517) (lf 1125988427595989014) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 1071939182068416526) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634616894) (lf 7748524321546269409330) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 44531361898505) (lf 7600842271570151194654) (lf 44531361898505) (lf 44531361898505)) (node (lf 33539064487979) (lf 141303753916458) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967070927) (lf 6567779563046216957974) (lf 14967070927) (lf 14967070927)) (lf 3473695)) (node (node (lf 34636696838159) (lf 9371873826633658515502) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 891787497707782152) (lf 2105533) (lf 2105533)) (node (lf 2056427) (lf 90164517224484) (lf 2056427) (lf 2056427)) (lf 3473751)) (node (node (lf 11879653513) (lf 88519813447688) (lf 11879653513) (lf 11879653513)) (node (lf 131405666967751) (lf 134148203331596) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 1098969576328691750) (lf 2023543) (lf 2023543)) (lf 7600761199080276983824))) (node (node (node (lf 4764852231) (lf 7895918118056491204636) (lf 4764852231) (lf 4764852231)) (node (lf 16443154597) (lf 141298250629156) (lf 16443154597) (lf 16443154597)) (node (lf 5973286937) (lf 801731996492808206) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 945864778902454340) (lf 1056881) (lf 1056881))) (node (node (lf 14228553880) (lf 6715398561528040243240) (lf 14228553880) (lf 14228553880)) (node (lf 8389107741) (lf 115454224400417) (lf 8389107741) (lf 8389107741)) (node (lf 729121) (lf 9002758787979561713686) (lf 729121) (lf 729121)) (lf 3260715)) (node (node (lf 1319057) (lf 9371783759039157452854) (lf 1319057) (lf 1319057)) (node (lf 5704818693) (lf 6567779555349635563528) (lf 5704818693) (lf 5704818693)) (node (lf 1648379043718479918) (lf 891802890871013412) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3309935)) (node (node (lf 103365905588388) (lf 108862456250380) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448521) (lf 945846087204503564) (lf 14027448521) (lf 14027448521)) (node (lf 9372063017957968363702) (lf 9224317884044176670758) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 9297870661063897497616))) (node (node (node (lf 79791760605869319544422404) (lf 7600842270470639566876) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015642841239) (lf 891803996489564198) (lf 105015642841239) (lf 105015642841239)) (node (lf 138003542139091) (lf 97861098684430) (lf 138003542139091) (lf 138003542139091)) (node (lf 3416479) (lf 1126030756914511940) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546408279781031942) (lf 7896134297435675148328) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309039) (lf 141303216980042) (lf 4228309039) (lf 4228309039)) (node (lf 1712289) (lf 891795194289618966) (lf 1712289) (lf 1712289)) (lf 3408193)) (node (node (lf 1368103) (lf 9298086864632337252424) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9002758780282980319240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974511) (lf 1125990074983989284) (lf 1974511) (lf 1974511)) (lf 3424633)) (node (node (lf 1071961176731410598) (lf 4563673102) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 133605092925651) (lf 4966400012) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727731871803) (lf 4966613034) (lf 68727731871803) (lf 68727731871803)) (lf 9371765723749927010320))) (node (node (node (lf 9887652997286160605188) (lf 8855401011470265925660) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3825655833) (lf 8657600554) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 1107994367903711246) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 1098993765584617546) (lf 3260687) (lf 3260687))) (node (node (lf 7969822190145161576584) (lf 9371756733043346669614) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 738665108095467528) (lf 516153) (lf 516153)) (node (lf 16577781959) (lf 9002956946363166375958) (lf 16577781959) (lf 16577781959)) (lf 3195211)) (node (node (lf 31338833174537) (lf 9298239996915272777818) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 1098953083654275080) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007157) (lf 1071947978161602598) (lf 2007157) (lf 2007157)) (lf 3359103)) (node (node (lf 11879653521) (lf 747686058896179222) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 1126008766681628684) (lf 1761367) (lf 1761367)) (node (lf 9372081034554964132026) (lf 1098993765584617514) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 7526974227183351070744)))) (node (node (node (node (lf 872488965) (lf 9371765728147973521432) (lf 872488965) (lf 872488965)) (node (lf 12416622771) (lf 90170758348836) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571270) (lf 747687700647411726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889919) (lf 1071954575231631410) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 936845490254913672) (lf 9371729702649489375262) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107379) (lf 97867339956274) (lf 12685107379) (lf 12685107379)) (node (lf 17114587351) (lf 7748371183765775745046) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 86441664369572614550765582) (lf 9298140893534214635566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 1098953083653832712) (lf 1450145) (lf 1450145)) (node (lf 15772262573) (lf 1071946878649974820) (lf 15772262573) (lf 15772262573)) (lf 3539291)) (node (node (lf 1342104577880981547) (lf 2214707212) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130855844044998) (lf 82466190835724) (lf 130855844044998) (lf 130855844044998)) (node (lf 1684415537923154006) (lf 7748524314949199642662) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8855139796094808195088))) (node (node (node (lf 1122313) (lf 9371657643955939688476) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 1098968479837356068) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885015) (lf 945847186716147726) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 1126008766681628740) (lf 2105585) (lf 2105585))) (node (node (lf 17044108140551) (lf 9297942731852075089960) (lf 17044108140551) (lf 17044108140551)) (node (lf 16980091067) (lf 141303216980036) (lf 16980091067) (lf 16980091067)) (node (lf 1827033) (lf 891795194289405974) (lf 1827033) (lf 1827033)) (lf 3195187)) (node (node (lf 3557105701) (lf 9371900852629469298742) (lf 3557105701) (lf 3557105701)) (node (lf 47834057990151) (lf 7748371176069194350600) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507191861423) (lf 1107975676206022692) (lf 132507191861423) (lf 132507191861423)) (lf 3441009)) (node (node (lf 61026184060967) (lf 141303619682316) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948557) (lf 1125990074983677964) (lf 16174948557) (lf 16174948557)) (node (lf 9372058511608756486326) (lf 9076897053841562697766) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7600815242275805528080))) (node (node (node (lf 110512261243017) (lf 7600878299267658596380) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642742935) (lf 1157540564095877158) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070931) (lf 1071954575231434766) (lf 14967070931) (lf 14967070931)) (node (lf 3547567) (lf 1071965570347909190) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 7896161319033439420456) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 141303753916490) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 1098960780235669526) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 1324083581899038726) (lf 9372081008709192351820) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14027399367) (lf 74771757088776) (lf 14027399367) (lf 14027399367)) (node (lf 1974449) (lf 9224317882944665042980) (lf 1974449) (lf 1974449)) (lf 3195259)) (node (node (lf 7583703087) (lf 108862456250382) (lf 7583703087) (lf 7583703087)) (node (lf 133055538430163) (lf 137447141097484) (lf 133055538430163) (lf 133055538430163)) (node (lf 1702428837122097210) (lf 135247849619498) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7600977371862391160848))) (node (node (node (lf 25840603766799) (lf 7600815249972386922526) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 4966400033) (lf 8120639529) (lf 8120639529)) (node (lf 16980353237) (lf 135247849668622) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 1108016358136594506) (lf 3211543) (lf 3211543))) (node (node (lf 14698373277) (lf 7600896323561772761134) (lf 14698373277) (lf 14698373277)) (node (lf 466993) (lf 74771354189832) (lf 466993) (lf 466993)) (node (lf 16175128745) (lf 9224470997635414523926) (lf 16175128745) (lf 16175128745)) (lf 3342667)) (node (node (lf 92919941079177) (lf 9372081028500401651824) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493409292) (lf 9002902895471056437256) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8389566517) (lf 801731997700866086) (lf 8389566517) (lf 8389566517)) (lf 3506559)) (node (node (lf 32439284441139) (lf 801729254424723478) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 1098993765584617484) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025499227619420) (lf 1108016358136594474) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 9297861658262689251352)))) (node (node (node (node (lf 4630618117) (lf 6198817663272125448220) (lf 4630618117) (lf 4630618117)) (node (lf 12148170917) (lf 801730902282879012) (lf 12148170917) (lf 12148170917)) (node (lf 9076798001593970114710) (lf 891802890870751246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106302) (lf 9002956961756329164850) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5570453523) (lf 7896044219945569435678) (lf 5570453523) (lf 5570453523)) (node (lf 138001528610995) (lf 1157540564901183538) (lf 138001528610995) (lf 138001528610995)) (node (lf 17114587295) (lf 9224110709665224228886) (lf 17114587295) (lf 17114587295)) (lf 3309863)) (node (node (lf 1318945) (lf 9298276001523035996206) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 675614713715015688) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957100478636) (lf 801730898189238308) (lf 131957100478636) (lf 131957100478636)) (lf 3440993)) (node (node (lf 1417261) (lf 141298250317836) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 82468338319372) (lf 1712209) (lf 1712209)) (node (lf 136905775538359) (lf 9224263840848648126502) (lf 136905775538359) (lf 136905775538359)) (lf 6420178585559972954128))) (node (node (node (lf 22541666164741) (lf 9297915703657241051164) (lf 22541666164741) (lf 22541666164741)) (node (lf 65424633159703) (lf 91262283989025) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 1125991174495322126) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 135247849668676) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 8855256902879259574312) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992669) (lf 135250735710276) (lf 12684992669) (lf 12684992669)) (node (lf 1810649) (lf 1098960780235456534) (lf 1810649) (lf 1810649)) (lf 3326259)) (node (node (lf 3557072901) (lf 9372062982216054931510) (lf 3557072901) (lf 3557072901)) (node (lf 118211393167559) (lf 9224110701968642834440) (lf 118211393167559) (lf 118211393167559)) (node (lf 9372026984762366017710) (lf 8781541981979301953572) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539313)) (node (node (lf 61026049810447) (lf 90162369667086) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948497) (lf 891803990382395404) (lf 16174948497) (lf 16174948497)) (node (lf 16712130805) (lf 891810587452260394) (lf 16712130805) (lf 16712130805)) (lf 6715398548333900709904))) (node (node (node (lf 109962438312073) (lf 7379535384781250838556) (lf 109962438312073) (lf 109962438312073)) (node (lf 7010591510958326464662) (lf 1107976778603741222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 108856349327374) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 9002956972751445442630) (lf 3178765) (lf 3178765))) (node (node (lf 117659959230615) (lf 8855401018067335692328) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819325087) (lf 1157559260625666158) (lf 12819325087) (lf 12819325087)) (node (lf 565285) (lf 8781541974282720559126) (lf 565285) (lf 565285)) (lf 3227975)) (node (node (lf 127005338443943) (lf 9371927887421373104206) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512009) (lf 801715505026449416) (lf 13490512009) (lf 13490512009)) (node (lf 16443662515) (lf 9076897052742051069988) (lf 16443662515) (lf 16443662515)) (lf 3309947)) (node (node (lf 7583703057) (lf 141303216979982) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 108856349327372) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067229371) (lf 1071965570347876394) (lf 139105067229371) (lf 139105067229371)) (lf 9298122862643030704144))) (node (node (node (lf 9961448981879765196806) (lf 9297915704756752678942) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12416639129) (lf 141301337702442) (lf 12416639129) (lf 12416639129)) (node (lf 6376087583) (lf 1126015363751493646) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 9003083080138081812562) (lf 3408153) (lf 3408153))) (node (node (lf 1794235) (lf 9371783754641110941742) (lf 1794235) (lf 1794235)) (node (lf 1564861) (lf 1098953083653816328) (lf 1564861) (lf 1564861)) (node (lf 16174882985) (lf 7305658340891777351716) (lf 16174882985) (lf 16174882985)) (lf 3195219)) (node (node (lf 101716168335497) (lf 88519812956168) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523106831) (lf 1125974681821200392) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104933028053) (lf 8781451911086266007590) (lf 139104933028053) (lf 139104933028053)) (lf 6346364587667236257808)) (node (node (lf 1378133375436873746) (lf 88520752971798) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 119311441748167) (lf 1126034055449444364) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 891810587452407858) (lf 139105067245757) (lf 139105067245757)) (lf 6862900447727854010392)))) (node (node (node (node (lf 2617319431) (lf 6862900449926877265948) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025317) (lf 891802894830452772) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401625) (lf 1098968476816801806) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 9076870038840868192306) (lf 2105473) (lf 2105473))) (node (node (lf 14295670941) (lf 9371873817837565493278) (lf 14295670941) (lf 14295670941)) (node (lf 4094124077) (lf 1157559256599134258) (lf 4094124077) (lf 4094124077)) (node (lf 778273) (lf 7305658333195195957270) (lf 778273) (lf 778273)) (lf 3506473)) (node (node (lf 270353) (lf 9371783757939645825076) (lf 270353) (lf 270353)) (node (lf 4899512325) (lf 8781325793804024987656) (lf 4899512325) (lf 4899512325)) (node (lf 69826572574799) (lf 8781451909986754379812) (lf 69826572574799) (lf 69826572574799)) (lf 3211631)) (node (node (lf 33538124898317) (lf 97867339808780) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436448841) (lf 801730896981164044) (lf 5436448841) (lf 5436448841)) (node (lf 140204310323415) (lf 1107976775717699622) (lf 140204310323415) (lf 140204310323415)) (lf 7526983229984559317008))) (node (node (node (lf 40134926016521) (lf 7895981168451274506268) (lf 40134926016521) (lf 40134926016521)) (node (lf 101717107859607) (lf 91264028819489) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 4966400014) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293443) (lf 1108000964973576260) (lf 3293443) (lf 3293443))) (node (node (lf 84023517438318590189256710) (lf 7896107275837910876200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 108856617779233) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 8781451902290172985366) (lf 1777873) (lf 1777873)) (lf 3473723)) (node (node (lf 98967590600869) (lf 9298086856935755857978) (lf 98967590600869) (lf 98967590600869)) (node (lf 126457663258823) (lf 7305658325498614562824) (lf 126457663258823) (lf 126457663258823)) (node (lf 9372022478413690945710) (lf 945846087204814884) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277175)) (node (node (lf 104465417232550) (lf 2818842638) (lf 104465417232550) (lf 104465417232550)) (node (lf 1522263958689046546) (lf 1125991174495322124) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9445854497302812229816) (lf 1098976173398310954) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8855220860888101011472))) (node (node (node (lf 42333143965709) (lf 8855274910680699322396) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 97867339808810) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 134148203773966) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 9076897071433748742214) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107210760) (lf 9372026945722454507560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 1157562559563251828) (lf 17114325175) (lf 17114325175)) (node (lf 1892519) (lf 1071939182068842518) (lf 1892519) (lf 1892519)) (lf 3408201)) (node (node (lf 126456052383911) (lf 9372081009808703979598) (lf 126456052383911) (lf 126456052383911)) (node (lf 181424653697099) (lf 891787497708224520) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846315731) (lf 91264028852262) (lf 16846315731) (lf 16846315731)) (lf 3416479)) (node (node (lf 16174686383) (lf 137449758998542) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 134148203773964) (lf 16443416787) (lf 16443416787)) (node (lf 140204578791611) (lf 130849266286634) (lf 140204578791611) (lf 140204578791611)) (lf 6346382606463792283672))) (node (node (node (lf 9346855575561) (lf 7822194193255813709854) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622837) (lf 134148203560993) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 1108019656671526926) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 9224480053213180903534) (lf 3391773) (lf 3391773))) (node (node (lf 1548445) (lf 7896134300734210031662) (lf 1548445) (lf 1548445)) (node (lf 2105535) (lf 738665108095483912) (lf 2105535) (lf 2105535)) (node (lf 131956832010408) (lf 9002758795676143108132) (lf 131956832010408) (lf 131956832010408)) (lf 3342675)) (node (node (lf 11879653541) (lf 88519813185544) (lf 11879653541) (lf 11879653541)) (node (lf 61028197556239) (lf 91262015356940) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982863572) (lf 891803990382641190) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6198808649475800924176)) (node (node (lf 133053122248883) (lf 1098966829831716886) (lf 133053122248883) (lf 133053122248883)) (node (lf 122609976631495) (lf 801723200399654926) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 1098976173398458418) (lf 2089087) (lf 2089087)) (lf 9150296712871999160344))))) (node (node (node (node (node (lf 155653) (lf 7527046284777389129752) (lf 155653) (lf 155653)) (node (lf 11363716799950966136882) (lf 747687700647411745) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804653068487) (lf 1098960780235292686) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186097745982) (lf 8781541989675883348018) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 82209907429036952849072136) (lf 7822203200455068467230) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638576115755) (lf 137447141097505) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114587355) (lf 738672806824542230) (lf 17114587355) (lf 17114587355)) (lf 3490079)) (node (node (lf 10551960966121102950414) (lf 9298113871936450363438) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1515697) (lf 74771756859400) (lf 1515697) (lf 1515697)) (node (lf 16846282987) (lf 891802890870800420) (lf 16846282987) (lf 16846282987)) (lf 3359067)) (node (node (lf 6789194545579406164104) (lf 945830694041690120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131406606491847) (lf 137447140868108) (lf 131406606491847) (lf 131406606491847)) (node (lf 69827109511223) (lf 1107976775717650470) (lf 69827109511223) (lf 69827109511223)) (lf 7822122127965194256400))) (node (node (node (lf 2617434119) (lf 8855148809891132719132) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759972) (lf 945846087204503585) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901657) (lf 91264028819470) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 1071965570347876420) (lf 2105599) (lf 2105599))) (node (node (lf 14228553884) (lf 7379481348182792060968) (lf 14228553884) (lf 14228553884)) (node (lf 12685107381) (lf 115459526115396) (lf 12685107381) (lf 12685107381)) (node (lf 663585) (lf 9076545764274534137878) (lf 663585) (lf 663585)) (lf 3309867)) (node (node (lf 1351717) (lf 9371846809433940754486) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827780) (lf 738665110243147784) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1648386740299874350) (lf 90164920090660) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3342703)) (node (node (lf 1433647) (lf 10805133324) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 1071946878649925644) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957968232630) (lf 9003083055948826001446) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 6715371526736136437776))) (node (node (node (lf 92919001391241) (lf 7895990175650529263644) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617327796375) (lf 91270270238758) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853203) (lf 891810587452260366) (lf 14832853203) (lf 14832853203)) (node (lf 3449251) (lf 1108019656671526980) (lf 3449251) (lf 3449251))) (node (node (lf 100615985504407) (lf 8855364989270316662824) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 134151224066122) (lf 4228309023) (lf 4228309023)) (node (lf 9445732885817342951584) (lf 82468338696214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961)) (node (node (lf 30239724216359) (lf 9371927884122838220872) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039095364) (lf 9224119709167897591816) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175194289) (lf 8781596025174830497828) (lf 16175194289) (lf 16175194289)) (lf 3449251)) (node (node (lf 130854635823270) (lf 10805084174) (lf 130854635823270) (lf 130854635823270)) (node (lf 133605361377491) (lf 115454224187404) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827243499579) (lf 115454224400426) (lf 69827243499579) (lf 69827243499579)) (lf 7527109330774125920272))) (node (node (node (lf 9887797112474236461060) (lf 9372026939125384740892) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8120639543) (lf 17247535146) (lf 8120639543) (lf 8120639543)) (node (lf 14832853197) (lf 115454224449550) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1108000964973576266) (lf 3293455) (lf 3293455))) (node (node (lf 1302685) (lf 7600878309163263246382) (lf 1302685) (lf 1302685)) (node (lf 516145) (lf 747672307484426248) (lf 516145) (lf 516145)) (node (lf 16577781927) (lf 9003083047152732979222) (lf 16577781927) (lf 16577781927)) (lf 3244363)) (node (node (lf 10920724719606218145800) (lf 9372026973210245202010) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132458688581) (lf 1107960283043233800) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389599349) (lf 1098969576328478758) (lf 8389599349) (lf 8389599349)) (lf 3383707)) (node (node (lf 16174686377) (lf 1157516373765963798) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 134148203823116) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 1108000964973576234) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7600761203478323494936)))) (node (node (node (node (lf 2483101701) (lf 9371873814539030609944) (lf 2483101701) (lf 2483101701)) (node (lf 134702591025331) (lf 141298250367012) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 90162772344846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578824383) (lf 1098976173398507570) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 936845490254913672) (lf 7379535385880762466334) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 138001394393267) (lf 141299190104114) (lf 138001394393267) (lf 138001394393267)) (node (lf 14967038111) (lf 8781388851895389683734) (lf 14967038111) (lf 14967038111)) (lf 3211559)) (node (node (lf 12819095703) (lf 9371927869829187059758) (lf 12819095703) (lf 12819095703)) (node (lf 2105521) (lf 1125974681820708872) (lf 2105521) (lf 2105521)) (node (lf 16980222125) (lf 1098968476816850980) (lf 16980222125) (lf 16980222125)) (lf 3318163)) (node (node (lf 163830319906859) (lf 10804641804) (lf 163830319906859) (lf 163830319906859)) (node (lf 130856783577295) (lf 801723200399654924) (lf 130856783577295) (lf 130856783577295)) (node (lf 1684415537923153974) (lf 8781541983078813581350) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 9371648630159615164432))) (node (node (node (lf 13745036271621) (lf 6715371533333206204444) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239992635415) (lf 1157559255659610148) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 1071947978161569806) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 115454224449604) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 9371729708147047514152) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 134151224066116) (lf 12685058221) (lf 12685058221)) (node (lf 1827025) (lf 82468338483222) (lf 1827025) (lf 1827025)) (lf 3227955)) (node (node (lf 2751766533) (lf 9371909859828724056118) (lf 2751766533) (lf 2751766533)) (node (lf 1468216364308684806) (lf 8781388844198808289288) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 140203773485263) (lf 1125990074983940132) (lf 140203773485263) (lf 140203773485263)) (lf 3457393)) (node (node (lf 25841409253391) (lf 137449758998540) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432081) (lf 91262283989004) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 9224471006431507546150) (lf 2039929) (lf 2039929)) (lf 8855193839290336739344))) (node (node (node (lf 92369178460297) (lf 7822239228152575868956) (lf 92369178460297) (lf 92369178460297)) (node (lf 135802505322663) (lf 1071947981584711718) (lf 135802505322663) (lf 135802505322663)) (node (lf 16846151899) (lf 1098976173398310926) (lf 16846151899) (lf 16846151899)) (node (lf 3178761) (lf 1098987168514785350) (lf 3178761) (lf 3178761))) (node (node (lf 100066162573463) (lf 8855392010868080934952) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341855) (lf 137449758998602) (lf 8523341855) (lf 8523341855)) (node (lf 16242262246) (lf 1107967979624628246) (lf 16242262246) (lf 16242262246)) (lf 3342661)) (node (node (lf 1324087979945549830) (lf 9371909873022863589454) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 114912455614601) (lf 945830694041763848) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577896691) (lf 9003083054849314373668) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 3288703017) (lf 10805133326) (lf 3288703017) (lf 3288703017)) (node (lf 133055538446547) (lf 97861098684428) (lf 133055538446547) (lf 133055538446547)) (node (lf 1702429936633724986) (lf 137447141310506) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8043708236831480463376))) (node (node (node (lf 43432789811215) (lf 7822176178857304195102) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 10805133354) (lf 8120639513) (lf 8120639513)) (node (lf 14832803997) (lf 137447141359630) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 1126030756914511946) (lf 3227927) (lf 3227927))) (node (node (lf 1532063) (lf 7896044228741662457902) (lf 1532063) (lf 1532063)) (node (lf 466977) (lf 891787497707765768) (lf 466977) (lf 466977)) (node (lf 16711999689) (lf 747687700915863588) (lf 16711999689) (lf 16711999689)) (lf 3457357)) (node (node (lf 11342766245) (lf 9372081032898448162936) (lf 11342766245) (lf 11342766245)) (node (lf 14765654221) (lf 9224263824355973709832) (lf 14765654221) (lf 14765654221)) (node (lf 68727329169461) (lf 7305712385186817523750) (lf 68727329169461) (lf 68727329169461)) (lf 3539327)) (node (node (lf 1378133375436881971) (lf 1157522970835828758) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 65426780905495) (lf 1108000964973576204) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227422780) (lf 1108019656671526954) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 6346391613663047041048)))) (node (node (node (node (lf 4630814725) (lf 6346391615862070296604) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573477) (lf 90164517175329) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401685) (lf 90164919828494) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099733975230) (lf 9076743938051301589042) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12147990681) (lf 7600977379558972555294) (lf 12147990681) (lf 12147990681)) (node (lf 16845889723) (lf 1071954578654478386) (lf 16845889723) (lf 16845889723)) (node (lf 9371950412022486253726) (lf 747680004334469142) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326247)) (node (node (lf 270367) (lf 9372062977818008420398) (lf 270367) (lf 270367)) (node (lf 5167980613) (lf 675614715459846152) (lf 5167980613) (lf 5167980613)) (node (lf 138554170245292) (lf 7305712384087305895972) (lf 138554170245292) (lf 138554170245292)) (lf 3473761)) (node (node (lf 26941055131661) (lf 91270269943820) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465229) (lf 1098960780235292684) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 945847186716442662) (lf 136905775308983) (lf 136905775308983)) (lf 6641539514444890226704))) (node (node (node (lf 40133852209157) (lf 9371702679952213475356) (lf 40133852209157) (lf 40133852209157)) (node (lf 101717107957927) (lf 91270269976614) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711884953) (lf 97859890659342) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 137447141359684) (lf 3252619) (lf 3252619))) (node (node (lf 47832446984211) (lf 9297978760649094119464) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091053) (lf 141303753916484) (lf 16980091053) (lf 16980091053)) (node (lf 1810641) (lf 1125982378402332694) (lf 1810641) (lf 1810641)) (lf 3391797)) (node (node (lf 10773132750418941878276) (lf 9372080996614564446262) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 127008023060679) (lf 747672307753074696) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 9002902910864219226148) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211639)) (node (node (lf 61026049777679) (lf 90170758299662) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 91264431472652) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 97861501337642) (lf 16712130745) (lf 16712130745)) (lf 7527055287578597376016))) (node (node (node (lf 900812294652559497) (lf 7527109337371195686940) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9076653869361651925158) (lf 1157560355305472038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 4966613006) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 9003083073541012045894) (lf 3195149) (lf 3195149))) (node (node (lf 117659959279767) (lf 9298122875837170237480) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325179) (lf 1108016361022341230) (lf 17114325179) (lf 17114325179)) (node (lf 1958119) (lf 9002902903167637831702) (lf 1958119) (lf 1958119)) (lf 3260743)) (node (node (lf 127005875314855) (lf 9150666037728258162766) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399305) (lf 801715505429102600) (lf 14027399305) (lf 14027399305)) (node (lf 16846348531) (lf 9224471005331995918372) (lf 16846348531) (lf 16846348531)) (lf 3342715)) (node (node (lf 11879702701) (lf 134151224066062) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262711230532) (lf 4966613004) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139105067163867) (lf 1098987168514752554) (lf 139105067163867) (lf 139105067163867)) (lf 9372026932528314974224))) (node (node (node (lf 9961593097067841052678) (lf 6641602572536254922782) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16711622839) (lf 130849266024481) (lf 16711622839) (lf 16711622839)) (node (lf 6376054863) (lf 1099009158747635726) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 9076897078030818508882) (lf 3424537) (lf 3424537))) (node (node (lf 119859250970780) (lf 9298059828740921819182) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564857) (lf 1107960283042775048) (lf 1564857) (lf 1564857)) (node (lf 16711753897) (lf 747687703063347236) (lf 16711753897) (lf 16711753897)) (lf 3227987)) (node (node (lf 12416524455) (lf 725162012505718792) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556295) (lf 9003083039456151584776) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 9002812839971183280166) (lf 139104933028021) (lf 139104933028021)) (lf 6715299469142098378768)) (node (node (lf 102816619602099) (lf 1157540563022135318) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 738672804676943886) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598973) (lf 97861501485106) (lf 16980598973) (lf 16980598973)) (lf 7379409281792660979736)))) (node (node (node (node (lf 4764803079) (lf 7379409283991684235292) (lf 4764803079) (lf 4764803079)) (node (lf 12685058213) (lf 90164919828513) (lf 12685058213) (lf 12685058213)) (node (lf 5973385289) (lf 1107975676205760526) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 9076897060438632464434) (lf 1056895) (lf 1056895))) (node (node (lf 12080873624) (lf 9298239963929923944478) (lf 12080873624) (lf 12080873624)) (node (lf 8389107771) (lf 1157560356110778418) (lf 8389107771) (lf 8389107771)) (node (lf 761945) (lf 747680006481952790) (lf 761945) (lf 761945)) (lf 3522857)) (node (node (lf 1319071) (lf 9371864822732938641460) (lf 1319071) (lf 1319071)) (node (lf 5704884293) (lf 9224047651573859532808) (lf 5704884293) (lf 5704884293)) (node (lf 69826572574767) (lf 9002812838871671652388) (lf 69826572574767) (lf 69826572574767)) (lf 3244399)) (node (node (lf 11068316686594672459788) (lf 4563673100) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965257) (lf 90164517175308) (lf 7583965257) (lf 7583965257)) (node (lf 140204310192311) (lf 1125991174495617062) (lf 140204310192311) (lf 140204310192311)) (lf 7822131135164449013776))) (node (node (node (lf 79790579942186610048679940) (lf 8855211860285916020764) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 135802102669479) (lf 91270270189606) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195851) (lf 115454224187406) (lf 67626341195851) (lf 67626341195851)) (node (lf 3318163) (lf 1126015363751493700) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181778) (lf 8855337967672552390696) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4228341815) (lf 1071965570347876385) (lf 4228341815) (lf 4228341815)) (node (lf 2105561) (lf 9002812831175090257942) (lf 2105561) (lf 2105561)) (lf 3506491)) (node (node (lf 11544101029) (lf 9371873833230728282170) (lf 11544101029) (lf 11544101029)) (node (lf 126458200129735) (lf 747672309900558344) (lf 126458200129735) (lf 126458200129735)) (node (lf 1974385) (lf 1071946878650236964) (lf 1974385) (lf 1974385)) (lf 3309943)) (node (node (lf 1071961176731410598) (lf 10804871182) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1522266157712302098) (lf 97859890659340) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 2056315) (lf 1107983372787269674) (lf 2056315) (lf 2056315)) (lf 9297942718657935556624))) (node (node (node (lf 42334217707533) (lf 8855364982673246896156) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653868811560468630) (lf 141299189956650) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 135247849619470) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 9224471024023693590598) (lf 3162383) (lf 3162383))) (node (node (lf 10330573028833030774792) (lf 9372080988917983051816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 1157562559697469558) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 1098960780235718678) (lf 16577847527) (lf 16577847527)) (lf 3457353)) (node (node (lf 126456052433063) (lf 9372026969911710318676) (lf 126456052433063) (lf 126456052433063)) (node (lf 181425459003467) (lf 74771757301768) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846315699) (lf 891803990382428198) (lf 16846315699) (lf 16846315699)) (lf 3441021)) (node (node (lf 11879686313) (lf 137447611514894) (lf 11879686313) (lf 11879686313)) (node (lf 16443449557) (lf 135247849619468) (lf 16443449557) (lf 16443449557)) (node (lf 140204578660539) (lf 134148203823146) (lf 140204578660539) (lf 140204578660539)) (lf 6420169582758764707864))) (node (node (node (lf 26939175854093) (lf 6715398556030482104350) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622825) (lf 141303619682346) (lf 16711622825) (lf 16711622825)) (node (lf 6375989279) (lf 1126034055449444366) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 9224480056511715786868) (lf 3490077) (lf 3490077))) (node (node (lf 1810589) (lf 8043708253324154880046) (lf 1810589) (lf 1810589)) (node (lf 1548473) (lf 747672307484442632) (lf 1548473) (lf 1548473)) (node (lf 136354878521512) (lf 9076545771971115532324) (lf 136354878521512) (lf 136354878521512)) (lf 3391829)) (node (node (lf 101716168319113) (lf 801729253485199368) (lf 101716168319113) (lf 101716168319113)) (node (lf 52232104501263) (lf 97859890429964) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135043461982863540) (lf 91264431718438) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6420169578360718196752)) (node (node (lf 133053390684339) (lf 1157559254720086038) (lf 133053390684339) (lf 133053390684339)) (node (lf 122609976631447) (lf 82467935666190) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243729007) (lf 1107983372787417138) (lf 69827243729007) (lf 69827243729007)) (lf 9297870665461944008728))))) (node (node (node (node (node (lf 155655) (lf 7600842268271616311320) (lf 155655) (lf 155655)) (node (lf 11363716799950966136868) (lf 747687708901818404) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609976533143) (lf 1107967979624251406) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711701987074490430) (lf 9002902918560800620594) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 114359947894920) (lf 8043564129339985739806) (lf 114359947894920) (lf 114359947894920)) (node (lf 67623924949035) (lf 137449758998570) (lf 67623924949035) (lf 67623924949035)) (node (lf 14967070879) (lf 7305649325995941199894) (lf 14967070879) (lf 14967070879)) (lf 3522847)) (node (node (lf 10551960982613844549654) (lf 9298122879135705120814) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1515681) (lf 945830694041534472) (lf 1515681) (lf 1515681)) (node (lf 16175161517) (lf 90164919877668) (lf 16175161517) (lf 16175161517)) (lf 3473755)) (node (node (lf 32438747504683) (lf 945830697196208136) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978771065200838) (lf 738672804676943884) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 66528440148023) (lf 1125991174495567910) (lf 66528440148023) (lf 66528440148023)) (lf 7895909104260166680592))) (node (node (node (lf 4764917767) (lf 9150296715071022415900) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 945846092506480676) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 891803990382395406) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 1098987168514752580) (lf 2105597) (lf 2105597))) (node (node (lf 1237015) (lf 7600842277067709333544) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 115457378631748) (lf 12685107373) (lf 12685107373)) (node (lf 106390194915959185433296928) (lf 9224119716864478986262) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326251)) (node (node (lf 29140078370853) (lf 9371864823832450269238) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 7305649318299359805448) (lf 1630279) (lf 1630279)) (node (lf 132507192090831) (lf 945846087204765732) (lf 132507192090831) (lf 132507192090831)) (lf 3375473)) (node (node (lf 26941189349415) (lf 130852689133580) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448465) (lf 1098968476816801804) (lf 14027448465) (lf 14027448465)) (node (lf 9150697582724241866934) (lf 9076870032243798425638) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7379454313390888255504))) (node (node (node (lf 110511187435657) (lf 8855220867485170778140) (lf 110511187435657) (lf 110511187435657)) (node (lf 135801968418983) (lf 141298384846886) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846135515) (lf 97861501337614) (lf 16846135515) (lf 16846135515)) (node (lf 3482023) (lf 1126034055449444420) (lf 3482023) (lf 3482023))) (node (node (lf 118208171548823) (lf 9298086847040151207976) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 141303619682378) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 945838390623371286) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 10846928735012546469894) (lf 9372026963314640552008) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039095304) (lf 801715503818424328) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194289) (lf 9002956954059747770404) (lf 16175194289) (lf 16175194289)) (lf 3506553)) (node (node (lf 1450033) (lf 17247535118) (lf 1450033) (lf 1450033)) (node (lf 119861130461395) (lf 134148203560972) (lf 119861130461395) (lf 119861130461395)) (node (lf 1702429936701104218) (lf 130849266237482) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 7896044212248988041232))) (node (node (node (lf 9887797121270329483268) (lf 6420223629252828135454) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825639449) (lf 108856349114401) (lf 3825639449) (lf 3825639449)) (node (lf 16980353243) (lf 130849266286606) (lf 16980353243) (lf 16980353243)) (node (lf 3326223) (lf 1126015363751493706) (lf 3326223) (lf 3326223))) (node (node (lf 1532061) (lf 9297978763947629002798) (lf 1532061) (lf 1532061)) (node (lf 516129) (lf 74769609359368) (lf 516129) (lf 516129)) (node (lf 15503777959) (lf 9224443976037650251798) (lf 15503777959) (lf 15503777959)) (lf 3260747)) (node (node (lf 10920724719606218129416) (lf 9372063002007264231514) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 42336231399437) (lf 1125974681821151240) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 1107976775717437478) (lf 68727597867093) (lf 68727597867093)) (lf 3408255)) (node (node (lf 16174686353) (lf 82466190925846) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 137447141359628) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372076526007534436538) (lf 1126015363751493674) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7895909108658213191704)))) (node (node (node (node (lf 4630585349) (lf 9372026936926361485336) (lf 4630585349) (lf 4630585349)) (node (lf 12685058227) (lf 801730896981164065) (lf 12685058227) (lf 12685058227)) (node (lf 9076770979996205891734) (lf 801730896981164046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578693311) (lf 1125997771565383730) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3422740499) (lf 7527109338470707314718) (lf 3422740499) (lf 3422740499)) (node (lf 16845873339) (lf 891810593559330866) (lf 16845873339) (lf 16845873339)) (node (lf 17114587343) (lf 9002749780780306956310) (lf 17114587343) (lf 17114587343)) (lf 3227943)) (node (node (lf 14966579351) (lf 9150666020136072118318) (lf 14966579351) (lf 14966579351)) (node (lf 2105505) (lf 6051207670890045292552) (lf 2105505) (lf 2105505)) (node (lf 138554573144268) (lf 1107975676205809700) (lf 138554573144268) (lf 138554573144268)) (lf 3375457)) (node (node (lf 163831125213227) (lf 141297310679052) (lf 163831125213227) (lf 163831125213227)) (node (lf 1071978771065200838) (lf 82467935666188) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1684412239320891446) (lf 9002902911963730853926) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6198817656675055681552))) (node (node (node (lf 22541129293829) (lf 7600815248872875294748) (lf 22541129293829) (lf 22541129293829)) (node (lf 65424633258023) (lf 1157560355171254308) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368585) (lf 1098969576328445966) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 130849266286660) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 7379517376979811090472) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 141303619682372) (lf 12685058205) (lf 12685058205)) (node (lf 2105567) (lf 945838390623158294) (lf 2105567) (lf 2105567)) (lf 3277107)) (node (node (lf 3557138469) (lf 9298239977124063477814) (lf 3557138469) (lf 3557138469)) (node (lf 1468220762355195910) (lf 9002749773083725561864) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 140203773255855) (lf 891802891139465252) (lf 140203773255855) (lf 140203773255855)) (lf 3482023)) (node (node (lf 61026049810471) (lf 88520752545806) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 801731996492808204) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 9224480013630762303526) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6420241635954756255760))) (node (node (node (lf 109961364504713) (lf 8855256896282189807644) (lf 109961364504713) (lf 109961364504713)) (node (lf 135802505322647) (lf 1157555957258895398) (lf 135802505322647) (lf 135802505322647)) (node (lf 16846119123) (lf 1107983372787269646) (lf 16846119123) (lf 16846119123)) (node (lf 3211529) (lf 1107994367903744070) (lf 3211529) (lf 3211529))) (node (node (lf 117658348617879) (lf 9298113868637915480104) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819325111) (lf 1157555960211685458) (lf 12819325111) (lf 12819325111)) (node (lf 958533) (lf 1125982378402545686) (lf 958533) (lf 958533)) (lf 3162439)) (node (node (lf 1324087980348203014) (lf 8855419053356566134862) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14564270279) (lf 1098953083654062088) (lf 14564270279) (lf 14564270279)) (node (lf 16846332147) (lf 9076870031144286797860) (lf 16846332147) (lf 16846332147)) (lf 3244411)) (node (node (lf 3288670225) (lf 115459526115342) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 945853783786012684) (lf 1744981) (lf 1744981)) (node (lf 140204713140467) (lf 108856617779242) (lf 140204713140467) (lf 140204713140467)) (lf 9298086833846011674640))) (node (node (node (lf 43433863553039) (lf 7895963155152276619294) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 17247584298) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 1071972167417741326) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 1108019656671526986) (lf 3277079) (lf 3277079))) (node (node (lf 1794207) (lf 8855274920576303972398) (lf 1794207) (lf 1794207)) (node (lf 401441) (lf 74771756843016) (lf 401441) (lf 401441)) (node (lf 16711999657) (lf 6567788577942053109796) (lf 16711999657) (lf 16711999657)) (lf 3359055)) (node (node (lf 97318121824393) (lf 88519812939784) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 945830694042025992) (lf 1695823) (lf 1695823)) (node (lf 7852433461) (lf 801731998103519270) (lf 7852433461) (lf 7852433461)) (lf 5756068777307456864272)) (node (node (lf 1378131176279400466) (lf 88520752922646) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 103367511432038939215151126) (lf 1099009158747635724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498824769596) (lf 1126034055449444394) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 6420178589958019465240)))) (node (node (node (node (lf 1006706695) (lf 6420178592157042720796) (lf 1006706695) (lf 1006706695)) (node (lf 16443154611) (lf 90170758561828) (lf 16443154611) (lf 16443154611)) (node (lf 5973401673) (lf 945846087204503566) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099197104318) (lf 9224317890641246437426) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14295474329) (lf 7896134291938117009438) (lf 14295474329) (lf 14295474329)) (node (lf 16845856947) (lf 1157555958064201778) (lf 16845856947) (lf 16845856947)) (node (lf 778333) (lf 6567788570245471715350) (lf 778333) (lf 778333)) (lf 3424553)) (node (node (lf 270365) (lf 9372080992216517935150) (lf 270365) (lf 270365)) (node (lf 42336097181701) (lf 7305586267904576503816) (lf 42336097181701) (lf 42336097181701)) (node (lf 138554572898476) (lf 801730898591891492) (lf 138554572898476) (lf 138554572898476)) (lf 3490145)) (node (node (lf 33538124898341) (lf 2818842636) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465225) (lf 747687700647411724) (lf 5436465225) (lf 5436465225)) (node (lf 140204310421687) (lf 1071947978161864742) (lf 140204310421687) (lf 140204310421687)) (lf 6862900443329807499280))) (node (node (node (lf 22541666230281) (lf 7379472334386467536924) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957911) (lf 141298384584742) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 4563746830) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 1071972167417741380) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 9371765736944066543656) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 137449758998596) (lf 16980091037) (lf 16980091037)) (node (lf 2105565) (lf 801723201607843862) (lf 2105565) (lf 2105565)) (lf 3424565)) (node (node (lf 99517413531813) (lf 8043708259921224646714) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865450695) (lf 6567788562548890320904) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9372026984762365821102) (lf 9076689887159191650340) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3228023)) (node (node (lf 131403519221927) (lf 91270269943822) (lf 131403519221927) (lf 131403519221927)) (node (lf 50033618231379) (lf 945847186716147724) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114393) (lf 945853783786012714) (lf 16712114393) (lf 16712114393)) (lf 7600842263873569800208))) (node (node (node (lf 42332338626565) (lf 7600896313666168111132) (lf 42332338626565) (lf 42332338626565)) (node (lf 9076653869361651925142) (lf 1125991177113255974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 115454224400398) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 9076870049835984470086) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 9371909852132142661672) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 1157560360137310318) (lf 12819292335) (lf 12819292335)) (node (lf 2023655) (lf 9076689879462610255894) (lf 2023655) (lf 2023655)) (lf 3293511)) (node (node (lf 1035927981531660455) (lf 9298239990318203011150) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 972891882211819656) (lf 7748434226463977652232) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577880275) (lf 9224480012531250675748) (lf 16577880275) (lf 16577880275)) (lf 3375485)) (node (node (lf 11879702697) (lf 141303619682318) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206611) (lf 115454224400396) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204578857179) (lf 1126008766681628714) (lf 140204578857179) (lf 140204578857179)) (lf 9372080975723843518480))) (node (node (node (lf 9961593105863934074886) (lf 7379472335485979164702) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416622761) (lf 130852689133610) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 1108016358136594446) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 9224471030620763357266) (lf 3473689) (lf 3473689))) (node (node (lf 1286173) (lf 9371864819434403758126) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1125974681820692488) (lf 1564849) (lf 1564849)) (node (lf 136355549855944) (lf 7748380198661611896868) (lf 136355549855944) (lf 136355549855944)) (lf 3277139)) (node (node (lf 11342766217) (lf 738678858701897736) (lf 11342766217) (lf 11342766217)) (node (lf 43435743043599) (lf 9076897037348888281096) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 9076599816266155704358) (lf 136905641074869) (lf 136905641074869)) (lf 7526956208386795044880)) (node (node (lf 133602945179827) (lf 1071945232067444758) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415303) (lf 747680004065902606) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549821) (lf 945853783786160178) (lf 16980549821) (lf 16980549821)) (lf 7822131139562495524888)))) (node (node (node (node (lf 1543626759) (lf 7526983236581629083676) (lf 1543626759) (lf 1543626759)) (node (lf 134702859460773) (lf 90170758610980) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 1125990074983677966) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 9224471013028577312818) (lf 1056893) (lf 1056893))) (node (node (lf 14228357272) (lf 9372026940224896368670) (lf 14228357272) (lf 14228357272)) (node (lf 4094074925) (lf 10805133380) (lf 4094074925) (lf 4094074925)) (node (lf 761889) (lf 7748380190965030502422) (lf 761889) (lf 761889)) (lf 3195179)) (node (node (lf 1319069) (lf 9371873829932193398836) (lf 1319069) (lf 1319069)) (node (lf 46734412128261) (lf 6125057697579801018376) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129856700463) (lf 9076599815166644076580) (lf 62129856700463) (lf 62129856700463)) (lf 3260783)) (node (node (lf 11879686309) (lf 10805084172) (lf 11879686309) (lf 11879686309)) (node (lf 7583965201) (lf 891802890870751244) (lf 7583965201) (lf 7583965201)) (node (lf 135805189939383) (lf 9002956955159259398182) (lf 135805189939383) (lf 135805189939383)) (lf 8043492064049366286352))) (node (node (node (lf 79791760533807327459983364) (lf 7379481341585722294300) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802102669463) (lf 141298384797734) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626072694859) (lf 134148203560974) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326211) (lf 1099009158747635780) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546404981246148614) (lf 9298059825442386935848) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341791) (lf 1071965573770756166) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 9076599807470062682134) (lf 1777825) (lf 1777825)) (lf 3350935)) (node (node (lf 12080971941) (lf 8855419042361449857082) (lf 12080971941) (lf 12080971941)) (node (lf 126458200178887) (lf 7748380183268449107976) (lf 126458200178887) (lf 126458200178887)) (node (lf 13577380161132323012656) (lf 1098968476817113124) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3342711)) (node (node (lf 130853696299174) (lf 17247322126) (lf 130853696299174) (lf 130853696299174)) (node (lf 1522266157846519826) (lf 4563746828) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 69827377979483) (lf 1125997771565187114) (lf 69827377979483) (lf 69827377979483)) (lf 9371729694952907980816))) (node (node (node (lf 42334217674757) (lf 7896161312436369653788) (lf 42334217674757) (lf 42334217674757)) (node (lf 3825655861) (lf 4563746849) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 137447141310478) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9224480031222948347974) (lf 3211535) (lf 3211535))) (node (node (lf 10268893321) (lf 7527055302971760164908) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 74767730311176) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 1107967979624677398) (lf 16040911047) (lf 16040911047)) (lf 3490121)) (node (node (lf 1384489) (lf 9298239994716249522262) (lf 1384489) (lf 1384489)) (node (lf 181425459019851) (lf 945830694041976840) (lf 181425459019851) (lf 181425459019851)) (node (lf 16309182643) (lf 91264431505446) (lf 16309182643) (lf 16309182643)) (lf 3473789)) (node (node (lf 11879686289) (lf 738672804677034006) (lf 11879686289) (lf 11879686289)) (node (lf 16443482325) (lf 137447141310476) (lf 16443482325) (lf 16443482325)) (node (lf 9372081034555501134042) (lf 135247849668650) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 6862891440528599253016))) (node (node (node (lf 44531361898509) (lf 7379481342685233922078) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622809) (lf 135247849406497) (lf 16711622809) (lf 16711622809)) (node (lf 8523603999) (lf 6125057705276382412822) (lf 8523603999) (lf 8523603999)) (lf 3359007)) (node (node (lf 14832607389) (lf 9150512897748741242926) (lf 14832607389) (lf 14832607389)) (node (lf 1548465) (lf 74769609375752) (lf 1548465) (lf 1548465)) (node (lf 136355549610152) (lf 9224119724561060380708) (lf 136355549610152) (lf 136355549610152)) (lf 3473749)) (node (node (lf 12416524453) (lf 88519813398536) (lf 12416524453) (lf 12416524453)) (node (lf 61028197523471) (lf 4563517452) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117027414004367540) (lf 945847186716393510) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6862891436130552741904)) (node (node (lf 133053390700723) (lf 1107974029086474262) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804116164807) (lf 891795194289242126) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243663455) (lf 1125997771565334578) (lf 69827243663455) (lf 69827243663455)) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 141838207991812) (lf 9371729699350954491928) (lf 141838207991812) (lf 141838207991812)) (node (lf 101716973740197) (lf 90162772344865) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1125982378402168846) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578889967) (lf 945853783786209330) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 114361021759633) (lf 8855220868584682405918) (lf 114361021759633) (lf 114361021759633)) (node (lf 11585104751533025091634) (lf 141304022384682) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967038159) (lf 738672807227195414) (lf 14967038159) (lf 14967038159)) (lf 3309861)) (node (node (lf 10551960982613844549646) (lf 8855419035764380090414) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 1071931485486956552) (lf 2105529) (lf 2105529)) (node (lf 16980467885) (lf 945846087204552740) (lf 16980467885) (lf 16980467885)) (lf 3490139)) (node (node (lf 1342104577880981547) (lf 1157559253780561928) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 122059751022790) (lf 747680004065902604) (lf 122059751022790) (lf 122059751022790)) (node (lf 69826975031351) (lf 891803990651093030) (lf 69826975031351) (lf 69826975031351)) (lf 8043483056850111528976))) (node (node (node (lf 4765048839) (lf 9297870667660967264284) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796967) (lf 1157555957124677668) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 91264431472654) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 1107994367903711300) (lf 2105593) (lf 2105593))) (node (node (lf 17044108140563) (lf 7822203205952626606120) (lf 17044108140563) (lf 17044108140563)) (node (lf 12685107357) (lf 130852689133636) (lf 12685107357) (lf 12685107357)) (node (lf 1827037) (lf 82467935830038) (lf 1827037) (lf 1827037)) (lf 3391789)) (node (node (lf 3020234789) (lf 9298086854736732602422) (lf 3020234789) (lf 3020234789)) (node (lf 47834058006599) (lf 738665110645800968) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192090799) (lf 1071946878650187812) (lf 132507192090799) (lf 132507192090799)) (lf 3408241)) (node (node (lf 26941189349391) (lf 134151224066060) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432137) (lf 1107975676205760524) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957162926262) (lf 9224443984833743274022) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7527028265980833103888))) (node (node (node (lf 110512261177481) (lf 9371729701549977747484) (lf 110512261177481) (lf 110512261177481)) (node (lf 135801968418967) (lf 945847192018108454) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003676356819) (lf 945853783786012686) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 1126035154961088580) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 9371873823335123632168) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 135250735710282) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1071939182068793366) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 1324087980348211239) (lf 9372062994310682837068) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12101460473106039078920) (lf 74771354435592) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974481) (lf 9076743930354720194596) (lf 1974481) (lf 1974481)) (lf 3187075)) (node (node (lf 3288719405) (lf 108856349040654) (lf 3288719405) (lf 3288719405)) (node (lf 133055269994707) (lf 135247849406476) (lf 133055269994707) (lf 133055269994707)) (node (lf 1702429936701104186) (lf 134148203773994) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9298059812248247402512))) (node (node (node (lf 9887797121271134789636) (lf 7379454321087469649950) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8120639541) (lf 108860308766762) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 134148203823118) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 1099009158747635786) (lf 3490065) (lf 3490065))) (node (node (lf 1794205) (lf 9371765740242601426990) (lf 1794205) (lf 1794205)) (node (lf 499745) (lf 801715503818178568) (lf 499745) (lf 499745)) (node (lf 16175128777) (lf 9076897045045469675542) (lf 16175128777) (lf 16175128777)) (lf 3293515)) (node (node (lf 101716168335525) (lf 9372063014101892137072) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688525) (lf 891787497976676360) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867061) (lf 1125991174495354918) (lf 68727597867061) (lf 68727597867061)) (lf 3473791)) (node (node (lf 1466419) (lf 88520752709654) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1071972167417741324) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 1099009158747635754) (lf 2072701) (lf 2072701)) (lf 8043483061248158040088)))) (node (node (node (node (lf 2483134469) (lf 9372080980121890029592) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460787) (lf 801730904430362660) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061472918) (lf 90164517175310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 8781596032871411892274) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5570224147) (lf 7822257243650597011486) (lf 5570224147) (lf 5570224147)) (node (lf 12819325107) (lf 97867340005426) (lf 12819325107) (lf 12819325107)) (node (lf 14966972575) (lf 9076536757075279380502) (lf 14966972575) (lf 14966972575)) (lf 3260711)) (node (node (lf 999903581619609750) (lf 9298239972726016966702) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9445588753034933305504) (lf 6124994647185017716744) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138554573144236) (lf 1125990074983727140) (lf 138554573144236) (lf 138554573144236)) (lf 3408225)) (node (node (lf 163831125229611) (lf 90170758299660) (lf 163831125229611) (lf 163831125229611)) (node (lf 130856783569094) (lf 891795194289242124) (lf 130856783569094) (lf 130856783569094)) (node (lf 1684415537855774774) (lf 9076689888258703278118) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6346391609265000529936))) (node (node (node (lf 40133315338245) (lf 7822176177757792567324) (lf 40133315338245) (lf 40133315338245)) (node (lf 65424633258007) (lf 1157562554194542628) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368537) (lf 1107976775717404686) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 134148203823172) (lf 3219847) (lf 3219847))) (node (node (lf 30238650327059) (lf 7822239234749645635624) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091061) (lf 135247849619489) (lf 16980091061) (lf 16980091061)) (node (lf 1826977) (lf 1071939182068580374) (lf 1826977) (lf 1826977)) (lf 3309875)) (node (node (lf 3020201989) (lf 9372026953419035902006) (lf 3020201989) (lf 3020201989)) (node (lf 1468220762757849094) (lf 9076536749378697986056) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9372026984762366017742) (lf 7748524313849688014884) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3506545)) (node (node (lf 34637770743823) (lf 141297310679054) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027399313) (lf 91264028819468) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710125068344) (lf 97861098684458) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7600833256674315042832))) (node (node (node (lf 109962438246537) (lf 9371765730346996776988) (lf 109962438246537) (lf 109962438246537)) (node (lf 135801968320663) (lf 1157559255793827878) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967399051474) (lf 1125997771565187086) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326217) (lf 1126008766681661510) (lf 3326217) (lf 3326217))) (node (node (lf 963870386419859607) (lf 9371900844932887904296) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325103) (lf 1098993768604794962) (lf 12819325103) (lf 12819325103)) (node (lf 958501) (lf 891795194558070806) (lf 958501) (lf 958501)) (lf 3211591)) (node (node (lf 100617059377319) (lf 9298140911126400680014) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 1125974681820938248) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662547) (lf 9224443983734231646244) (lf 16443662547) (lf 16443662547)) (lf 3277179)) (node (node (lf 7583703081) (lf 130852689133582) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 1098976173398310924) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067229403) (lf 945864778902454314) (lf 139105067229403) (lf 139105067229403)) (lf 9371873810140984098832))) (node (node (node (lf 43433863667727) (lf 8855193846986918133790) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 115454224187425) (lf 12416639145) (lf 12416639145)) (node (lf 6376087639) (lf 1098993765584617486) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 1126034055449444426) (lf 3326231) (lf 3326231))) (node (node (lf 14698373279) (lf 9297996778346138517550) (lf 14698373279) (lf 14698373279)) (node (lf 96718788214909369626001440) (lf 945830694041518088) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15503794345) (lf 747687702660694052) (lf 15503794345) (lf 15503794345)) (lf 3457359)) (node (node (lf 11879653543) (lf 141296371073032) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139599) (lf 1098953083654324232) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104664576213) (lf 7748434242956652068902) (lf 139104664576213) (lf 139104664576213)) (lf 5829855753602429288464)) (node (node (lf 1378133375302656018) (lf 891801246972297238) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 103367511432038939215052822) (lf 1108019656671526924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599029) (lf 1126035154961088554) (lf 16980599029) (lf 16980599029)) (lf 6641539518842936737816)))) (node (node (node (node (lf 1543577607) (lf 6641539521041959993372) (lf 1543577607) (lf 1543577607)) (node (lf 12416622757) (lf 891802890870751265) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 1071946878649925646) (lf 8120901719) (lf 8120901719)) (node (lf 9445881518900173848766) (lf 9003083062545895768114) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14295670937) (lf 8043708244528061857822) (lf 14295670937) (lf 14295670937)) (node (lf 1126004373065261234) (lf 1098976176418750514) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 778329) (lf 747680006079299606) (lf 778329) (lf 778329)) (lf 3457321)) (node (node (lf 270361) (lf 9371765743541136310324) (lf 270361) (lf 270361)) (node (lf 5704851525) (lf 675614715862499336) (lf 5704851525) (lf 5704851525)) (node (lf 1957999) (lf 7748434241857140441124) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 24741897609229) (lf 10804871180) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 90162772344844) (lf 7583965263) (lf 7583965263)) (node (lf 135805995245751) (lf 1098969576328740902) (lf 135805995245751) (lf 135805995245751)) (lf 7379409277394614468624))) (node (node (node (lf 40133852274697) (lf 7600833263271384809500) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669491) (lf 801732003941990438) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 108856349114382) (lf 51133398278219) (lf 51133398278219)) (node (lf 3285391) (lf 1098993765584617540) (lf 3285391) (lf 3285391))) (node (node (lf 84022336846697872777953286) (lf 7600959370658021179432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9298010295745849426076) (lf 141304022384708) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1810593) (lf 801723202010497046) (lf 1810593) (lf 1810593)) (lf 3391803)) (node (node (lf 98967590600869) (lf 8855364999165921312826) (lf 98967590600869) (lf 98967590600869)) (node (lf 117661570236615) (lf 747672309497905160) (lf 117661570236615) (lf 117661570236615)) (node (lf 9372026984762097385646) (lf 9224263839749136498724) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3252619)) (node (node (lf 131404458746023) (lf 141298384551950) (lf 131404458746023) (lf 131404458746023)) (node (lf 1522266157846528083) (lf 1098969576328445964) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712114361) (lf 1071954575231434794) (lf 16712114361) (lf 16712114361)) (lf 8043564121643404345360))) (node (node (node (lf 24740957921293) (lf 7896044218846057807900) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076626847213796245654) (lf 97859890659361) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 130849266237454) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 9224444002425929318470) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028833030774806) (lf 9298239969427482083368) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292319) (lf 1157560360539963508) (lf 12819292319) (lf 12819292319)) (node (lf 1892551) (lf 9224263832052555104278) (lf 1892551) (lf 1892551)) (lf 3342663)) (node (node (lf 126455515512999) (lf 9372062995410194464846) (lf 126455515512999) (lf 126455515512999)) (node (lf 50033081294923) (lf 9002812823478508863496) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880243) (lf 801731996492840998) (lf 16577880243) (lf 16577880243)) (lf 3391869)) (node (node (lf 11879702673) (lf 141303753916430) (lf 11879702673) (lf 11879702673)) (node (lf 14832804051) (lf 130849266237452) (lf 14832804051) (lf 14832804051)) (node (lf 140204578791643) (lf 115454224449578) (lf 140204578791643) (lf 140204578791643)) (lf 5829873772398985314328))) (node (node (node (lf 9961593105864873598982) (lf 7527046288075924013086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416622745) (lf 141303216980010) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 1126030756914511886) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 9076897093423981297774) (lf 3490073) (lf 3490073))) (node (node (lf 1279072875734892573) (lf 7822347324439237607470) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564833) (lf 675614712372772872) (lf 1564833) (lf 1564833)) (node (lf 136355549855912) (lf 8781397866791225835556) (lf 136355549855912) (lf 136355549855912)) (lf 3293523)) (node (node (lf 97318121808009) (lf 74769609531400) (lf 97318121808009) (lf 97318121808009)) (node (lf 52232104534031) (lf 90162369511436) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104664330421) (lf 9224173768856100552742) (lf 139104664330421) (lf 139104664330421)) (lf 5829873768000938803216)) (node (node (lf 102266796671155) (lf 1157555956185153558) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311441649815) (lf 82466190835726) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345000124) (lf 1071954575231582258) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8043492068447412797464)))) (node (node (node (node (lf 2617368583) (lf 7600770212876601507868) (lf 2617368583) (lf 2617368583)) (node (lf 16443220149) (lf 90168611127332) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 91262283989006) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 108856617779268) (lf 1056889) (lf 1056889))) (node (node (lf 116560313417880) (lf 7527046293573482151976) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107765) (lf 17247584324) (lf 8389107765) (lf 8389107765)) (node (lf 729169) (lf 8781397859094644441110) (lf 729169) (lf 729169)) (lf 3244331)) (node (node (lf 1319065) (lf 9372026952319524274228) (lf 1319065) (lf 1319065)) (node (lf 5167947781) (lf 738665108498317320) (lf 5167947781) (lf 5167947781)) (node (lf 69826438094895) (lf 9224173767756588924964) (lf 69826438094895) (lf 69826438094895)) (lf 3285391)) (node (node (lf 12684992677) (lf 17247535116) (lf 12684992677) (lf 12684992677)) (node (lf 14027448525) (lf 90164919828492) (lf 14027448525) (lf 14027448525)) (node (lf 9372063017957968363734) (lf 9076743931454231822374) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 8855148803294062952464))) (node (node (node (lf 79791760605864921497911300) (lf 7527055294175667142684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015642841255) (lf 891803990382395425) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844770185298) (lf 137447141097486) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3350935) (lf 1108016358136594500) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279848181766) (lf 7822347321140702724136) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8523341883) (lf 1157559257941311558) (lf 8523341883) (lf 8523341883)) (node (lf 2105553) (lf 9224173760060007530518) (lf 2105553) (lf 2105553)) (lf 3375425)) (node (node (lf 12081004709) (lf 9372026955618059157562) (lf 12081004709) (lf 12081004709)) (node (lf 1646665) (lf 8781397851398063046664) (lf 1646665) (lf 1646665)) (node (lf 1657395039200477232) (lf 1107975676206071844) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3408249)) (node (node (lf 130854635831471) (lf 97867339808782) (lf 130854635831471) (lf 130854635831471)) (node (lf 120410953392339) (lf 108856349114380) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979451) (lf 108856349327402) (lf 69827377979451) (lf 69827377979451)) (lf 9297978747454954586128))) (node (node (node (lf 42334217805837) (lf 9371900838335818137628) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655849) (lf 10805084202) (lf 3825655849) (lf 3825655849)) (node (lf 8389369885) (lf 1098987168514752526) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 1071972167417741386) (lf 3244303) (lf 3244303))) (node (node (lf 12416393353) (lf 7527109346167288709164) (lf 12416393353) (lf 12416393353)) (node (lf 17114325151) (lf 675614712372756488) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 1125982378402594838) (lf 16040911015) (lf 16040911015)) (lf 3162443)) (node (node (lf 22542605918217) (lf 9372026971011221946454) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1071931485487398920) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 945847186716180518) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506557)) (node (node (lf 16174686381) (lf 738678859641421846) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269854716114) (lf 1098987168514752524) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034555501134010) (lf 137447141359658) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 7379400274593406222360))) (node (node (node (lf 26939175854089) (lf 7527055295275178770462) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 135250735710250) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 738672805079711766) (lf 14967070935) (lf 14967070935)) (lf 3408159)) (node (node (lf 1302559) (lf 9298086850338686091310) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 74771354206216) (lf 1548449) (lf 1548449)) (node (lf 1958123) (lf 801730896981213220) (lf 1958123) (lf 1958123)) (lf 3424599)) (node (node (lf 11342749833) (lf 141296371531784) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929432590) (lf 115454223958028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513849524) (lf 1071947978161815590) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7379400270195359711248)) (node (node (lf 1482805) (lf 1157560354231730198) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 82468338319374) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243663423) (lf 891810587720859698) (lf 69827243663423) (lf 69827243663423)) (lf 8855193843688383250456))))))
set_option maxRecDepth 524288 in
private def p28912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c31389310c5224bc31289330c3212ec25a84ad03520ba424d849f082e1074211892b125220241ef8561012a025c427857b0542152c2f6840b0eae0374320862f0e4e1f040e8853e85d306a431286230c4e24c449984bb096a0ba42b0856507be24a2174c6230c4e24c4314892f0c4a24cc30c84bf061a0c2c22e884f08be0a841e885ed05d209a41358757116a202432087270a7e0e6c1ce89230f820124045445d8c52188c3138931125e186422e85af0e7e1d043a286410c86191c3ab87290cee18dc404811701b600a431787c10ceb07441ce853e8c6f189431189330c3202540498929122e11642b1c29f0bd9117613582671012024c48b43d18542117c2d785ed0e7e0cce3ac87568353188c0d488b50ac60ccc1e8845c8c5f12fc186830b0115117631486271d6e13da1e8c6230c5224bc0e78627126209a430c802902ca1a5434b86430c8a1ca433a853f09460e6c1ce80db12461f0402288088667186431286231266189c49883b3035222d413483d10ac624a4314892f039e117425f84bb093e105c20f853f1256248c39483c10c86132c34a833302ca00a41aa43d18aca107422c85af07a21bec39f45638352189c31484f7098e188c31389310c4a24cc2688eaf0ac62ab20d4c1a909df153c75741a98c46189c49884ef0c520574312845d0a1e24cc18381a9122e3cac2ae84cb03fa09fc2b184d909aa135c5278ad7157e3b940138ad902961a2c347862f0c6e1d2439c85cb0b1e1ad621a83e1079506a631186271262248c20f8629125e0e6c31289330c320c2c17c856704ce16bc27a84d909a61d045278ad10c861ca429f81a90376239a277c6290c4a117428786230c4e24c4499830706020be435a84ef099615742ac8f2b122e159c29b8f688d6b153c27784ca8a13073c29f445d8c46189c49886251266186454c81231242245c09f8567053e099c2848205124a1ad422e86430eb617b2490ca991ed6140426286230c4e24c43148625126612fc18082f904220a5c49085370aca24a47a68515026a13da7b5c4c91ea93da614b8920953318a431284bf096a0c2c18081a106d6145229bcad914f60a1454c45358a6e131429a4f6788be0a843afc0f70cf6191c3af85ec9dcb15647724f658ab60a540fe4ea58aa23a927b1c2851d8702447614f579eae3d86314862509fe14327afc3bd0deb001c37a871f0c693d7626d852e8e8f137419e464b8e8e192a772c6250c4611342ee46938d263b941964f579eae2aa27adc3ff06793d6621e83ba9eaf18a4312850d099213345688f5509a2289a7aac6270c4a08842bd4f538c461234261425d858209741774f4783b604d40c14f41894a3d041e94761894a18143b0870c8d6719043598204854f047415382cd061d3af616a814f1e8e3af27a8c54d09953d3e367832c9def06ac77b4f4d88ce0daa7a5c6c105dd3d2626c815a8b4f05bc12c45a38b46131c2d34f4784b23d162ab81fa9e870a140f84ebd829e0942450c1b9037e137c0ac46699d7a19a2164c8b5059222827a0c70f0df71d6437d47158c8e1c542524f3f89520e1a35fc25d0b0e0bbc30286bf0ec31d8c3b04f3d8e9619a279dc5010a253c6e78d86689e730a4411f855b03f93cde3fd85670ff13cd62808510932326444c7830e9e67076c155813503413cc608f80e109760c3a797c7430d693cb62a984ca9e5704d415582229e5313942654f278a02132a52dca5b14b20c3a792ca33146a0c3a791c4d909953c8610b816702793c7e38f86a0885f10bc0704f1d8422026a750c3591d420632070c11f01c1197632e8f1b8e961b82768ced10d153c6637186f29e2f1c2c3a84f1580ee3c4e78486d09e2300245de4f0f89ba132a786c0771e171a34784c7370cbd3c1e26d84ca9e0b1b3c31786e106b13c0e28184ca9e03134c30385a88c67197c319868d0291181630d86049dff1bcc3a6c7370e993bf6108821517491bb639287630dd93bee750835a9df31a9c0c54ef78d4a1a9e54f869c83371904353819a9deb1a3c336c71f0cd93bce31486250c46256428d89549de306b40d989bc9dbf3b7c19546d58e161b52777c35d1ddb3a840c746a58356063a31fc63f0d493bae351863b800e18e631d86389d2f3a5c1954ee98c7e1a4a773c693065e3b9631f86d69dc71d2c32e4eb99d720532770c3ff01a53b7e36a870b0d213b7626984f49db705740a54ed9877a3b5e769832e9dab134c2654ed38d9e3b463a586f08dc71cdc3714ecf845a07c2766c22d07ca3b0a765cec107751bde38586f69d931c7c37a4ec7804e052a762c1ad03153b0e1de81f11d831bdc38586ae9d7f007c0d9814c9d7b1d2c3544ebb82963ae6345862f0d5207c275bc6290c4e12fc25d84d71d6b0d5427e4eb39d0a1aa2758c35f0a1919463a386509d5f189c31283d90af13ab638f86ac9d570d6c754c0070dc63a9e39b8630953f3a140a44a219442134454f4ea58c4e1894109857a9d473a7c1ae4ea18d463a7e38586e69d3b0dcc74dc35d1d330cbc74bce8f0dc11b263a386c89d2b189c31183fd0b3d3a4e3148623120e242c28c835c9d231a8c0c74e8f8e961b3a34fc7370d3d3a361ff83ca9d170cfc27a4e89829a3a1e34e8e858e961a2a741c373065d3a061b9835c9cff009c0a64a49959a06b452449f381220234524824f13e539f61cd81cf0a79) (ReplayFast.packedGroup 6 0x5323a2c5870b951cfe1f0832e8e13170c2e080da8d8f1b044a885bf129d1b063128623126a24ec2de89388d3712fc26286290c4a12d41b5850c8d33188c06d890b0b8223c2349c5190f7201ac4434685844a053233dcefb031919e628f851d00f519de3d987c900de1e62338c6710f3a01bc3db467180d601b4442465f80ee001c753865e8adf15bc26545098c421422333c1dd010d192629083591d3e1c82321c4830c2d190624484088c5f08b4142814d0bd73a1c0c445e1874e118c261453d8c4214f22d7c3af010d15de2bb84690bed16b615085ea861b124416f86170c2a0a7e2a9826789aa3c9a12ec4ff0a71071e14f861d038e0974133830c8b0b041421f87090d090c3630e84590ad617b2135c54f07b20f2206bc4a51236035a134c6930295070627081c081b7073406d89d5099a271206dc6250c4609a425f830b061a036c04487d500f207344cf84cd135109a606d81cd130e13344bf40db81b60d4406d86290c4e135c27a41c18aaa3a5206dc6230c4a12fc185830d01b602243ea86290c4e12ec1aa87450db616b206dc6250c46189c4b5858504d616142d785e10c4618941c687d5023200a413487170c5e1cc4363869b0cee189c4b581c111b60124407842301b518be03d86190a7d07060ae86290c4e058c0a08933038109a63118625071a1f542c285e10b5e00a4313896b00f6186434c872f0a7a145c0e0814102ea236c13481628bc31894311807b061a12fc185839d010e1f522d7c07b0c4a188c0e781d111b6011c3ea45858c4618942c2880f0c4e18a427e817500861f542d6cedd038312fc256830b05f207022c2c0d5009a0e3625f830b061a021a0e0c38d03821894311895900f6245428e86250c46256431489150a6a01b44e844ef8e5e1c5c333426b84d209ac46d8049101d125e2a5845d89aa132a20fc1151ecd10761ff80cc882f1c5c33d43d18a96132a171c4d706790b863148627157d099e19986c084c7135c26540f789a22642045c54f1d190206324868480f70734311862900f6218c040862512d20394073893f12c6170456c85010bc10206311862900f6218c31289690c4e259c2b28567126101ee31286230c5225a43138967097e0c34185830706020be403d80a50102022c79887d3101a03dc323805912de00d446c862f1352159c48f81039e66145207bc6230c4e18a44b384bf0c4a25a407b85651e9a256a07bc6230c4e18a44b3830b05f20c04183807b014a0204798880d04d6108c31289690c320f42040c6230c5200a4040880d0c4a25a422f82a10c4e259c21180f681031894311862912d20a8422f81150c32020207bc11504d6036c32180f6810324bc3af407b8c52188c3128969054201ec320845f0cf201f608a80f680f7188c31481150c4e259c338807b101a108c13580d680f7188c314807b123e1cfc31389670c4a0c1c17c807d125e025c4fd895b042a10740408263035209542a5857881030c1c49789fb05f2188c313862912ce18642d6858104aa06a4277875680fb188c3138629097e0c34185807d0fa6022c021804509f901f631186270c52259c133895f082e1c3c33f862512d2117c08a861902060b8413181a90186037444e8477094a0424040807d12dd040e39f86230c52189c4b3826712be105c387867f0c4a25a422f81150c3224bc06e85ad0b0a06a4061889d08ee12945688103010225ba133c6230c5201ec48f873f0c4e259c30c80c70352098c497809708ba256a03dc6c10cfe19c431286230c5225a415081150c4e259c30c84bf061a0c2c2b3826713fe20342d78497082e107c4af894505c60314063889d03520b0c17780870fa601ec4c642e393f60736490862e80f718a431184bb060e0b8c0e6807b11b20424024889d018a03824c6c6230c52189c4b385af083e251420b895f092e19c44ff880d04ce1b0433f862512d20a8408a8619131a0314063889d03520b0c1778109039a01fc46c804912dd16be31186290c4e259c133862512d2159c2d74ad18e1e19fc31286230c5225a422f81150c4e259c30c84bf061a0c2c2c281a90186227423b84a5020601f404387d293ff099c08a842301ad1d5e31186270c52259c25d84ad13fe102c3ab46738e8619ca55fc4d709ed252627f852e928f13fc298493389a613da498c95b0132247a497c6250c4618a44b4862712ce15942b3895b012e247a495c1b1149924a60e4853e924b298c55481ad1479248e06380e08ac7159c2b14921897e12d41b5491b8ce61d0c38847098c921c22392c7250cfb1d8c33e491789a614c247ac58f0d521cce3a58732916b05a409e480987723b040f646458c4e188c404462f8c5218943228f550c5d213e313862309c21682404c4070b3d1f063478ead03d9034606e80d08eaf16144af47458e8a18a431384bb097e3ad23a2c6290c4e12fc25d830b060e060c1aa84d909e916be30c873f0b5d1d06110813e8db718a431384d902d613da34bc2530d1708b40d446478c8e189431485150c4e18bc09a850d098a13da323c6250c46189c4a389491236191c2b3862f1ec204f40b58ad114f6188c18582f90376293c0d688f48c5f1894314862f0a29191e31486270c4a15ec322c4c90a19190e33c87590ce118de322872a8c5f0c2c18081a0893f1cb436d449b8c921a6a22ec41d0b5d0ba626881648353)) (q (ReplayFast.packedGroup 6 0x2a1e185830706020be47788fe11e49275653d81b113a92a0654385fb150123b628c88ec944f134436d8a2692cb0244313862301b625942b385651d9607b2490c6290c4a1324490850c9fc306c40d689b69fbf189c314869b09ee13d425f84bb06aa05fc54c4a3583e604fa3b3c6370ecd25360b48156922728d4314851b0b7a24dc078894c91d3189447f8623120216fc2de88e901e223ea486c6790c52189c311890d0a32244a7eec28513f5251e34d86290c46251a7edc55b0db93f660de81bf03aa05624e2c9c3138a130a7ebc559089a0f227eac6cf06553f4e19f84f89d6b068c75a4fd186e60d627e7c0051d113f3603386598cb21ba27e5c54d1f513ed60488fb49f933bac0c646558caa18c27e3c44d04d51b7610881fa8d770a1c21f86dd0d753f162818ed49f870f847e0c44d1f153efe117808d03e13c7e0c88f1e9f7b088409e4fbb8556074c1874fb989ba0ce27dbceeb0315051e11681469f6b08b40f64fb383fe04f27d8c71f0d1d3eae26c8faa9f5f008c0a54f77811e0fa41188f769f5b0e8c19c4fab82d6055a7d4c21303f1086610c813c9f4f05fc1a884f89f4b0cfc1f0833a9ee73dcc3744fa3844a07c27d0c00d16393e7e31f87229f3b135c19c444187fe3d6c19d83a108813e1e00d8f8688830cec7c5834d08813e6e75686349f330b540df4f978bc6177c16c86429f2b053c27e4f9384e616e2356c38106920ce212dc18d0d5a07ba12bc25b05e6095a7c8c43506be0d6a2c2c4710b093e3e1eb83c8888f10d41f08f8a8883110422384c29f1b35f40d58c549f1715641e54e9b9d360ef27c4c4d902e608e40ac4f87802a3042782c3731e0a3a0a7c2c35d1e320eea7c1c5f90b1d3e0600d832c9eff13640da816f02ad3df600a8bfa9ef7198c3514f798dea0ee27bbc02301813dd6118802302993dce31f818a9ee306c40c54f6f80163a527b6c68305dd3dae38f870c9ed306ac00f814c9ecf3a240c54f61804e0cb27a7c4f909ea09ec21485b89e9b004c0058b369e8f1a7c0c54f3384fe08940fe4f318ab6140c78747158356062a2c4c58d0b12186c16287150c053cae06e80509e3f057409d4ee59dbe3b9274cc02106ea3a641ac4f17802a18ea786c63b0d5e07b2779c6e906b13b7e1468ede9dcb153428185e50bc6182c2f8830e9dbf0a4c1874edd88660282032c07900c93b36012832c9d7b085439b4eb78122344275ac22502b53abe1128f649d4f0f841b6833c9d373c641ad4e95802e18ea73ec6570d452b6e0d1818a95a30db419c495f802a01e400486310caa0192494c55b048607f2406c2431ec91d8e0f7818d0eb307fc3a5c191027d1d0e28184dd1ea11c5638a87688e6f156c14a81fa8e5b2034284470f80421c3a38bc1ed0cd202f2388c5f90b111c3e1ba832e8e1b163c1de85f9086a1792385c463089d1afe16286be8b0b044c2c246938a3e1a4a383c26f1d79187e012895e861b188c18645ad8c3a16b22b1c61f0ac51c0e31089288c03186c30046038c36180a29fc6210a7d036608b80d88bdb18742f645e98c3a17a236ec7170e0d1af638b86dc8d071c5c341462d8d7a18b2358c6bd0d6119be35e866e8cb31af432c464f8d7a193a32bc70b0cad1bae39686ea8dff1d0c37f46b78eb21ada362c7630e05195639b86548c9b1d2c32644a58e22129231ec70f094918ae38684a485df1b1417740078c56001a316c63d000d14263168006820b044c08241078226041a041c11901050426089810887370e6c28446438c46190a2bbc6250aed199e09086668b5f04842d746758c4219d2322c69b0c892afe13a8f46874f0e9c7a64a358cf23bca042c121010902260908088810f0484043410f8236043a4ffc6211cf9185e31186168b73189c2dc46158c461852309c6230c25184631186108c1f188c30745f78c4a17da361c2ef0d861a563a1869493f707c4356818c935307c40c786ad9e3e1ab24cfc3cd086a0eea4c6c3e5087a2634002899186ba3c641de498d87ca10f474d438f81223b321c4c1b30362356a0e1c38f09560e220dec1bd05ea070a4c3c54f099525fe0a784f684d3009c134472b81220ee2389c39d094a1c4c396872b0ce925be2ac84ca8dcf008474d46c78b963c5c37346358c6a001a2cbc0cb0b2e0332360c6c10e121b1a49bc07b0c52189449b46c78c4a188c3634937926e16fc4aa496b80f201d24b3ce8f0d51258e11283e10ead199635e866492c33c340a646638e16198a4afc3eb065d1f3e44c80690f9d1c065648adb0fa62a02318c631000d1bbe377872d0e011ce6197858d0da61c7e38f87388e9f1c7c3a747bd8f7a01ac444492b925606ac0d98a76925724ac51a495b865e2566747869c927b18a4312807b12c216fc49e4957865e148438d86d092a7009c76f8e7e927324e4197495192621b4238dc7370e35253e754835c928b17ec2e5493f95661344516493b829a18e600386390d211d5e013875692731b4449ac5fb12631cdc38d8522925f255c47e851b12a5247e0cb818c9237090c069491587ce0094407489d8daa0cba443c5cb1dfe0ef2442c02507d6203e19786cf800e1b3c3a5862c901b1d2c7a7469795020c2c17c830706023c9434b8a5a8fab23b42df890e8fa71894311890111fe1f262df87b98b7a3bba3dbc5fb0a451d7e37085230e331d2c38c47579dce) (ReplayFast.packedGroup 6 0x56416a826d008d278e03a8f090da20caa4ebc9d713c60de41be8dfe93c738241ba8e0293af31246218373188927560b58279027927460eb8086937b12344dbc2d90c25178623f85e0935f10f47c2496589ba14ca32dc6510cb5251e0bd813c92871094207493f82d204ec155813c927b05ac09d43bd887a0ef249bc39f071524be2468614925701e45cc49258bf21792490c4e502b5246621e8990922705d40ab45e1884e1782488c37906b9243638f871c921709bc477490985ae0324245810e920f0de4478c35d0cba01da477c1db054a0c3a476c16b09b213ea474c121023e23a222ac11b023e1152474c1690095239608e811f1e391a6e270869a91c32a24444c4d1141d221e08e811f0139213e2ae83c6900f143c28882af0fab11b42fb466f89ca0ce2060c0c1065e19bc36b47d38ab607ea3e7c55b03f11ef6115808d0f7318e40a547358b263e4a384c50309a63d42380c2ab054a0bec17881fb04a91b6e2008555078d1b0624482d90b36184a273c50509ce132a34dc40706791a662a98f068d171504269867905ba14ba33cc4d30a8214ca323c46308ce0f2213bc3d70146027413b80e08c8b1504288462982e608ec0ac4047808e3eea220c0470881189e0238ee48c4b011c76f45e1808e1782153c047054d130e02384c2861f011c18746238b0e148a30cc021065516f637b83ba83133c7c0c445638ece14f229bc2cb0c05105e035806901b501f620b807c8a37068c4d444bf8456008c75c44bb811a08ac0f644b5880e094a256c2851351115612180ca884717ec443438d9ef601da185c37500420c1e74b8358860308b43ab41c18382143a17cceed06b107360b4813a838306441af80da808f2a6436d8046835305747d9410389fe132a06dcf7306b1011e023830b05f206e2044c25502b101ee0d9801f0291011e023850112421a6c2654047808e2adc03d84d1145d01ee02389210d36132c2808ab7099a3d5456c40478d1601ec4a380471256274203dc947008e2b0453b8aa912423f7c34d808906da01ec56a80db0e1210f40c78acd0d3a3d6c74289f7144e3dd452640db928e011c7ef892114ee022403d80db1eae0d7c1b68623158216ec34d84b5095a0c1c17c890b06b6113c3728f5b0e9e172c13f8285152a07f40fd869904b1036e4a38047158229dc55480db097e12b41c587d281b7251c56085bb12423f7c34d84b5095a0db403d81c10206113c7ad80db128e2b543138625060e0be448885830351070656a869b0c4e189418382f90b7a10f44888acd0b063d6c0d4c8e5144e0962081c6251212036e2df8f57031e0d7c77d407b95821a6c3138623038219142cf8acd13ee0f84047843d1d360d7c7ab4047808e251c25f84ad071601ec33c891280f73f7c02384bf128e12b41c5807b071a17ec2dd86290c4a12d40448519121e16f4483844f01de070434989d6811312fc4a384ad071623a203dc5fb0b7612d4256807b0112146436087010382113a044c6290c4a1f5203dc6790a3624da023c30112423f7c4a3853700f6070417c827f0d3612fc256838b1eb6043c02381f302b606a41c68103136e275c11889ae808f12b417c810f0d3612fc185830703f2089412c815706720cf41f080db0206011c04441038c46040c3de89008207188c33c87ce81b7189c31284bf097612d425689bd13ae27142c787350d3e063c266857b13a901ee2dd85370602040c0f984b5095a113c06d8fdf128e1a6c31184bf097612d4256838b121a0cf403d840b048a2a1c48588e112020dac0e685670c8e0d5c562407b921a036c03d86230c32090c06380c9150e201c444890b11c2240408b842308f611542b1839705c30ccc31e4103860224847ef81f902060b8229bc301124207f41808537124207ec34cc69b02ae040e3148625097e12d41b581028d2f18dc33a45378a6e0c1c17c82591fbe251c34d84bf095a1a5c1c58f5a8d2f16ec25a84ad089e2a1c34c45378a6e0c044a385bb12423f7c34d86270c4612d425681c10c8a167c122844f07c21a6433c81ad124a29243608a4513c610f4198808f1d360c4c4a1453794c60c0429b8a7b1d4a13445054537899a298a180c5bb0a6e0c0454086970d171b6c54c430185f20c04183830b0a6e296c53685bb052e24847ef869b0c4e189431184b5095a0704427859f089e29c411283e1087a024449e8ec3077a1be435881ed03fe1a2c4b289f28d17146c76545378b760c0417c82971fbe12d425685370d16246449f868b8d1618944978a9b15920a1447888ed0f7223ba510cea30d4523c60d686db14a51a2e478892f15660734345492f92423f7c18382f9109e191436d825091e316ec7ef84b5095a23c448cc1c1089e24bc51048f18c460c1c1808a9b039a28b41428ad70446080448c468b899a2b5a29bca990b020c1c17c85370db6094a29bc69b0b0217ec0e6853702b6133434545378bf616ec18082f9052e188c556853711e206b452784d10db628aa4f9c57b0a6d24be18389211fbe213c17c864504a2050434d86230c4e167c1f082250382251c3148625125e2b34548828513e626a44fd81f10cf2064435785151d3e27ae1af8358925f10f47b18a9513d6023c1de86f30dc60d7433c8e92921b243431486270c4624ba345ca3d060e0be4129868b15153b2e2df890891db18a431188ed11e1))) (q (q (ReplayFast.packedGroup 6 0x134469c50b789a233d285ac4d11a0d42ce2668de09533008c1158a98a163141c2bf440389c2100a857c1b1031d41c6011822b20e141ae270906aa15b0a1454c50ab8a3e172a838c28520e142a621e82851ddd429e2668c6ea14b13347375081803e0a1484050a3899a33a2850c4cd1961427e00a8b42a13b1334650509b900e04fa7a3c1ad1e8d4266348814aa12f122430a496f8a0625ba84acddf0a9a376a836c5e70b91167e836859ea1271c7c7ef493f91d224fa848c54b212118163028109010302043b54f1f835a18ec34886a31e3d42462d8857c9df3088477c8740a11f0db434d4ef9827a06440ae8ef8a11b06b478fc18b1e3e0522845c54d1aa13c0e2d8859e929b156c781493f927e25340b481cd02b204f40e982d515220c3a4f9cfab02d604f44f9813aa11308c40a5506b8b4a167c835833ca10f1774842c2d30c2d420e10e813ea0971ba41ad50299f6619ea49dc023045624ea497c01f209514b616e852d125d08e611c9028a1033bac352507f84563c3283ec1b300ed41ee0088ba0a0f308944904adb83222b6a201c40307060cf283bc01715f1412e31d904aa0eb00741fac1b11f6d0d3e1fa834f067541ce16a81b8a0e306b475c506f803a18b2836c5a520d70b644975069845e3f7a373c3750dcd419e142818e9d9b00943678ecca0cb1ba47e85063802641860088b9e8e7f0db439f505f8c0e17927bbcf770b51283e1e78a0ea0bb3b347698a0ea0b72e5c0088d00a0b307848065057809616bc028505582c6126c39850538f82052a828cee300e53c560108f150655413e1f5822f018141360128c7ca0971a8c38a495783620df44ab50499e1201da7bbc5f90a453bd677a8f769daf3b5c1dc451b844a146a823c3e50659411600d8341065523d611788f4a07b009481e504383ae0c3a81fc023207d41061f38025065d40fe0d68fb6a07b0f9c76b8a0e9d9b0f9c766503b87ca0cba81cc3e1202940de1ff833aa06b0f9c0128ed89f0b00947c2415582e60552819c3e10b4940c61238f649d833b041dc408985ea0c0c0b780889f030d047c0502f859a0b3c490502d859e056a815c6070bb940a60b88158a04f047c08e809aa04b0fc41a69012a04706fc0ab4a0f811e283a810c24503f10fde1a683f7067512ee10084baa03f08047da501d86da2a0280dc4352031402e1a8833a9c07101c19d442f813610bc05146f58dea0eea389c0911c051afe30d86be8c4318843894a87859a2a1a3dec0230f79030601280c08883135c220453389ba14ca7fcc4d3201507260e48ff89e0f00947834a6d84de29b2032c00900c91a662818698883f187420f4f5d89aa3d727abc4d51ead40662ae83ca959b140c566467989fe19e2314c4d50c511a2e27f868a9e03154c7805017804e052236ec55d0db93e9e26b8fa68d5b137435645ad88be16b27fbc2d31fed4056272833c9503135c5404a4f85be293a809c4e5067527de47489f68e6b10a439a50118aba07f2807c55d03f540361d28086a017150427b500986fa06cc3ab500789be06d40ad500587d60cb2801c71b0d194006271824f02b53ffe2ab824703f13ff623285f69ff7074c0dc45d1855217442fb4f4b822e09947a54ff98a3a14f20a7c1d505aa053c0dc4ff78bb63fd624186149fe73c9c2fb4ff188be17b276ac54b1fd523ee28085411daa245c2e6850c912f046c08e80f28f97048408d88970f9601a447d4fef803a253a7f6c613122f13fc2a089169fd7136c0814fe98aaa0ff41e54fe78aae3f827f2c30905ee06e426f81be9fc718dc29f4fe189fe3b527efc5fb0b1d214e02b88529f77154410a81fa9f6706443a04f85811a18ea7b9c17f00953d8e0bf813a9ebb16c427a4f578b6213da37fc3e50601158e0d580da85df0de40d880da80fb01f417745378ac6180a252c47d0a6d0fb625286ff07d93d562ab81fc9e3b0a240fd481b822a04640898777008a206a783c11702260f9c05c4eff8362148277dc6130e12185a778c0911ebd3bb6013862c91e30de40d988f09dcb0cec1d0833c9dbf199c1d283b10a693b2e15981d303413b0e2a98ea58a0217921c6c38d031d3a5e280854d0bde178a749c01506f2253a701c6ab0de607bc1dd81ff15b30f340514ad783f609b40fe490b859a04fc485813c95ab0eec77f85c8959f05ac0ac44b5860a046c17b811f019612d40664acd8c0e3d724e9c4cd13a52b261f48ec2952f2a5c2668a8893db13344f64ac5959e133455149c5936612f425784c1096e13444e24ac189a2287255bca5f09a2282220ec11b023e1072559c5b10af528962688a24955b13444f6410788fa0b2c0834aa98b6213ea54dc55103f12a667cd81f0952b048408f815d006a014c4b645d98bb218524e8c3a513a12a4613a826d02b12a2e108813c950f0c3c144825495030d4419c4a7b809601441d7866694ef290c11889f094e300841ba880e94db09b409e4a6380a2012c21383af098510460e8839d0a79103620884a90819296e213840894a701a41638108949f12440874a4d899213140ad815903f207f416781d504ea083c1874a49885a109419d4a45894e12cc1c54a3d833e06741874577855e15da299c33d0a6614d428186c0945f136427c4a2d89c63cb2515c64b007d289e124815a941f0f9c1dc4a0b89b205624fbc16909b23eac09e81cd13e7) (ReplayFast.packedGroup 6 0x12409e80e51d96068417a87ee8763046408987f7026e1e3c04a879b0126037407c80990946128401487970cc204f40b480e50e0e142c3c883b10f3119860d081df03b6142c3cf878d07361e6439783110d7a0d1a09bc7f701ca02fe0c88119012a044c3cd80930f26037404c8117044a1e540c287910e0e1e3409b812513ba039c3ce89b1003a01c4330866d017e0f841da83c514451fde04a809301f203ec13880990222044c0218045102e04dc36c882501ca1fa63fc811301ca1fdc40c87e8904b0b5482146d9808a025404980fb0946128424e8113005221d443c8873104a0d1c36c86fb0ada0f4a412c31110ee20661d5836a902f07742b381a08feb07740d047e98fd20c443fa47fb859a09623fcc88b030a21f23fbc99b032e284a3fac88f030a220a3f7c23d1e8a07ec12c84c702ad1fa643f8185111908163ad8f2f0409159e021809302790ec618889c1035628e2126c1850fd908f6128825509c6055a0f2c3b103c902ee00f866b2131026605d8567044204442b385c114da08f445a813f04a60b5416b82d9146208f404c89e5022e044c06e824d0fda26e476f81b314e517062a882132295093608b811902261dbc02582d721bd08f62b3809913ca08f412685c08cd7007c31d45c18222170405d456585620c3c0ed85648b8328f43a045bf88d60f7a2b2c1dd009503c61f483b88177297405bc4d1140d026604c8a6f011e089452e80b714ca045c08c811320162a041f0836d017619ac784856500e626e205bc08f004a3c1c79e86f1141e29e405b8a070026142205bc2210b8102660788a57013202dc2df8a07040229e41ec826b01ce028a2dfc22501e2295c04c85bf13ca02342e0c13d02ba05a45188023220e19b43478fae8b7f026406e80a107b2159e52e84cd14f102de11280f114ae026408b8113016e279406e809b01c61fba064c4011f8102660ff80f114ae045c08a8113044a159c2df80990fae02dc4f280c901d603b47e087dd0fce2a0c2bb85c10fd116fe11280f114ae159c7eb809d15060ab42df40b7811a02da2dfc09d1fae03ec08b811301ca038c07387f10fee09ac2e085f70ff502de08b8113016d159e0ff8117022603744f2808d016f02dc2b2c01d137103c62ae8565201e3c7439b80f104d640648aa8f8f14f21cd42fb80eb022a044c2df8095102e209c2b388248b7f045c0898f370fdd15962ae81170226083410a81f314f245942268ffd150603b42df809901260f1c3fa87fb0e6a15943fc45bf822e045408987d71032209c04b85bf078e1b04414516583e640648aa8099121203ca8b1c3d52291248e1388922a2c306b40a4515f825a07ba8aec237041207e28adc1b7144d29ee06e8a7aa2b30244004892ea0a7093c0ac4edd87b245242a783c7212211fc76e840e8cd304fc09d81ff02ba414a05bc1ed0cd202da8abc55103f5248e2158922a2ab15741e44139842604e2067c6db0802091c7ff8097019d454e37091518e321eda8a7c6370d7145362ae81f883cb0794043514b921607ea8a4c54f0791451e0f686a91d1e40128a2c2d503b20c3a8a1c35102fe3caa8a0c541227f144428682b308d217da815c50320553b7676e857ca27b0d941ad45c5887a171289dc26d04e615ea89cc4d11ab13eb61a48fad09e944de6e281b31ab144d60d68c32a26706ac0d98db692d73c244b5513182fe2a2a897ca81163d0f4627083d09e5b023c7964145828a06440ae81388d7f11d435f49578042255a044c4d90111188608c8620a1d71394875434f89c20d3a896c555204107261cb81c887ef135c1fb500b89ae402a701c4e11c0544ae0d68c72a24302f489081eca25313446815127835626a225fc1ab097d44962a685011e5117762f785dca2470d4427d512183fe0354050442989b22a04805835102ea121c27d84290815447e26c817502b144760d1836d0cf141fe011907ea237088488cc17f0279445e0068b30a22b07647ab50eb95020d440ba90eaa1ab43547e94f3b8bde3cea889c22d1ed144462a084f4a21f133c6dc510d803e2ff2885c5ef0a1d43fe01383b9065b3b4c1964fd3804e3a3c742832b1fa6405a866c54d21993cb6880802507ce43fc7bc4ecf84623da2358c4d51e5917ae1f285eb07721bc437c8e850d623b3c7da458d8b1a0cfc2d584faa21308ac0f68ecf03e1282e0b58a0a9d9f07fc0f4813d1d83057476345eb87ca3b0476741898bd607fc0f786a90d563a1434f8189029117ae09e813f02ba06442f58148a20f044c08b80b6a20b186c30e85c6a06b10f41b99034a207068c48b510186420c6482e50ff862e3b32559c54b156527ce26c89f2a1fb152c2d88578a1f70d945ef4ac9845e2b2287cc4ff0a2543de348807aa1eb17bc28650f389a23452878c4cd1a3543be26684d11a3543b62668c4aa1d7055c4e8804ea1d3122430750e787d23de2835c54b0b6241aa872c3e11ebd438e2a884caa1c306447e44fd382ba3f4a86fc26f04a5437616f8616a1b7133467c4e799cf2153473b50d9899a354286bc4cd1a15435629d8520a1a714047a850d18c723afa843c5ef210e3a5a867ce851d7d43362f7857ea19708b475f50c9803e18b2863c1a30cf13b6e7428edaa18b10d474b50c3899a34f2860c4cd185942fe2668c18a17b13346a94b6f899a2dba85dc4cd1bb53a560068e94a173)) (q (ReplayFast.packedGroup 6 0x2104034881e81b7036c18482f70376048408e850b05da26d44c581ad108201643da42ed86120bdc0dd8121023a047c29a818b108220143da869d00b23a3c74289931342405c54a833f0c31036e06d89c905de2af201ac49b11ca00d40c884af060a048408d84c105ee0bb47fd840b14ea292c549838b0356062c34e8e8522262b4c34d825113ea08ac47187b100d621ea205c2f71ff612bc26e840b09fe132c2aa85591fd9102e28c82f71ff6130425b836b11f50bb601a89cf08160bb228cc4af05fe12dc17b8297089e225a205c4dd032210744dd89b5137e26b4046822b09fe3f74265855913b10bb601a89cf09ba064417b84b51ff626ec4da89bf139a26b427f80910456132c4fd8fdd04fe276444b85d5122d00d61e180350322102c20e89bb136a26fc4d681ad011a0bb2205c3c3006a064425a89bb136a26fc4d689cd035a0244176c22b05da24ea1e1c8e5093500d624d88e5095e130428b838b006a1a6c270830505fe12dc17b82510816185414b83c30b52225c1fe844e881700d40c3c55309c23c9a01ac4af0982145c1c584bd006a14dc26b85050996102c1e18559030d0f0e25782ff096e0bdc14b8897089e0f0c19e440b897a12bc2ae818788160cf201ac535095e130428b838b06120bdc0dd81910236047c20e80cb096a089401a80cd07c2159c13f85830a320a540c38ebf1486291c21e8a54830f1a34347869f0e3e061c53f8fdf1509160e25784b7052a113a2b3c4af096e225c3e9844e806b089429a849b0322048408f8135009600d40c5869d0d463a1474f81f31d7e225c521853d886a244229bc2f7095e145c30b853509820e2c18481bb093612f4182811b023e096429b88051102240447180ab13fa27842c185fb045a23f450089e91f9616e229ac30505fe0c2417b8534806b12bc260851707160c2417b81bb060a0bfc53589791e4a0de40d980348a6f0c1417b82590242046c1bc8693158e29dc4734535836206cc79240358242047c40287b5006a229228cc121023619c43e5450b86e60de44e444a39442062a250c0cd077e027224ec4cf1555126e18482ff034112663738a8c89070df419744698aa640aa1dac221204d0ebe09a9026868f06ac80b4345811a41fa19bc4bd023a12dc08f9027013a08841ef40db866e273c4da81ad06e6036a19bc37505de036c0d58a4a85db00047b342eb8aa23ea20b3c167040e04f2174c4870815054e263815303f10b9e11e815b05b60c3a172c13d11de04fa029c9d100a50b5e21a826a856310c47c942a789064062145c4e3048a08f60ac81d502b508162808f9683bb155c810416382d604f209bcc2718560dcc612410f826a15fa071c42508d2130a061c39f017f0dac236850e81330a2c3e94049864e0d12022c32706fd010e07180bf0132128c17681150232044c01480450eee206c02181e51022208c024881f201a27440ee88151026030c34a87290a7d030e17682eb02c605940d581971311012608c8113022a1ddc25184a105da0bac024882905b2030c0e489ff102a145c075c1d7037d030e16c82710e5e1cc435e849b068a058c19381411042031c2cd82588093128c25082ed05d6146429e872f0e621af424d82e9068d011607180bf0132127417682eb05ce0b9424c8115023200a416b80c31212043c52784ab090a123c09b80450efe1e143c0878b0f0e01243bc80eb0efa170c11e8203054e07640df90730a2e0504301816309361daa101c4a305da0b9424c85190a6d04de07180c305ae043c484848f040612ac52780bf0132045408c8137008607940438667054e075c29a82b1040a210441b818501d62152102c32704090ac641c8843030a03ac42b4205822a271c55d82050a32211a09bc33f01c6030c16b810f1212123c10180bf022a04643c28781064e013c4e380bf0132045408c814f02ea04dc3bd423d8efa09c411e87ef03ce025c35d83b50f05011602280870cce075c41a883d030a03ac42842a78f12021c33381d7107603ac422818510b109362a084d309f108160d181ab036228fc55d84df02ad080e0718271017e0cdc19e9015067e138440d82d70186096209bc1ab147d038e05f8115022e044c3eb89090fca04643b680e30fb20774043900d0b5e0eac3f183370fbe1f8419380ed15720d5c3f340e3822e045405f81130fae026408c876d026e0ebc04381d701c504de08b8115017e044c3eb809900a2053c071c7db030a03ac3ee40bf81c604640898117017e1dbc10187eb03ba08140bf81368407044c08b80bf0132080c07287f1029e0932101c191027604de07c80e5013202fc0898117026e080c3f581190ede04443f881850fda20941378205840a16bc3f94205867e0142101c2b1034104de08c8113022e02fc3b7809903ba075c3f587ed030a03943f840bf822209c407c80dd012602fc0218825026e0bd407287ee826f026405f80f90ace1fd436c811104e22094022809501f6044c15387e8817f0b9c24e8093022604643c981370f4202543cd856b05d602fc0918204817f024c08981190f2604dc3d080950f3615ac06e80f90406039405f878f0763076c0d04203893a0bac173811902261e34101878f024a081610285ec840709c424e82eb05ce068417a81d30bda1d6c797820303ce08f209bc09301ba03e4138811902261fdc09b878f0762) (ReplayFast.packedGroup 6 0x2a454e811101ee2ad419b801d00ae00c42ae8ab11546023c21e805987d23d7a02bc02b022202a407b822300ae01640cb83c080b3048408d811d10ee204c02c878e80af017c02b81ab036228ec55384df0205017e19b801d0242047408f806f00d60bfc29a80a700be1dc207bc00f078102a6111811101ee06ec20b802b00220d9418283370236047c0c6880310ee1a8c05480a70c7506ee088802b01ee00441118337003a113c0d181ab03760db428c83650792167675483588a33290c2688fab1439113e19b801d0056004417f83c9082f239456043c9823604741b2841680af0cdc00e811d023e063c17f838d0d3a029c77180750792016c02b43c9823a047c3ec805910050c1647281971365017e02f876c85ff18ec74840f782220c1417f830905ee239407b4223822209fc227900f07920f0428c898f0426088a28cc11104fe225c227900f086a12f41e483c10056004428c8365227a1ba42ce89b30426274a2cec3370236047483784178a6a167429a8337023a047c053841700af015c3f04535866e048408d811f0f32029c3ba451984fe113c8078a1d0426133456143c9822209fc227900f042a0f22257c4ff1e1d113e44b84af096e113a111c4cd134d064e4b5863082230cdc29a808d0a32064c17f82f7052e225c182902703fe088c30a81110022002452f8ab5138625f414288e9097e28ea30ac337011a268c4c5899d1356265c30a828503de25b435588e90d3e1a944c94535952e064e28c811d023e0f6404e41118056225c21a8337011a044452f8a6b032626ea088c337011a225c21a8111156a2b2c4ec819386ca41bc82541118242047414281111386272c1b288df10a61f0a088c285066e023444b8435095e0444260801d0c7618c435186af0ea21b8c0c6818f1e863efc0f785cb032606640d181b10d7e12840dd8535158e0ff41c34615850a0cdc04684351d2a003474986a30d5e2a644d2818f1e86264c26f8eb4876b179c5594337866e0ed22eac197031512d6010863a876b2ab419b84b513f20ed44ef459d903a015c43b450b8caa018a25ac33713d912762a985a488ab00d401f43c989a212721e0c8e514290e160138639202d0cde1c283c113320cdc44b811b023e142c06543c1896a00ac19b889704fe048426084b706120bdc1b5859d08aa06e41e085d503760db430b861514d6290c4c083c9143918561b286148c2f048452f8a3b12fa28541e4c1ab0791185618483050306048430a8a0512ea28240d580790f651856182812105fe0c2417b86031e4a25e40af80790f4d180e0cb8ea08bab0c241828183096e13041b5802b12e226cc4da89bb1396270c0cb815f06ca227a1e0c4b5138a047c08d80cd0b3a0c2417b8455037212dc260836b005612bc0dd838706620f022cec4b5070a238225ac02b127a048408f8f7300560cdc44b811b023e12d451a80ca8b37134c4a644b5870a12bc09084c106120bdc52c8a8f146e12d44bd8999070e2a344df81b906ea06ac03c87b48b2f22a4462806f10e114d6090811b11d6224403487c48a1707cc81344bd91ca2ada1e4c079032e1eb20ddc121023604740dd86770792237402b883e879301a40368892866f0cdc25784b70792113c39b84bd110d128621a84a0897b12f425b821507bd12861ad835d06da06ea24cc22504fe404220ec5350d490cde1c28a89070a10d408d811f151e03344df841d066e222220ec3e1070a107424c43c18242047c026438587820e141e4c11b023a047c25043c1870a079c182811b05ee047c06680cb0802094c26c811f02360e1406681e707920f0444b82ff05ee3c9c14b43c985fe0bdc44b83c90ab20a5a24dc63300e9102e1b983068787057c0a44385870a221c1e683c303fe409a1e1c0910236047c06580cd044a0f8440443af9f3607ba1c2caa3158a0ed451242ed897a12dc1ef888684d30cfc13441bb8242046c0dd82ed070a017c3c7806f0f590e16090811b023a1dec037877685db046c08e805b00d6016440941bb8376016417641bb824204743d7805f0f0100c62ab81ba805700c401542518a822b32015c30905ee06fc01540db8aa63c9a018c03101b506ee2aa85530a3104d61bc81b10f6d00ae24d8fab0055036e24d802b1f563f9418482f7037e126c01580db029e126c1da8305097a16e47fc40db875e0562056c4e5159d00d632685088057064401a83c3015a00ac5218a33148228dc4f0808d01b6294411783eb13f609fc44b84350dce26d206dc0ad005600d40c8803101b502b61e1830502360bdc08f80cb019a094c20085970b3a3c9c28c402b806a064425784c105ee00ac4f889e713de009c7fd8387135a06ac1ba80ac80630f0c34c8519005b15547f5402ba04e126c1e1830505ee09442058023006a064425784c1061204d4015802d11420e1c33c402d951a296425784c106120bdc1c281bb152606b428580ad137d00ae24d813503fe0644115811f0242012c1a2802b12f214dc4b8402b8242047c01687a300561ff2016c121023e00c4016877288170f0c24d8121023e2a3c046902703fe04d4025840b1301160e1af867a8acf0a542268896815b048408d811f031620143da88810d3a3a3c30c832f067e00dc056804d12e514de38a85359d0e3da206dc4af09820e145218a3301b6292a205d07f001a2a72176c11b023a)))) (q (q (q (ReplayFast.packedGroup 6 0x8441e087ce83c7007c57e41838b6213147ae84fb03c6060a2eec54d0a0217723fac5550a591fce04790348fe313345a647efa29a1fa632990108efb134c3be4707804a401232dc5a50b420b4c84b4653847a056c54882a28a17083404c409f877e03a404f43b989a22d1a174c33b05d20ce2021c9950772009c00d8a3112ee010c88f43b9877226e2245c0dd01950ee652e8a690022045408c811306ca0dd4031865b00e500d601a8a5c82a7080478641179e42090c1088152816f0e0c3834035806a000c00283b914ca265405b897714d226e408b81150232044c1b280630ca619443268ee30dbe00f4039878f067e0db47dc8a72877302dc1dc8976816f00d40488a57226202da1dcc0350122295c00280030a16279408b8119068200f432586cd09a2411c3f78a06806b0ee424589770032003408b811909a213345038a791f7a057401a448b946213442668a070f9629e21dcc50b13ca03741dc83cd079e028453c8221016d0ee628589e50086034406e80cb09160f843f48a6507660ee43788e8f09a2281c0bf8051067e3d845188a5b02b3138c0ac47ef8fba29f23f6c2151ffd1fae1f283b88fd302dc285914313c9142e28580111329142e047850b14d102e60478117022600941f385091e7a02e23f3c2151535142e08a8119132a26e41b2801d0a1516462c88ff88fcb140c566853903b241ca3ecc2110aae1f643f1c2111e891f7e0fc87df03f51f8610a915703f21f7e13f822508391f761088ffe8fb712843ba47d9878207e23bac0130ee91f5e21a86e68fa7133459647cb8442058a070c22107b2153c2be80e101411f16142825a8f87133457847b582f204ea3d9c5591f891ec62668c028ebf1d7c48847af89723cfa11ac01500f241442844209846a08240fb47ad81fe0f84069428b8aae45740ee84e3048a0a2c0fe82a302b51e9e27083fd0f470f2c240c3c7067a3b9424084611492088a2ecc4c909c20cf42d4848d05a614ac2ec46b78d6e0a1a20cc11708311e86240839f04451e7e21885b88f3b023c284479b811a19b475691208f33135478147978de61b8c568835c85e30bc417e81b88f2b0dd430c47938c3e259c7df47919ee20df44ac86188f1f0de40fac36506b107ce0f981f51f2d1e2e27281588edf198c03a46ed832214da302c2251d811796513824905b6032a22dcfc31a8110862218f8e8737023c48a439584862482022c3950089035e08b845b01ad0dfe1cd803920a901be23e806f0a3e18120e4c1c900de0b1c3b74291872e14740e486ed06fd042614885e505b207f206cc2c308f6042201bc03704c2108406c478985e20bf40df478789020e2a3c2c3791fdd1e0e16e861289df14347658510882308b47864083882213bc041402b80560baa3bfc27b037516b62a783d9078d0a861508ff085c3045422f82e10b5910ce71482851b7d0fb62da822284fb11bc1f640e184fa10cc070404588e60112041c39d0105173e7f985cf1ff90a8e15182cf03750c3e26c82430aa20cdc2654153827e04f40fb8153205a0c3a2b5c0911d5a3b243a781ef077615ac2e4477d8a8225223bdc6ad204a088c1fc838305c51de62628f4e8eef0dcc0d68eee8eeb00340088ae08ee723d47df425d8b96063c2fc81a304b91dc621e8091050a26bc1dd86f30d3e1d34855818e820f1da434181068edf1c94084476da1b234a235fc6bf1a351dae64c8ca307ca3272040c28308fa0a1408280810c011cc62678c788e530d2411147078702088a36cc15f00160e12367c197001e3eda35fc4cd1a211aee2688dae8d2b076c28742a5854a144a349c4d11ad11a162688d808cef02440f7467189a2372a330cd0b099a340220cc4190c79020e0e880828cab11347b291650e6d18ce16a80468c4f1554127840101a603b41e545a389ca405477284810445033e0678401023a03bc80c452d89ae13ce7ad8e8d07fe0fdc2408ee50886088a242c4850916406224ec24f080e138480a901302b60564279849d0a5a168a312c37922a60d7230bc0dd01991856116814d1d6607aa0b8c16d02e206ea2f0c5530a06417a2e0c2251e85159e2ac8f26809f0d4402745659a0e14d62688dc28a33007c0d5838c89d302441ba891889873b9c80b44c1854606ea015c02b0b81038e01580e2897b00ac8a242e580560b92173c02b05cd12de0158564894300ac4f9444f80562a1a220c02b1479105e0158a62879300ac2f043c18056242a19bc02b14990c3e01588ee808f00ac023430980561102182c02b0c4d0bde015862485db00ac7a942238056130a0ddc02b061d048621e8e9a823f3d942ad8295044a3e0c2f2411d848e3d5208dc37502230084367861881ef0f9474c403b8a0228b201ac035007501ae1ba8358806310f41ad402b896e13041b580310222156c0358a9d066e0c2417b8567052a2a8c0158897133a270c04780f720de1ba42508fe5020606fa088c02b00d626740888a5f0062046c79d8aaa823701ac5448031023a047c04d8561066e02340ff82ed089a225c13f825a822301ac52f8031032e28542808f3b02761444176855909d23c9a054c68503f9029e1f3880e80d700ac01880a70ab23f5c1ec806a814f00ac0188f3b05d901ae26884cd14521404793813b09d21442018c031097a044202fc3e71ebd015e26a85a8806302a44ce80a91386) (ReplayFast.packedGroup 6 0xeb62d884d51eae13ec1d6835488ff11942e74479803e126a23ac025228d117e046893a88b3007c8684235801208d2225c3790ebd111627f9140882f023c76641098ab60422207c08d20e1102600f88f087db008c84443ab88fa200a1d4c54b0f310e5e11083c08723134c888437f89b2244a186c4df22b50bb624890dc806b00d4537404380862992170c08d22110b7604885ea85a3023454c42cf8b62152c2bc82af2121087610e85f51565032e16d82d501950216042804c820f041c25242c9890e122429742c5899e2c22148c29118ad0b062678c72854308b41178c9e852306b461a4261899e374a0f0c4cf1c95021e01384c2810b088c2158087010a078420b425f9846080e2688c0883bf17c416441cf856606ea0e4c4d11c4107163b581c51b1e0f9c6cf41c587d20fac6c44119997608b467340d78462386a041c3cd006d01be4138c7c80db10d474e4069974e00446944049899e38f201bc54d0bde15e4866827907520aac0ef854d0bde433428090fd1fc200dc2f185df0c860bd41d482ab04420682023c489210900de2a68fe10bde43f42808037008e17742449086808f00dc2a685ef0af214042da90fd04c611fc7eb8408806f15342f78579219a09e41d485010a1a43f4023806d099613647f082cf0ac216ec02481c9072212ac84385db01d200dc034847508b21d7431b82f7038a14fc431884d0b0e2182034c5ef0a0214341d4806d0092158420f40378bde1404286854d0af216d487e80d7018a433413c83a900da3f8418684cb09b20b3c1318113006e0d7c0c8856100de107c034406f9b4a366461782ef1ac901a60348c611c9a39540d98379108101a60378e6918ea0dd4034406f804e01bc634837308161e0442d884904be2102037c1b306fa2102036c3ab0ccd01260e485ef0a0214342a685790b6a43f406b80c5219a0ea40898037099613ac13c84d91fc20b3c023820304c60e442559087061a176c024895d121e24b444d8969016a161c0374049839e046429f872f0d7a012428e806d010630ac110815f182d080e4a0892711fe1f3412f8954839317bc28090fd0a1a035c1b541198f8e1f443df87bb064e050c28e8d8a8093240c48288f3082600e402441138a02153406cc4ed0995035e2a68fe1072d03161cf87a105da177201bc54d0bde15e42da90fd0a02143486683a9055609e42b085bb01b2132c1318fe109b213ac16781190bbe177402380e9089611fc1c883ab081e029408980c505a206ec0e280370392233446d88bd116620c4400861b08360984462847901ad072622c82a1105d00de3ad875d0ce618dc29f88bb0ffe1eac01b88b082333f5c32041138226125408c8727066617a4462847b10e1046608c847b0f5219d4461411990de1c0c4324113822620b445b87a9118622fc462845f08361882089c1190226235c45481c910e1046643588a70392232a089c11308b211143aa841b0cfa219c4518a530f4903662a685ef0af2140406c84eb099503662a685ef219a14042bc827921fa28bc12682cf0a1a0ea42b085bb061a18041c883ab01b20b740898119118221b445c88c911a611ec3414119823211cc23b88688233046442588c511ae22f44548597064e0a4208cc8af10d6229c45f837f1195044e08981190f190366300839107da0934186854d0bde4334280857904f243f451782cf075215842dd85df008e03a41608203058a0364260861d05c2161c41588ad108e22ba170c2e1119d080e46088d51172232446988d1040611e4341c41b0889180612683ed0bde140428690fd072e15342bc85b51085130646d858711650fb612685ef0a02143487e83970a9a183484343978a0215341f6430d861a1302167c1f31f2e0b341294047859e011a12fc1d104bd036606c88c9115e21ac05a881e81b30b8430087650ed20ccc341845911a622cc4388597118a02d406c42e191aa236c46388d91066104c30e839705c1207e467886b114e01bc45f4069903e1e0403488409097104c222484788360b8222cc4590bd1111630e845908891836255836a888b18f419985e887db129c231908686ff02d40e442dd85ba011a12fc25f02860dfa0efc5010bde15340ef82f70376178c2ef860d088a151c1f644c18a0217bc2a685df01de1772225c46308fe088a1d4cf3b0a0217bc28783a90a9a15e422590fd0a8216d484384630445112e28085ef0a1e15342bc90cd04f2152422585dd1d2e1834260484589a23302421c44b044520fe224822280af091c08e84011fee015a3f4d12d048a138c3f440578aba015a2ecc2470aae047427085d909950f5e22183d7078908ee125823b037520f6105820f0375027e10a91570b5a027c1354059811e016241dd0af0362454434e48398aaa0f2a41bc1911ec520d600d834106e63f52414c011170d209e2688c96904b15040ae8f569047427464b48218442028a353c1ab0e2a007c353481d89ca055a40dd1611d0e3b1240cc22d0295205e1be807b03661a3438d8520902b0374026481387ca3b623b0c00b1e2d17b622c85ec88eb212c42e858710bd0b1e23a82c685930a342ef42c78c361d82037c2c700dd0b162398475118d0b0616482c5058222aa408c1ad03662fda404c4d1198d20166838d0b079e3402401c2cb0c011ff65db8bb51f8e2ee23fcc55d04861fa40fc47f79fb6)) (q (ReplayFast.packedGroup 6 0x3302468c01916b1165e00f892f024e165a467c4d117a123362678e5291971344464c4cf1c49231e2688b58918b133c63748c382be1d8487b48c18026003c5ea48bf8026003c5de48bd899e3942263c1b30c49131626384c51d923daa45dc1b30f6d01b6135806d0b5921f621e8373035a009c1ae84a310fa1b8245bc1ad06e6009c45b48b98032057c43848b79d06021c36881271e8d22d61168470916706b422f48b1909e01b48aa42798b723e4c13c81f891130a14444406d87c201b2448c08d050a002c44848af8a82143a456c243054522ae1f483bc9153005c02c48a7887a253a167c3cd059d0ca619483bc914b0d047ea48a3929e212c7af4889802a002c44448a190960ef244fc08f087a1e12106c20d03ed226e00e8058912f0d940c8895e912716d456d88fa9123005c444488f850a2222446c3e1111710d441c4889a15a3ad417f48878fb6146e88f851b06fd111e4078447129d220e1b98e83088e0d72329c55b0486194c494471186da0cfc38841fb82ea448a0ebc6ad110240943d081d703f522062a7826290eb08bc85646c78d8e0d7202fc02500bd1cfe2aa88748a733a1474786070a06009c7639017044a068c780873f0a7121fe2ca870e90f30dcc13686e106b9196e2ab865b03f9167e2d8854b10f2167a43ece85024e458243cc54b04c61a6c203852b0751167e34d84070b3d02a613f80a890ef0c8408d487587fa12947f4426d835a0dcc43941098a0206b41b988730d3a1b840c78ec506b20d7413f819106be10d479a81090a9209b2439c71921a903c604780f090e3065c40d48019002253a437c373131921b63998508828f051c40c486b82523c323cbd00b06a20f843cb83bc85931df433c833d05921e0a434c679137a245a433c55102052196754913c90c70db419f833890c30dd4822485f804e06b41b98857029921760d185db8322176a42dc19104fe201c0fb458b8346057448b8ff90bf216ac2c5485987fe022a42bc9350d19215634f827f031d165621a8594909b0d7c426459587c2406213ace851031051e0ae824c824b3ed4092814682cf245c2ca86788273059c220813882df138c82990011ffe04740b7827490a7424c36940999e720262428c17506a20932426c1910b69212e1b6903890930f947c042b1849a0ac47fc4847907a455a421c0090c59176620385d890830df40d9808690630f3c16e41e5845a3c3431d81ff0d2220c409e404f82fe3e9c0f2804e9067009c1f287eb21fe1bc419f8e851e5620c60ae8818885f008c2d7421d843a05e40dd85491ead0bee17d842e82c707fc0b143c184220f0223ac22f011a11d23aec15d1f7912063ae82151db9022e2a78481011520be2ae84f2905b05ac54543c1a29a0f0480747558aaa1d52415c217128d207e741837312a1200e127911e8e230e443be85ab0e210d2e11180b706963ee2329c65303f120067538f5e8b4f169c0dd43c587fe0f123ffc3751ddd011620a80448faf13446fc47d1899a386a3e7c4d118a11bbe2668ce687df134457f432784de35ea022c473064e011437783ee8f9b13446f843e389a237ca163c3e3058d165624685948f8f137c3af456d83620bfa2b4c0910ad215b456a47bf804240ea3ddc1970d4d1eae0af8d2a8f530db43db47a58f4a06cc0d88d5c8f4b309c0d68c388f4315742304427885a109c4274467845a3f72231c46308ce0f123ccc225223d1e3626b8f508f0337f42fd8df68eff135c2b3476b89ae151c7a74769897e37023b2c28510751d7e2a781028ebb037404f46b78daa1862238c01f03563d9c7b4841d12c20a6434882bd1d3e18ec1ae835908e2114c08285850cfe024435b475b81222642230c4e5078e11841e5457f89ae3b942bf833a8eab138c7f483fd08c20f1a397c3e70dcd1c9e774863f0c391c0e008800d15bd16562ca89b68d8300440068adc8d7b004c83d468389a22e8225fc285011a12fa2c7c2310b1e3dd233ec23107da163e7d8858e8ce719cc0078009164519ce5cd800b15d1199e6d78c41035635a22ebc7b5037515fe1a6822285531cd4139879f067507ee2a883371efe08cc11f81bb107a07ec154857e82a3175c0a884ca8c8b076c3bf464387ca1c3a137cd85087a35f20c0c26f0301027606e809c8b7f007431d45af879e023c87343d58142026c52485be83af0fe41ea8222813320f404c405180a2012c0eb85ae8c6f3a1c0c6461d8d4a3ccc7b4461b8d8226f419e4601811e24622f8c20d1e3917ae010837d12b642ba2f4c3751319178e1168285083916ce229858489370f843eb448b81fe122a151c49b03f109d613a82a288f711ec082426f84de09d48a644e7898a05cc2d984f7099224f427388ec8bb719e42da85cf86da27aa2dac4ff0c89168e0b881568b2f06ac54f85088b0706442c142af86f206c4777409981321f3c11981ba84db156c0fe85e303f60abc13681ba830306040dd4587899a35122bcc00b001e2b9a2a2c5450a7f008c29f45458a8a2fd400c8af68a8b007c00e8015161d14fe00e801715f51476742879c89db41e47a144eb9d7e06cc261c2251eed13063998ec90e1912ae13f8924852312ac1488c22895744dc0d581b11afd12962d883a90b4a0b647fa41dd89c20774122849b8ca607f224ac545126505e610e817d02f206ea248c24f01a511862308a490b45) (ReplayFast.packedGroup 6 0x154c0614087810e029c1148973070a13441e48c551f820f841e48c55116e23aa1e4c02701223bb428484cf0df2316401b85ef079a1fac1dd8c5b086a1354234826d18ad0e1605384d112d10c2600c8b048453029c47e41259d2e267c01b40a7814e06ac04385bb04520f24092837508be11c411684d1171a2f6c18480c917a90c260d580910709049604380a7045204942688bd50efe2f42092c1ab012219ac49786910d5e0494268829f17b508a605381ab003e021c2dd88d5032e0244046856303161a743518ee31d0a3a7c88984d106120dd40358e7f06ba01dc1b382290b090c263028fc10c460ff41848cca8c4733042008e268c0b0a7c71c4563810e0234048819709a238ac6618fc10f660c241f08e2d11d2387a29cca8106a2205482c8f2a879313445e940a7810e029c04884d11b863f1c47240a7810e25c433586af0d22007c28484d1079236fc1ba8a7102360f8419f8fc11b86029c1f28ca71b9214745a388c302be14e228ecf2b0c0a03421e4c4d70a02159c86986b111da370a043c087079212ae007801317950f2604383c9092b003c0098b7c8793021c45f8f65044a06ac178c001025e3d9a0f9c5011e76442c1af853b0c91078674b8f911e75042628e8f748187138426540878212078404381f3018509861ba854109a606ac7e9869d0dc20bc20f9c54103e6181c0ea859a83e724cc2a0837503e6262c34e86e104c206ac178c18b109a0d62130cdb9099a36ba0f9c3750a0217bc885850d03220d7c2b186ba8187078408480870186310c3a181f28187042428082610185075628085ef075217747ae83c90a19070628080370bde0e9c28640c383c2042404385410a0205043e682630e8612ac0d580c312ca1a2c24a40c386da070417881d50342150428080c30b6907062a08501122e23ec2e681c089571d0c8874087810e31242558c43053e1cc46238fc107c2188a398cc49189a0f94311c8b7186512ae280878d03e7133c62540878a0207cc19281c3010e1ac42558e0f089a3f0402387308957007c28081b3117a1f5c3118e130ab23f041f085eb0956207a311c6230d3a1b847b889a703220d7c79a81270a76205a45ec435089a24444d08e128faf36d42268fc1008e443a043c5010d620dd43eb81ab117a386432183e50da2021c34f8127031522f626888b707ca37ea3ebcdb7028206cc2cd8375037a36ec1f286e711f210d4023ce97008e1772398c4cf1c2d07ce0f9859b899e1f5a160c53b1dfd07ce280854d03e509862a981f384c61f32084c55b1fc207840f98f650caa0a54130859b118a3d9414a826103e622f439884d502120b02398c731117a0f9426788b718e522f62678c3c8b373d9414a826103c207cc482896a83e7156c7f085bb0ab63d9411281f3117a195414a82610b3623ba45ec375003e06ac30e84710eae2584058866a8b370dd400f8f65044a16ec05384711eca0a5413083ab89a22392130c5010ab617bc24b8f9683e71cdc7b286550b36241428086b10a0208942ad85bb03e617bc45e82610c3a19ac047847106f223320f0c1e11f820f8432a8db3188a007c2ac85bb03561dfc6ff8c451fc238244eb83ab065d07864b981e107c51d9e26a8962829f053c15844958a82140c7fd81b9221607560ea8303092a1e7c12643ab8da23c2434f871b0ecd07860f083ab13011d9e1be90af1ee23bfc03a8523057e065433a914f050d0eae7b282950b3616ec11283ab1f7625e21d5c02706fa06cc75f90090d221a341f383e50cc61c6c4d68eff00ea258429186750ece0eaa4d6ccab023a37720f0c3e3052a3eec48281e093573bd41f649a786f20d62223c373088d126e135849b0b59210626784d11c5d14f603d88410d220f8474f853d079526962678cc893473f84663486b8a123a14116886b1031268631186e0933b13542b3499b89a2330a4ccc6d50f29265e76883ec92c716c41d489630b412656097812b0d4d264e2ad889c93233a8c30e498b86ea3a3c4c5898f867e1e524c5c4d3064a09341c8854104f616e47e987af218d188e0d983751d1e3a1438c870f0c463afa4c4c4d5155126062688e2a92fb1334633497b879e314a4bcc4cf1ccd25de1be81b310e525d62688b5c92e71344629497189a237024b6c2251d7d25ae2678c5e92d331443d6c5010f59259e2678e2e92bb135c869495b9226348244ec01f113925666a284cd1a492556046904e814f023c053495189a236fa4a6c3e521fd2526048808f1901250685f8c0e927b13346a5493b835a1bfa060c3e7018122761be889d0c3924d651586cc92671344620492d845611623d6c4cf0f1a316232fc01f0356197a28cc37d0bd61eb428c448b86fa06cc4a98f15044a122a493c27f0bc12496607801116ed24561318914815306b405482fe922b1ac469a4913899a34ca487c3e101fe185a402c3cd006e2012485c01f15f124162ad84d71e4d187634886a30c39240e2668e1091fb134461a48f589a237d2479c4d1099e38da478c4cf1c8523be2678de091db372480f8dc691d71ecc62b48e9804e0df44ad8ec4870b0e14093892e91cb133c6e3453989b614e2471c019003e2bfa470c023003e2fea46fc4d1099e3162461cb471b8a230c61a48dd987a133461a41e38032078a46dc00f11a9236600c8b0091af004c0078bd091ab065c49748d38046))) (q (q (ReplayFast.packedGroup 6 0x2334071d0db19dd025607e80e3012a080c129820301170ffc1fb84d7067a02dc231808b088611141e2420381fa038c04a8349184603f4071809504050d263d3834901fa038c04a83ef09ae10b46498d6519d600741178f0d04021d7c6b1442d811a01ba1f7c0fd01c602541e4434981fa038c04a834887931a4c67643498f4e0d221d8cc93011a355a1a4c25f19d61a4c2688d83192e35fc117801d011a3c343c28201086a09ac6c0433ba17a34aa0fdc4d703f50ce62678e44841f135c7d64095812a1dec46181ed875619820b9c4cd1b7102563aa809519fe34246808d0f181634340b9854f21ad05ce296846118fe0f8400e808d10da41a204ac4d702e60ffc279833d06763b9404584c9012905ce3aa80890ce205cc2a783aa82e711841f0875509a236bc6e48dc5194e2d1c1178fdf011a3dbc39d40e381fa038c67580fd2272038e26b87550fde186c0b980e283af07b4461872882e7135c3f790250eaa1e842ae81d702e60ce2071c4d70fde1e841fc87550aba14b407181ed04c5038e26b87ef047e1e841fc90250eaa157429683490446230c32380e302e60ec20f6c66f07160e8c107877883b70de41f78499107503f60f6855d09ae1e8c0f6842d0aba0fc407e8421016d03f60f680fd085a0cc41fe83f90aba14b426b838b126e0e8c1e484f509f216dc0ed84fb20224534147883c89f7113c7dd41db85ea076c12c85150ae645321e4c1ed085a0fe41c583fd07e2157426b83c8885b13ec19ac4d7109e406419a842d0892110c39444fb95023e741fc83f10aba14b41a4854687630ec4278854920450ec628a84f70e020ec2071c46501c6455219cc339066213ec2948f9489f70cc427284fb0a4a3ca227dc7790a610ce6272833909f613c4794852702ad13ee272897f0a65129e2668ce287df3f7c4868134841f08fc119820e879309e47d642e39a4e34a414bc1b10c4903f627287ef047e08cc3d0890907f20fc43aa87f90aba03f419c83490446110c461915504f211ac07982890b4e055c25e84f681fb13943f7823f04661e8448483f907e21d543fc855d066203f41d18fad1f26083e51785a7041e3c7207ec38b04463dfc221844f037603f407941ed83da0a5c17143a783463ab427642a59a4e20ec694429787fe118426484e5011640548098ee5116e0256522878707160f140868ee1019a092404a83a701e61744152829685c707b4166c2e304a714b42aa83ff09ae3b947ad878707160f140868ee1019a09c404a8253059a03ca171c3ff09ae3d6c1fb871c84e713e427d82730f1212f20f6c3c903da0b8c3aa84e507de145c0448827011a129c00e9076904f32446478bf3050a15c61bc883a894f18b444786e9183a34ac3c78ba887df0fbc2538bf3191600544288b0c894f007400b8c1710a22be21f7d025094e0fbc64544a7a04a1394046888f1a9e0fbe428877b0d5a129c2a342e3981233f463e8285011a007483782ff0c7615b437481a30d4633dc162c5db031907b61e48827058a145c3aa808903da23ec00e801707dd07b63aa8517011207b447690250eaa0a14171854f118611841fc8223069215c47ce42e389ca0a14812875502e63eb42a383f905c615c61b684d1199620ec5fd454784ee088a0b9c5b91f2605cc3c541eda04a145c3aa84e5011a18ec44786af03da153c461846107f2088c1a48fad0a8e3e741b68937129e10d48a485710a2a064483a876b89a23172162c76b2016239416288fa91cb23941eb88ea8ed71d54272876b000a0b14477885111f7134447ccf7d162523be0448c011632222467242c58eaa007400b88ef10a21dec46182c491df0224583476b91ca1daa476c4d119991dae3b588c311d71dec404476ba04a1d543b590eb04ed1dae1fc902504460d243b548e58eaa1394046863b0d5e223c0f688c30ef6134472041ed83da08042688e4483db02340f684cf09a208bc72148278792239426b882720161e8c2a2855511d5209e1fe882711d600742688c2291d7209c47484d11b0923a6142808d0ada42b41178c2e91cb0f2426b88e50f46153c46648e587fa239464f8da71856369443ac08d003a21d2472c3f907e21ab4111844322c6233213bc0fb04ed235613588cd89a223162678d809187110c8b143c987920ffc46184d701161afa461c3c907fe135c045859a916f0ffc812871d87ae02da1e4c3c9181a32046768d1f003a1d5468e88b71a320de40d887b70e421c74331863b0e3e01dc05780b11fbd22de688877b0886458c878425d86da09721e4c3c9116e1e9e2aa87a6917b04d47cf8f70916f13446208dfb1bfa2f2c0d881351f3e1752426c26b1ae50226044911f1f320dfa1e4c3c90d261dec22191630b3519f601b8d4a84d30894134410787d219f408389aa83c3064413f81e084db1354136481786e61bfa40ac5ef22751a1e0af800b0f79050e00c863b0d461a440af819702861a1c0c647d7a1a6371a3abc35f11f51cc61b981ad0ead1a1e0f4814a8c9310d42ee46059c46257471e4143832e04ce31d8f0d0d0e1b3c0a18132815318e40544563804e3f442058f050dc20cfc1f08e850a390126268804888e300645a644698bde3ac21e4c4d11bed0e161f283e719950bc6351836d06be030e33c8adb0b69021e0618495010d030e0438995018508a60d5822d05e1030e45f8086814f) (ReplayFast.packedGroup 6 0x7d40a481530116102426b854f130e1d0411083d9216110262668ce319d2102467341f589ba07d4261c555020507d626e875f03ea13740a484ff016e116665d84cd196907d626e875f09ba052404581f509fe02dc1e2cccd1996178c65341f589ba052427f80b701161bbc2668ce90bc632c20a4c53303ea022c0a482a108b23fa421a83c50ae637da22cc55507fa138400f863b0e42130c6fb837903661162261c01f0c761c842aa83fd09c244cc2b9837908b3130c22c4573899a385a299c08b02a60b5e3de815d027a07fc1a2414983ea054c04585330ae615fc00f81b305ae1d740a442d78d223a7c16b89108aff007c8998ef91b6d15ce04581f50a6602942bf857304621f422b9c01f22660534346871b099a387470d8e17026a36e2299c08b02a6007c046863b0d220d140ff822b08b205140f28de883eb168c0fa8153011615cc6fd81530b4e022c0fa8573046213fc00f81411b5e199c29945a78116054c0fa8573003e05046d786671df115ce00f808d045618ec348834503fe15cc0a28dc88ae7007c2b941f583ea168e2aa84ae8b1718fc38a41f582a6022c26e858b0b461f4426e85170a9e07d22d1c1030462007c264854f099a36e40d585339ece1504299459f842e04f22c5c4dd0206022c00f808d0c761a44115854f0b163da42668dea828b007c0d58145125d162e00f808d0ae718ec231c73b0d22123a1a6c01f06f241f2138c4591a11054e3bf87a702a6157429682710116050412c838284e30d3404581530aba050429682599f761f9c04f828f04e209621a6c1530aba12bc231876d069a13346938d2b03b63402231c4d1099e39147218dc703b638f21a6cd4b1aa6076c68542a189c20ff4150851482a70d340a984630a290a8615083a8869b0d342b98933181915ce26b808b069a118c0a988590afe134468e8d1f1a3232042fd85728aff37ec65a8df70f0215ce11883790366163c22c8547816214a2231c153088b153c257434d89ae0d340a9808b10b211142318c17183a2fcc2078c0a88c7216404584d117f6315c62e840f18690d3626b8153088a118c04588590a8e08ac1a645479916209c63f434d811a117c22c834c88c7216404584d108c6332c71f853f8366117a231c01f10d602346638ccd05ae131a222c75f02a7135c0a9440986f206cc42b90ca82a7054c25443c59222102437080af219d054e0a9802d01160e0c2aa852d0a561ef422f8345025206cc1a6c1ab1a11054e045814102a614b42648253016f3d6c1fb83ff0a8202dc23185b5088a1434159847f0789054e29584a9069a022c1c1822b011a008c0a984590b7e1a44767886b1a110d361a6852b89e213444d244f1991a1334641434d869a12a62cd86be891f08c47ba858b07d90d361a6838391be25021a6c08d011616fc179c6910456008c3de814d02ba068c1268ff9122e19e41a685b907060bcc30942a18aaa0ff426587471dca0a820a9c02308b2386473b8d4d011a054a1e3c4b109520fc42bf43b1837606d42d143398362241a150c48d0a560e2a13bc3391a5507d60818e18812b29ec09d408b812a0f0404541db83b606c41f0901b0c49022e04a84a103ea135c13b808b07fa15543fa845d1fd20f1c21a83d90762140408182a1192a32945fa8c9f06d70a1415742a1811a0a82045c77f011509de26b836b07fe3d6c1fb85468117025425081f504ee0dac045825286d7325c0468d6884ef025425081f509ae09dc29f857307fe3b9427990371eb62164264838b148a1e1c24783c5019a025c09e84f106d644fa2b9cc95194a2fd46518c9f06f21d941d8453f89ae14fc232c3ff09e63d6c1fb8859099202dc2318541088a143423283c48a7f025425081f504ee13fc440909c8a67064484d4277894202940468c211aea35dc1d882771ae206c43128435099a213213bc04f04ee13fc44082cd0d5a0daa166c54109fe16d4286819f0bed07d63bf82cd012a0f040fa8d68859b14cc04a83c103ea0b3464a453383ea02542998555078230847f58d711fd210d43c24533812a0f0404a804f0a7e14cc316872303ea30846bb8d750ae604d46b8457389fe22040fa82a08a670254027853f03ea18b43748d570aba3f8460f8d610f1e2eaa150c4cd1ae507d604a84a10efe079c29981f5059a325a0fac09503ea013c2b941f583ea14cc15085550fea11746528bf509fe0a142b68c9e854314cc0fa84d705423d6c42c836d0b3a0d942668bb6854318c434f862d0dd232945fa8ca3050a42b4833856d031a217415041f5812a013c0fa85738a8a079c16645478e3a094a0fac62d0dd214cc26b8c931eb60db40fa8baa8a670254027853f0a66151c31a86311d5a1a7c6c282850ec5151e6ac85338a66025402787a7014a1514318869f0c5a1ba42b9822f215a30c405285450a8d15ce6d6828520ce23a40c681a30bb636922a3d0ad1e1a2d0c0ff813f112e2ee2299c095009e1e9c0528545183e2ccc6b2822f1e1a07fc5d583650e96257a04ac77f012914c626b896e8a53007c4b044a589aa1292293c5510fc10456303811484ef12c413b410980460422292c4d10f59145626a873e89f70c5c43b405f811e017a27ac8bf20b5110e26b859e885b1dd433943ef8a02442a1a4c4e320a50cf62ab915c810f048c043411589b61f9203ec11500f9080e006883481fb)) (q (ReplayFast.packedGroup 6 0x3861fc818109ae013407082530aba20bc6618cab0fbe084c230425381c201343bf83f909ae0e941298cb710b213b2129c04d03020fe43bf80e1074a135c1ff84450942178c1298cdd0a2a11862668cda888b0604250804d04a6337a1ffccab10b242ea1d2ccc3074a1fd471840e183020f040268181009e1dfc1fc83ff088a118400684c301c113b62668e0a81c3029426680e11c15130e25f88b31cd511865b884bf16a511166ec8b491b66003429f43ff87820cd21fcc1810942135c0268d7b07f2326c42c84fc87f306041e0804d030212846ae8181094201343bf8d9b1ada02346bd804f1676003400a84d710ea0e2c6cc84c31b290fc626e856110b211842f18caa874b37cc71985e31b810cd66f987691c650a9e006801115d909e60d184ec83fb149c63f41d7a1d20a9c3074181830215747f081810aba14b40c0804d0caa07f469d8c13190e348c0eb8cf304f234fc28a90c284f306cc32a8d410bf609e47ba41d7809a157427287e90f420a8c1f883f9099a3ca40eb8d3c83fb07f40c08655009a13447188515108107f60fe804d030219544b9804d09a238b46618d7b1c6600740d982310bf6053413cc58f0d1a0f8438d87a9066907f60c0855d09ca0a8c3d083f907e21fa4026884103ae132a0c0c04d04f201340c081fd09ba013422283ff190e0e9469144fd899a365a230c4dd19be2164737444583fa01341ff85311a82037c2228cf3097e3412222c7551a0a21d469f43ff809a07f42228840878f1e7c27b4279a1e637ca0fec1fd0efe013413c8d15182633cc6a087a71a7e178c6824279809a0f8c1e384d1009a135c13c43c7809a07f44b9804d01be13440468e2d125a35ea1d2c859218509e6661885912cd07f602684e50efe1d5413c81fd1a7634546438c131a0a350469f8f5b050a0db441d41fd809a07f41ff899a84f3013406f82791a7634546098d051a820e8e046801d07170a142b64279809a0f8c13c801d12e509e63aa8279011a18ec39d84d11c5a38c48348e3284f30f840fec4610a9e21020c0cc5309a2304a06fd06317a6003c69140b799861344643408b801a2c9a026c545016e1574045842d009a13743d183f107f210841a5404d816e022c21687a70aba000c00085f10b6e402c1a88a810a720f1c1f083f906da0e2c1d183a504b214ac13c84fd009a060406a80df051e45540fe8435044a0d7478d80bc8b6f022c2bfd0eb085915161e080b681bf157406f809703f21fec80744f39a4e00345954189835606221fec22d07f9118e6068013188102de3bf80b687fb000c00085b70a6d02de05b83fd2016022c2d480b70eaa13842aa84f3011615fc29984090ba2118c2a245d187fa16b430945bf93f616de0c88668816f17442db85bf009e16fc250808b016e0ffc2fb84590a6616b430985450bc6186e78884a68c27003400887c28bef022c204c409166e176e0048bae8b7f16fc2e8c0b707fe402a2dfc42d0115169e2d38013001a2c822d3cd1100162d4212bcf4d04ad02de2d3804f016e16de04585a98d822df40048afe8b4f02dc0458495892a2492114c22915f2004c57f42298016003460740b7816e013c11445a39052325a114c229011615fe3818b8d00122c4a114c0b7009e022c11485738a8a00340088ae68a8b2d440048bca845302dc027808b045214ce2998b6500222bd2299c009001a2f72114c22908c7022c25f846288b311645b1801115e5118e23184a795ca00445a34463801200345de4409801a1022114c0b7009e08a405b4459801200345ed42298452022c20484a1166d102600887db15c508a60458009001a12845d740b7811602dc11443c580060004116812b02621f0440c422982a6320c0088b8482a7003c0098b8c816f022c05b84ab1a2200445cc40b7816e022c0a98229054334ac0088ba884af3e846774229800601a411784f5050a26a40d88d2703eb00445d141538026003c5ee8013001e2f5c5ed83790eca22fa05bc08b016e054c0fa8d11132a36ba0fac1f51a5612fc68041f5917e12fc1148e4682a702dc045801300222e6400984dd0ebe435c25f90bc816f02dc0a9808b10a210b20a9c08b029333bc0078bae816f022c0098011172a21443ed408b8292095c045855509c213cc5fd80db0116155427084f304ae052426682a11805022e0fa877f078a153c05b852d0292022c12b815317f230046028c07045a0504027854517ee20447449066878b052405b808b04ae050412983c4816f052412b84dd12de12bc2a784ff016e0f163d88bfa84af054c1e087a704ad0bce34886a32119095e3bf80a50116050412b814905e60f140468c4f189a31242fd8231037a30cc0d688e70b1e293c058887a878b022c0a4815305e6008c16b8c4d189208c431d8691226a0532179c4dd0206153c045814905e602348768c4085e7008c31d83c5004618ec17943c588c631320a4c77f029207d61e0815282930f141508149078a13842aa84f308b207d40a483c509c215541fe808b0812129c0d98fe9086a244422586e10bf23a144b685a8894f13842aa84f3198d10260a483c509c215542798409099a33a465882851fd210d4157440982920f14270855509e607d425343c5878a07d4045814104a50f160fa814901160f1465e8cbf19720de40d987b70e423a7c5c5878f19690f160a4808b078a) (ReplayFast.packedGroup 6 0x54367440781f62d8c13a8091168e133c5b0912516ca0a1421e83c515922d7c5898f7f0a8213fc1868f89037617d428785830a190f1621e85fb0846212c36343a5878a21aa05fc541017e16d213ac04d04ea0e940468c8909ae34942db8d47080e13346a290d31daa41aa2dbc04d04ea349426b85b71a0e13346a290d31a92178c60a45b7809a09d41d2808d19122e8468380fb165233d424e8d251a8e0d942668d45224a35241428c151f1215c46a18f7f061a13fc2a081bb0bea143c0c8818d1cfa01921d2c04d04ea349402680fb04ea2ca41d280191742002468383650b3a0db42db8c890d36351c2708c148b6f013413a83a51a0e03ec5948ba10012006411588b3215a350c6a487090b0d14d60d1822509590e96026827519ea139407d8b29174200246838d25099a35148928d49111e005460a42758a6a0e9402685b70c8e00140468639010e057c26884cf1c7633145ea8e37050a065c221818d1c7209d434e4647801618e40af8019099e1424742881922c2050c0268be917d63b545f34639809a183e2688d7c8a6b013429a43a58b6e0e94272804d09a2133c71b91251c760a144488cc5093a38e45ea8197031a1a7435187190cae31540e7cf89026a019471a835f09fe3dfc2a0830d0b6a073c28645b781f601344ba43c98cba01d21d2c04d216a01346e141fb809e183c0298d1500a6183c1f14053809e183c02981fb074a135c805835115020f841b683c909a212a48698d1f12322524701808487932a041b681411a222f2c04381971bfa10f433384a2874b183c1d241fb809a16dc6fa4053809e183c02981fb0791014e30780530791183e027834a89c3007c31c911288c30a140c443fd812209721a5c0fb08c2348c1fe860f0696037c6098091210219ac6a08691222634fc27090d32185118626883fd010e03ec30786471c62210476a84610886330a323c0fb07fa021c719860f0bc6314a307c0fb1a0a134407d8dc087fb03ec30783fd0c8e07ec69f464789a207ec718460f81f60ff42c0805287fb14b46bd434b809a42e471540fb809e183c048834b01f6191c1fe801106ca1344337900b07c2048460e43fd8c8e03ec1a583fd0c1e0244338900b15020f841b68919170519c60d584d117524074854464781f60d2c3078091010e191c00883650ce2135c8058a8106da16740118085080e2fca338c365002219be00f901d0b39191e04384d7099a434c5d2460f809e0ff4026834b01f6183c323836509a235241428a8106da0be40d58c148c8f0134341460f809a1af40438ba120162a041b2836d06b21b843748e85182a013488990c91a8e02342038c8887fb013c1fe445f802221921fec45f06960ff404884d11a1e2e5c805843d06ca0f8474d45f7887a44f222fc04f009a42d41a543fd809e03ec1a583fd08bd12e63c6838288bf021c60543fd803e0ff404880870052117a243c325099a24542a9908a88bf13d45cb912f0c5a0d941b68ef287fb013c02680871a0d0d2e02780fb06960ff422f8285090e024425c853919062e3446d8bfa89730a1425f849505a1121e0268d2517aa135c805800f05a23314203808488bf013471d8d2b17ba024446d8c5c8313007c0c44403850a16fa1fec04f069603ec0268dc31b9613d461a8091087a007c872900a869f10f426b87968697135c06d84d701090ba6115845e84bb007c88983fd0c7103ee87580fb04ba024417484d106960d94805804f07c2048467e434b809e2e52174c4cd09a2135c02790d319f10216026900b06a22a0429c848705d212e4042425d809a013c85b40fba1d617dc6ac84e101b6308c1a784e1009a35f41378d85050a0abc6bf8403069603ec389869f0dc609722fbc4d721d6356430785f68c27434c462460f8246360c0a48c23118a434c6c288750a72325a2fbc04f19dd09e635186af04f2419a12ec74d04ba0d722c9c43d114512c610f809a885710f431241fba016447c2c981fa810b10ac258808489db3be427640bb803e02ec0d48f0c8b7f08ac01185be8b7b10d42de45d1934e007c74f82f28b6f134468b4053809a402c1a88a810852447c0ba837f018e014a2c7c4cd09a234f22a2c1ad08c914fe00980111729082e11282a283f3082c0fc453189a233e2296c4d119e514562688bae89fb430c69144c3899a13445d2448f8cf21e0c3be4465850a419c7e789a888c338cc2078e2c88bf0234011866903223d9a222c4cd1ab105de0bb813a87f313bc3ea850e87e305d459843a58d7633fa19ac4cd09a2342a109c50d056606820c0c1a31f462482070c5fb0ee5013602683c10301013602680e104261e9c634421381c201341098bff18a6135c42c897c842703840268c45045e02340c08c39042631ac7a186a91d0a1ccc19a8c650942123c613433581c20604026840f0942309a109c531009a03846298581099a319c023cfc1089a011a070c0e107fe0cd4070877f09ae084c232804d0f4e3372109c3a5066a03841fc877f09ae013410984cd07e232dc42c8e0a87e30fc42f18dda84270e9419a8212874b0cd41fc877f009a0e9219ac0e1066a0ffe2ae8fe0866b03841fc877f0302013c26b804d066a0ffc22284cd0ebe382a222c4bf099a1d7c6ed43ff9bbe2dc470681ab001a117a19ac3f90efe013419a4253899a399a109c77f09ae013466f88592149))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d41bf80e10c5226247ab833f097a0b3c82e40e1a23e0dfc16a8c871a2a34fc12a80e11a82153440a40eb823a34940178d3901d633d42b1834d86ca2e8218ac2850a35047608e8315069a34043418fff042a435a341cd011a1a21bc68783350ab60a547b285ef04090d36017811d062a1ddc1a6875d0d06158c1b28703174e2ea45bb83e513251a0e6048cfb01ee0d945ca434d86e633bc0138c0f0eba1e1a18ac11d005e0c540758ceb19fe0244013851907c2034430b822501fe302c75f8f0b069914666808373099a3b5c76c8d0b079a10f401b8d0e862b00bc08e86830efe0c54676856306ca2e6218ac02f023a1a0c3bf851901221cfc3b8829f0e7e33f460e87a30ac60c54245477181220dcc21e87710642253a3bfccef035a1e82341c519100600ba28cc11d01d614643418d1d19f6024401380690f451a0e1f2886f0d0600140488e9d1d0633b468f90ef086a1b440d688551d2d1a0e1f283730e7e05bc1908ed68a3334443bf8d2919de08b439840eb805e012e06e911f02ea0dfc12480eb0095091e18f80f682cb09fc7cb411d805e0594682877719e61a0c123811d04fe146460946838eee33cc69f83e518262274341855b1a811de641e8a9a8eef090c88f46c380420df4407416582ca34122f2c37d03620e3448785ea82cb05940488d1482cb348c017906102ca008460942bb81ba40041a4816d0bca06fa0b2cd150ce634fc50d8a1f005218c4284869f1d0a200c67981ad0d8e458476282ff0576089c0e5816505321b0a339c62d0dae0f9482383171ef105c63c48170805f00bc6848d271a8613cc59583410ce61ddc20b8c8a8eef2cac00d83410e2634643bc8cf70ec713346a58527182d1c4e0488fd506ea305a339c02f1a75044612187e7127900be0178d01163e0d0400d8d0702220dcc82286d10dc613343398cff06ba102c21e83650f02343a339c09104050446682802f822200bc38987770ce60dcc3cb8b29161a1d8c3ed839a8f2f0dcc1018341208a102c36883650dc60d745d0808f099a10f43c08c908eef1ec41018b291e5a2c32389c3731a4a320c216839a805f00bc08887130eee1e5c3d347a386e605ba3cbc7130e520d04205836517420dcc82286d10dc60d74394834108160d94266843d0f0233f46a9852718391e0677e87368eef0444017842d0eed1c4e3ed8777051620343c08b290e262cc23c0c373208a1b44371871b06ba1e046a48c15026a351a3c0c4cd087a0c3c6a947778e520dcc3bb8b29164202440b747778f2e080a0b7cfd506261672017cb230222303c0d8878119de1ddc00187a102de156c01747a19a4a0dcc68886ff215234a414f8d2a8eef2c8c6778c0f003634941b987c30eee1e1e67787a10efe264a3c0c111181e06c4591801b06e61e043c387a28f030a2c40687811a551dde818811d1a5609fc21e87768f8706b469283731a221e1c37f850904da34a2088cd231a722c9c006834118260df430c81110da2024434f8d15215e1ea42c747c1842a14aa3d8c9491a2e023464440e1850a03823d6c9770d391ea613f8fba8f4f2c7457c85270fa505be3948b231a56303c1be81b10f02155c0b78cef005e02a23d1c72917362c8c607837d0362064a3d0ccef1a5606b43c04797800a1e840488b2117321e5c60647a196522e8460a8797868201e41be81b113c51e1e75b8d248f07130c5cd47818efe24e4694477f9a4a0f94694477b886a1dd23bcc80d02de305c6a785e91a991dd6200883889330dcc1ae86e11d0a1ddc24c86c68aef1f7c3e4857711fd1dce26c87f88ed303fc1f0891a8ebb091c08e903104fe1d743bb8519087a30723b2c3eb04621cc23b1cb0d163a1fcc1f387311d5e2cc23afc89d18391d766048cfd0eaf10f415747559e2601d2017c37d035a006c393861d0dae198c195802f00e91d2e1be81b112711d1e010802517e51cfe010802718111ca6010801b15f11c766a085e31a7d116e1c5845b101d17062e0815a832700240c94713964e21bc5974703973e21bc5d347018d460a140c7863503463ab42e08f488ddf17e449846c7835a39fa35fc08f207d1a0e013837d036624e2339c01b004a2c32338c37d117519be013904c8cbb0df43df464786fa3bfa11bced30fd507e611b81f8868f1a9474383468c7308943f34605983a17ec60d40578aba100402b83ca8b6f10f4400426f95fe007447c40fb89a209bc0438275012203ec2db860516c6391c00c843d0c27135c400460581f609d4048826f0b6e09d4048860500320e92302c09101f62d1c2708afe8b6f000400583a516c5160e3568897017d101e00a880084df13441e280fb166e095c26b827501220134203826f100200546114407878a135c30943c589a2101c1e284cf0b0609d4048800b0b6e1ab47bf81e7009a18147f0854109fe157c62e8b7d017e0a1421e8197034219ec2fa8eb08c0b135c444801517ba3f8436781a302ce24822dbcdcb087a30d400a88a28b07135c13a80910e121f5c62c8bd9002a065c367895f03461d5a1e2c40709ae09d40488325099e0f146e286051c82222462b43c5880e09d426b84cf01220f146e48e43224a391c4448c5a878b101c13a800b0b0616dc13a83c501222f74211876a878b024414283c48b6f02446e5843d1d2630d22c1c27509ae133c04887d7224a2f6446f84238362) (ReplayFast.packedGroup 6 0x34e21b5cb231736064e00a819286c710f42034321874e18d216dc53f19dd0afe88b8d2a857b0d9418342a586263f4214cca710d6a253a133c0210122095608d862d06264192122c4fb135d08c61a08b2c837b39fc3b386ef0d19066e4298e8282e30fac11888530c3d015e0048b9e808f135427c40458012253a017c057008a00bc4ce8d27099a011c6a5409f8e4e264436b887e80af0114693802f013e015c19284cd0902352a04fc0451a4e00bc02b84cd1a961f9c2d68923013d031e3f385ad018e027a02bc0451a9e34240178d19050a305c69d837500ae066c6a681bd19ee05c428d808d191506f614284bf0356322c3bd8eee8337305c6a78d09050a178c3c98cf70096322a02bcd2716560d0469d830b06ca2e8a022c02f00ae15641338044819f0c4c4a94045808a00bc02b8d01008e0cd202bc04500ae00bc63f80251a02033c6824057808a343c01783250336015c68681d70bf6302c1be877319d606f40d981c31201066e0228d0f1a0200bc67f8c0b048a33ac03f819b1a1909166828c0b1a02012c58f834106160d945cb419b8aaa10043ba84a50669033e036833480ff432c8018670808b00bc022865500fd03261b28e9881530c7c74c407f805e01fc0548747008a03240d88559089a3e2c1f085eb103e09fc2fc8ea481931d1c5f98c0d011a1254223404581521d1c03f802f008a22c406480cf033633bc26683d919f1066e2ae84990b2a2272067c74711620f641c140c98e8e032414580cf0336076c03690d8833732446aa83eb1d320d945d440cf83620dcc6418d2b04aa1fa469440c98e8e22c45f980c9225a0914271865b0aea0e0a064c8b1064a070c1b981d70c0a306c1f5894b077e09ac1c1404581521d1c03f802f008a0af419087a3033602cc0d882bd06e60a84142831f05f10116054874700fe00bc06480b306e601140d880cf050a419c17c83130d3a3a3c3ca40cf86e60114648808d05421e8a022c1b1190634446958299050a0112064c747181e2fcc60e8c0d011a0a1444387a2815300bc05486550152029403f8373005e0a9415f80cf01920b6a067c0a5019d0b6e6068c1b18123f0c10242bf805e07d405440cf836200842dd837307663f041f085eb1d3a3c14741881f057e0d8c06742a58b760dcc1d98c0f004206c42268f8b07c217ac74e8f051d06207c15f8453019f1b442c2904881530c9403f81c306e600bc16d81bd0e7e0a942ae80cf1162075c1b580a90362076c480857719f50dae2ae8cfd097a165424c40a98e7e306c0548c08854b0dcc15283730e7e116c3ba843506ba1b84747832b067e1c647428ee308020dac0528463091606c4225833900ea191c2ff85fd020a1c9433a448b8e7e01b41c144638a3a33f222dc36b0e7e116c008806d0706179485e82851731116e1b5873f014a0dcc22d806d0706179414290ee86d70dcc2318775086a0d743708e8f208a2be4598836b1641118e39f806d08c5116e60e8d1f1aaa22d467e42db805e01fc025845a82e31004800834909220b6c0b842a59a2234ac6078285054a1dec157445b8ee60dcc22d872900da189c231c4c307060d943c7830b0dc20d0438c8b31026a2cba22dcd111a56303c142862705490c8615e806d21de0b3e046852a857b320c6888d2b081e33ba14ccc83011a3442102c1ad060102ce03684a881530dcc0d684990b2a24e203fc02f00fe321c06f8c1306fa06c41028d150aba02a432a8cf31a820a2c12a8d3e815306c41be8025113a02a4059854684ab00941f58938840b0df4012808d08b507d626c856683372fcc60e8463081e30220ccd1551286406203fcc1303620df419281c300fe348c017804b19e606f424583170b1e0f6447b411d83323db203fc0a51a462c9c00d834118260df40d887911e2a41143688f090d3e1c6c03a818f0a4601e403f8299057a11f4082819b0cfd03861be883a816b18ec38040458bd60e3405a89a8805f03846938d43005e3cb4645402f81c2342401780451a321ddc67b87631a4d0116070811d1a86349c017820519ee09540fa802701220294776871302de1be418b8375008a1caa12ac0270122349c3398321106508160708d431a1200bc40180911a4e13346a582051a9e153428085ef223e05960b2851a840b024418a411d81c234ea075c3cd079e19f2070c0eb01c2341c6928c891a7204741028cf50eca351c0d6837309aa21cc34e84cd031e1ea46a24205804a0a2c6a383eb069a3c1208ec7b11a720dcc64480250d7a05ba070c0eb01c2081463f8025011e0472102c2cf04aa08141458f2d18fa135443c8435087a14ac64882951d2d08167968c8f10de32442ad8f65052a08142f7852a84ab095416744bd8ebe33f2167cc83004a023c1f38d230fe63a0c69586d30dae156c764871f1dd20a547b282250d8e33bc1458d290a021c32070c0eb0f62038463f8025023b0f9c28c8d0481c303ac3d880e1023a12f416783730cde05bc7968829035a1bfc64784d510e60c7c3708fd0897b047412acf2d190d04766418d1119de0f9c11587311a45038607587b1005e038408e8255059f3cb4640425586fe068c1b9851b215209fc12a80111e5a2e1212ac3730736324429581f31d2e064421a84a2823b0dcc6418d11004a0f9c820903d0da60f343cc879a81c300bc0758d23190e0f9c2668d3d223e)) (q (ReplayFast.packedGroup 6 0xeac0fa82fd011a391429582850c4e390c5ec85710c0638f41af84ff0a8216d47bf821285fb1344010863b025a0a1413b42b38b720e420c0c8df093e00f401081810c5a12d436b884106ea133c26888f30576190c159894f086a1a8c72182fd0bc2181c13f9103031d13be2778bd91c86249c3024181899e06046e3451d86ea229a286c37d06ea399a17ec2fd1c8913be722863917b1127e04888f288b737d43218dfa830300846ed818116990c861be904485fb0a1409642bb804202442848ee30c5a1c8c36b837d036215b432e839b0a46020403b42b38042399c71e8b7303030dd4452403d856600f40c08d131a6e0c8468182850576000c28d42bb856600f40c08c1106420aec26f8d371a06344c22d8c85061a037411c83b105fa05d482b445b811a007420c42bb9a5a34dc6898d03050a1bbc2b88d3509c60aec6428b9d1a4200441d14321830200f45928321007a0acc0c08d371a26340c1428b251f0e304420c808d0122321469786271a6a34b42b886ef1a421f1c489416782ce056a20cc28507160bfc31a86ef03463ab426f85c0864300346904181807a0acc02684e50302347c6068d1703f63454590843d19fe0c8420389491732344424e8365227a347436f82970ca234641f9c065032213fc1b1c6ad017d0c865908009173109e658f800d1a0106060fd804d007a06041d3809108320fcc190805700120f4c13c8b968643005404884e506c60c8468243f398160fcc6094419964e2c7c1f9c3d304f10c86142832105fd0606026803d0566139460e8d4917522cc40488009002a18ec0c08d4087a710f474f86f711420d720c0cd0f0302101c13f8357030a257c1b28d2a86af10d400a80070ca214247718079032601c41ab80ff00c60d0e07a80f284df1f1c15841ef899a381201ec26f0f9a09bc3e7826f007a07bc1a1808d09a2232c13583d919820276073809c868707bc137834283df00f413782b309a207bc0468e291b7e0a1470f88cb0a9e16b43118fe10ae2388a0f7c4d116b238a42778dbe825b1a8c35781ef025a06321a5c3f3075900f6137845b04de00f41a1c34b09a20c546df403d84de0acc286834b09a2388426884cf118e002c00a843d1e2e18b4284894f1de21a8c37c86e90c9a0dbc1bb8f5906b6104c22b83d30dfa1bec24f86eb06860da403c8639007a299c20c45198bf21df2286ce4f16ce3734277c00b002a1266142848b8c763f24357915e88b702440e4434b84de0acc28c426f84de24cc268826f06960acc0268683078a37f422d808f1be62f2c65a859b087a065c24e8f891bf60a5c6fb8f7f061a150427f81bb0bea14341af835b0cb2019222dc01503f615e42c98df2878b07ec5a8434b8d7609be22d826f078a0d2c26884e518a62bfc07d8891093a2fea1e2c26f05661daa137c04d04de14721b5c54109dd09be22d82b306d60f14048826f001600543b0870084df0acc1b583c50696134404884e516b603ec21e858104de118e2168800878b13442678e411c8a3b541e2436b8696116c02682b308c615d414290af0d4602443b084d106d5118e26882b308b60d2c026867101220dac211c42317b9116e47e84d10696139402682b30d0602445a3800b1b960d8c6e0436b81222d6c5b280fb087a1604137842d11450b0600a836a84df09bc24e8b6285670acc16084631a250b0615987cd224a12a4159c45b0566122c24c82c10aef137c86941df8a9a077a160cd2d182234c40f9c50106f206c40f981911ee20bbc34e835f0e320b0487a44c382ea0ac488f449989160acc4ad448b85661f3c24582b303ea0722245c45b0566233c465809109a200dc1e6848b16b20dfc28d81a304fe175474b85bd0d45122e280819712be108c1af8e230a8243d222ac4d921a50dae03c84548567122c159804d0aed0ace22d8713224a0d2c24c8015012210b4003865109fa0dac28082b3099a130c2c18d4a8567349c5cd85411efe1ab405f819103420acc758806486d702440d883790326130c1b5449986961262389c45b06961c4c89284cf09a238f4717869901f51c4e89284cf01221c4c211872b17c51c4e2688b6083031abc3518181031d116e389845b1a05015e02b8b268e5700ec07d471392a2139426884cf0fad0c461e680a3014203d406a8063062200f225bc0dd047212dc04d4605801e1812386c013001e2f72381c04d12a11bbe0178d308d8f166c2a78f228d2b137c4b746839c5609d46fa454380261a0a262c4c502ad026628180990bde150c34a468380162d72315c983130a18aa33fc01300162d6a33ec3e50e190f1671983c51bf919c673282751c2919be64284cd04861f9c6994639850a247a314c4cf1cb51816775891e8bff0f9c64045fd885a348c6418b231a52165469545e586ca04822cac43d115116366618cc710de332a227cfbb089e1f9a2c2c6391fbd15de28e83a68aeb09d44c043a7874e345a2b1cdfd1bf621bc6f9454789a200ba28ec98104ea23d228cc4d11c5113ee00d802516350cde26c828b21c613ec19b444f8466113a27dc23f046613ea288c3eb0b1a1c1a27dc44f108d0f1e1e384f8897b110428843bf877e242a25ccf19227910ae0d8842a84173f7c2a8820a89331f4c59144878a02121a248c5010971122e892838288c74494254445b9a02449419a43bf802a006460443a784ea) (ReplayFast.packedGroup 6 0xa740ef804104ca1acc7a541df964e126c59641d3804200bc3e384cd0b1e08c4183416f9a0a126c19a4167824a00bc26f8d231a020dd414284ff0996059c1af84ff06d602220b3c2f903460222092c0211a5635041ba812500522ea41b2859d07e202341bf8235192104965988341057a2ea2030c10d0002059c03080030fb604946a483151a0d0496000810d02ce018400887db000600f488f837f044a068c092880302de2ea427484ad07ce31fa0b7cd41095a3412092c011173e0dd41238d0d21523552030c1670002043401e812500c202443d88d491a72341c8008375050a068c1a682f880c3008419280d100c104960008167007a0084017812501221ec469c830d06ea3dfc7c481bb01f205bc12780dd096105be0008d39007a2ca41a082bd1741049601081251a720dd40b741678002043401e8d2b1a4a348c1ba84e90bd210f41f38d2906ba320c80086e9034618fc8338d0082a7008428e410d807a000401786950002043469286bd007a00040868d3906ea3494010802f0a06137c0b787b10a820c347c48f7f03762e842f983650a1e0c1c1558341096e2ca2086c03d000204340a9802f0aee00f400087db049e00ba0a9c10d012200f4000802f0d32049606880210ce634fa086c03d000200bc34c802f021a15dc261842c821b348c1ba8091004200bc26f863b0c5a1a8c35786d70c8634a4680894f086a087c2f0827f0526063c0f881a3044a401c09240d186ea00840b7408989be059a030cd4108323412000c001092a0222000c08909560184044800101a2003c00984f501660432068c00f0026133c7e38bd880030224030803d00022304009800f01be2f7427485e907c20f9c007801301a22f6a01dc037079a3b5a000c03d0112003c00988c10076037c1ba800f0026000c0008152807700ec5ed415387ca133c76b808317b103460688152821b000c28d84f481670a145ee4089811224cc01e8061011202cc08684d118ba30d45be86390d463e145fd88df0f8e012a0b2c7c7070504360fa80b389a202240308c4118aa02440598c35021a0c5462e410d899e15dc62c40b3807a01840448c4118aa315c62980b318ba21bc3f98c5b10062fea059cc5718a60dcc62a8091186a0e6c5fd8501070617bc2a6911f10060592044c4d103a601840868089007a00840e980b31be5074e04488f503be074c030808909a2084a10fc28d0bc1084e04784df196a03741868239076203e404d821f0b35077e04488f503a60184044803d09a2008431686e91be636bc1ba835d06b210d421e835f1bfa127c12741d383a6022403084d11bea023c0258cb483a7022401e832513ae13440108df31bea37dc4a7843d0952077c6fe408980c2084c044810d8f8e093a044c03d064a070c030821309b205d488f837f03ea0b543c481bf060607640e984f7145e0d4c218823b11863d5c11180890c2211241fd810d092508ee21883f90e6a1e7c2648839084220fa109c06104260234048827d09a2137c662830d047203741d880f90136087c4794213842609cc3e3823b00c109ce01e806109a20a6408d833f09b205d488f827306fd0a660108e2d1b820e2c42084551c65084e030803d04fa134426f8021099e084c7158dc31c6e0dd42ce894f111e0d7c21a849f1c75084e26f84b5099e008431686d70d46084c1ba864305f6253c21a82b505310bee6e48e430b3a253c447835f086a127c7234213899e38bc1098e31056b05d42d88ff88427008431686d7096a1cec109429989de371a13ec061007a09f40ba911f06fe012c16a8089222a06fa13ec04907560aec479424f9fc205d488f8591098508ee01684c281a3093c068423581ba01420eacddd1daa376a030c42d00c224cc030823509fe1b1c2688235007a07541ba80611bea08ec6fe85e9087a37ec1ae839b0dd232d431f90011b5e068c2ea8bca8477137c86984a8846b00f40ea8061046a134401080b3816637da11ac03d00c2075426883751bee37d41cd8cb5095213640ef8dfd0ac610f42a5824f0b6240cc37341df83e636ba0eac06107c5060636b873d042505562a084ff0b6a143c40387d5056a0bea092c23b02aa06ea030c03d0302018409284d115fe006c0ea8c550f8e01b462b41d589a2115462e8091093230d20e7c7330e2107062a081d4824b25cc030c181007a018424d812482a30dd40108298824b0604030803d12e213443e381f51c5a38cc1d1828501c238c43138cc280c3060401e82fd024a0dd42b884d100c202345508b5d154a33140a88e3b050a2f54301891f032e0d9c1b0869d0d463a3c38c86571d3e1e5438781cf06ba105413e41519f1213642a680370a0207cc1ed83dd1c6a0c342a08f7f037643d40e084f9060a077c06281510cf1018626883750042001c2ce894f0916046c5388651086a114c13f8285082a0e64237843f0e0a1b14375862b06d2065c03c823500c203fc1a1457186ea008404882bb0c5a253c36b843d0c8615c4268811b067e390472385b1072115c6010809106ea253c21a859d06be127e74b8f3b04fe4382092c12501222602092c2fd007a06044c080210c5a1be4268848b04fe0a140928e3285fb134417e80911b850bf6268803d004206042b0897106ea253c6e184d9087a1f5c6e5421380420f943df8711208d060646f8181007a21041ba84cf09a2))) (q (q (ReplayFast.packedGroup 6 0xf8480c843509a2330c1ae890708961b8423b82cb020a3b8c38c868100ea1a5c323409786fa02ac3688f090e36018203bc4d1007a012406f8ca68093000401e87e909a2025c05c8001007a01241f083eb203210d471f83eb00420df40d88e310672128c058812f0f09012604b803d000202e403b8e2d0936012203bc02103ce0df40d880ab12ae17ac3688f090d3e1c6c03b80751ee2148c0808195015e0a1c0b385c31d3a38c2057c39d03a23f8c35c4097812e00f43f48000815700842414097812e13446e44097817200f4026800112e2070c0b684d1009a02941f586e7086a0664242915503ae15746e580af026237141ba83eb004217ec0cd815b123a02ac04b880a815f05446e283eb0042066c057815a82db1954000415b86fa17ec44c40b9807a00041ff84d10171037e3b98000817300f400080b9009a1fa471340b981be02e401e804d0002388c0268dbf03b638a206fc1f5007902e6268803d009a387a01ec4d10079020e1f4808f0f3a130431a40518c7e42ba01ec001007a014462a8083051602e46628243061a401c3bc88f2817338e47158375014a0fac30f86d10da61b8c38f835d086a02e447987e7089e06d443440b98a06047a041c03d00a23154192800103860a2c7158e35004238e40418e3b0bf602e466283eb02ea066c3cc854281730c3c4794083852a3eec4794051807a000402880830516316a041cc53092a020c62b80010172317421e805f17f6090c1869007017b1de41c140b98106315c26f83e50002194c5fd80250736105c0e7879c810700041b9886f18ba20345fd903d0106237a028c001051600f400080b9001e014406f80bd17b617a40ad40bd86ea0f9c300870c80a302e40058003007a0084000805109be140c3298385017a0dd40b6864310261b4c21a871f023d05b626f815716c503061ba84df00061cbc060843501fe03cc15683b1085902f626f81570cfd01460008051101a331c6618ca703e614aa028c001007a05bc05c800f000600847b282950e6e3ce4112823301be0dd4397870f018210d436980ff01e619b415680bd037603542168bdb02da014426240b9807a000405c81af036e074c6658243061a401c26787791c85074e0e98243061a401c3bc82770bd221020e9cccd0bd2330a0dbc021011e18b41f38a71030238c20d7c03d017200040db81d3035e077471685e91c810776121837d0cba1b441878f490e36068c3db8276836f0f9c04781b683a7163466640b98002074c26f8653070a02e466186e7052a431429540b9811e02e45388e30817300843ce87331d1e02e404785170b763de444d87bf208e106c228837b06e20cfc2c485ab0721074e000816f036e023c39b880d0f8106de53886c31c590596121830d1f1205920d7c30f11e105be1f283851b9205bc71f41a7846e411a0bac373064a029444283eb081a066c4a580af05da22520b7c1b106fa0084494827f071a1da42f541659efe05920b3c0210e95018601081b112ae01d403b85230cea11f41658725020900f601e806111ad055e2ad8f390a160a8c11983b080c315fc01ec03d00c23142044c08f1155018601e81250002149462e8c5b18aa237c187842917f6314c2ca8afe807b018471080010516018401e80011c52389c4658e1f061e10f444d8cc080c3018426f80010112053e43388f2826b053c434408980c2137c01e80011efe04d40ab810d099e3f844338089199206dc1218f8902cb06ec144820c82af137c4338840826b137c4338276821b0074047859280c30184710810d024b0a2c000410d80c200f4000810d099e049472a8e491ca610f4187889b19a1049670f843d113e24443708719024a0c3c6e981351cb1049666a829719510436086830f0c5104366ea8e5719ae06c400e808f0d9e2f82030c00100c200f40868e3b1c6a38ac71c8dc3117a065c5ea410d800200f487584e5021a04940ab815b087a0594663830f0091059614b8625194e068c1ca415b84ee0c3c666415799860c3c4204125803a023c1f4879d0c5a1ccc37c8125077a39046e5842316c904967168e3304162102086ce3f1c62391c6e48379087a06c4251819717b501862ab81dc807b00042ad803d09be3c9a01ec00109b2194c4828e231c42330400e808f1b7e06c43678bd0800300040308125021a00f401787c721dd049600080611a21043601e800100c2303468b8d111a2a0dd40868d1f0bd2347409280030fb6246440185fe824b01840008d17021a347c68a843d1a2200f4606837506ba1b8477180210bd2347406887b12002200c0d18b21125601d2086c061000234546888c0d007a00bc68b8699005e140c68e80f70a8211a4877406180020184086803d02ca00ba086c00100c230546058091024a043418a8c1c821b0004030810d007a00bc266857718310496000806118160244086803d005e137c39487db15f2142444783411d1e30748238fd518360db4128410d80c20004607406180c2000c000810d024a1f6c0ab831500c2000408682a082af13d40304125800634ac68082850a3610b2030c001021a018401e802f024a059c0ab802d00c200f4000802f02ea09bc88f415782de00bc0ab83750f8e163a0abc285004200bc26f81d3099a0c4c30c86cd0da21b4c325869f0e9a3ab40c7818d220a068c0d781a702ae056c0ae822503d6) (ReplayFast.packedGroup 6 0x1a64042c03b12b6007c27e8661067610f405e8783021a14ac25f84a9010a03ac2ab89910c3a0de474f913d1a4d021626b8fe7010a10b4088c155032224ba086c4d70a72118a05ec66109fa0cec21e8091011e02f4254852b0bb203ae17184cd1a960a5c6a840bd811e14ac04884a90bb213f419d843d000213fc2a0813501d60db41ae80bd0dd103ae2a084ff09ae0b22060c07900e30f241ae403f80f206ac00f864f0cca3ba431f803f00ea01c47b4871503960584161811d08f500ee02580010076030467a40e38a4e341a060c02f1a72098468340ab86160c7c08d40978356419a01dc0c10002025c055803b01633af4676403b81620dd4055809701820084000809101c633ec1f2803a81c7030405580b1005e181c0488375004200dc1e680e31dad02ae04b80c1000233f405883750bd210f467d835d0dca1d3c0558ced1f76085413f906d156502ae0588375087a0d7437480970042024405540b1812e000467940ab80020b6c31640978182025c05580eb0162041432186d30e3e0f9401785030dce10d408f826119fd041668e85271a1902c61ba8021012200dc1e68ed707ca02c2075c0c1012e02ac01780c10c0e192430386e701c70f841d440ab81c603ac0558551020a149c687410586ea17a421e89911a1903ae071810506ea03ac01741059a1e149c68f4101887a2642075c43d06ba1b842d88e8f131e0e42071c09106ea00bc07180df04c2343a071cd2b1a0206ac85440df86ea091204bc0c11a0a025c2938d14812f025c0608d050a9a00bc281809101be34fc1169113224e1a44347827f0dee1c7c33e40df812e00040608d050356153401784db0c0e16c43b385a106da045204bc0c1005e037c04b8d3f1a2a34142a887270301037e06080df005e35046828285104a0d1a06fcd150a4e3412065c00101c502c6058802e8183000401780e30182133468082611a4503060178d0b04c234f205ec63f01c6030405e83348183340405ec1ab0316216c35240b98042411403c87548163098468640ab9a3e17a468e40a580f20dd4010807508f23c240ae86d1131e13e204bc71d1a09012e02680970096340a04fc55900ed0266010806b06161b8419f8e85028d025e0258d0100ee153c19a40779fc200ba025c04d0002012c0178cf11a4200bc02680771a6e3f1c4894077809a0ecc03b8d35099a34cc29385ad1a26100425f806880ef01342f18d130a4e244a025c001005a1ecc27f83ff09a6261c25480e30676178c3b6404986ea157404f4001807a01240258c15009a304404c80008093000401e804b012e3494092804900ee34bc26e84cd0155025e03b803d009a340c03b8125007a013400083ff1a62013469a86551a6e076c6964077809600f400080770132349203bc03d005e012c000809700ee32241868243200e1de42c34077805e137c3fc8076812f00f4000809701330ffc0174097807a04940258d4707d634e41a68e9881070134690406999120134642404b80020a2c01e804b181e306c0348083004a023c0524083807a012c60d806900020ecc0248c0b1822020c7988c1c810700f46098c1107d2023c300812107a60bc2034c03d009600041d9804909be2fcc1868243047a02f2025c001007a0ecc024804b00d234a40418f2d191d01a669a8d3f1a52020c6478069021a3554281855b1229020e26f830d048608f43bc90d880970ecc024803d0002012c01084df012e140c14a855b1e72194c7b2873715ae089404c8c831a46030404140998162025c7b2822509be194c01083e5190e14ac1ba87390b5602647fc4097812e02c469585e91a4502c60478021014b44043394097864a025a025c3b3009200f400080b9016202940258d21085217f2025c0b101961f6c0258d2d164a165469b404b8fb6007426f85af009602940868f7f066e354a065c0b107d2023c0658d2d1a6e17945ce40cb814a0ecc21440b18162137c0b284cd10ce323205cc04909be00f4000815709be194c05c8f31190902e605c87db003a3d9411282950a06156c04140b99e623482058c165190502ae4338d44812f05946428c910bd2321a025c8671a79012601e8001005e01246088c151836304c24a90eb15f2241460e843d070622a41878bf2809300f40178001009202ac6988d211a06025c0258c84812f34d46978097015f00445ce4097803a025a055d0eb009300f401780491a5e34d46908b250fb63e1c000803d005e34c4681866f012f023c2d7856d0f5234ca024c03d0092350c6928b291a7200541bc8ba10f1e01e43708ee300ea06c46834049807a00040248b2b1a9a349c69d84f3002a025c6a7810d0222322a04bc80d1916023c1f480eb1ef1012601e80491a5234fc6868b2f174e0de40d880150f1e01e41e44049807a0004216804909ca025c1218395115a1f9c11e87891fb213247c481a105ce40bc065891b03ee024c20280f308fe1c2c2894097885a17f404b8c87192210ac63f4097803a023c1f485af0f3a18b47bc87330dd20c6c4d38d410b0a34f2024c55b101a3d9414a82251f7613c43b6801d0a02020a01ec03d0092025c00080490156134446f830f17f502ae01e8049009a134446f8c5118a6315c012806c812f1f1c46f40778f8e14aa024c00100920ffc01e4049800200f43b98077007a000402480b9101200841be81b1012e)) (q (ReplayFast.packedGroup 6 0x39e413141f988b2097436041c781221404266878d1bd630f40e38bc48353061c055414d815602ec0a681e700a602440c381f903e20b5c0d4414d817602ac0f380530122022c26b83f70a02061c8698f270b72083c0a68541017e0e440e9852f08820cc448b82d50216034a0a6c8e302820a440fc863b0d2205341168dc905e638fa0fcc61b08b209742d441a9999609745fd414583fe05120d0c1a9103102ee05584d7017607e486981a083f3004426b8091030e07e426690d31cda138463341f989ae16ec79384cd212902ee048818717a6013c5ad8e3118a6002405d41f18c36372461a80bb845a02ea0f5c019108507860088bbe819b20ac06e813f01360284220846b07be109408580cc838f08b40e341b3836602e20efc1ad06e6128a0eec0111dd9076e04883ba815702ac089cfbd044215342f781130af506d60da8e20815702ac04581410d32072c0dc868b0f5e16e47fc839102fe0e841aa41b988821ed40dc41d798f2098473641d38a06182c2e684410a1d0746718826118b5072e2a08503122e055c33c860b070e0e7c25e41c7802202ea0e1c61b036f3d8c0bf8a7a836b133472841af804e0dcc17986d51d3e0a9419541a1899a2f8a0cdc0111e3d066600684a6815702ac067829f0332066c2668e5107fa39620cdce2107fa389a0cccc51099a317a0c0c4cd1ca5033e6e984cd1b7d02ae0c085bb03320a7c05580cf214e13346398c7906e624ea067c1410522315c62a881718b502ae1ba81ab033602ac2668e711ce6174411680ce833706ac1748375004e066c71a8e3905e617441168e9f083a14a41ae82830b65066e0d58375004e1bfc71f82bb0ba205d402a8bda8333060414f88dd06ea06642668deb1bc2379c1238266833305046e18dc905221bfa0c0c1811c3e06562668e4a8303140435881950332318c6348c6703020b720ccc1ab033213347308e6d0a1a1bfa0ccce2d1c5638c41be86fe832b37746ed8dd710623702055c09101a20c64055418192f6318a0bec07902eb06ac17983790edd05be31f8ee9211905b60d18f6682cf11042eb41658816338a0b0c027004644320adc01f00322c0a0abc679091a245a0a4c079126a1e5208fc01f023d01ee6ec807b1871032e0458211019604fc0a3c1f7048211020a1c43d1d0104d6004835710010496142843d0ad61a8404b411f804e2362065c211051e032a08ec6910d5e0b8208dc19102ba1a9a063c0c704b104560268622821b152c252410580120b0207dc70d054103ae29f814881c7013424040cb81160b92062c12301f5030609182748163152c0fc40af800233d2045c17d0b3d00f6091803c810b003c0a1404b809a314201fc54f1fc100ee01f803b009630542a7804d00ee304202bc22d060e4474232404b8076015c0258c11005e00fc28180010a8200dc1f790f507b60f74062868b1ff619e202bc03b182600ec6058c1d007e015c0008c0900963044017843d09fe021460d838f181a134c87140858076012c608803f1daa00ba02bc03b04fe0a147dd8c0c809700ec248803b182600ec01f8c1d0002302421e804b181a07ec0488229077e184a025c03b181600046048fbb0fce09fc11280bd182e06b4777818f06da1a745408e85077e053201fc383007700fc025803b1a5e000467a83a701c600fc0258958807f021401d8001007e015c679808b19d633c4057805304ae2c7478b80150d4618b4374874319ee269c7b8835f03223cea057c90519e1022e04880b0810b00fc000803b19e2015c6798cfd19d6280c21e808b010a33b4029828504ae2c7400a8f170c6a3f2417f90ad0d5e1d4476486770b92071c7ac4085810a33aa045c09119da02162a88fbb04fe0abc2578cf680af032c01fc03b007e340c01d803f010a015c04580af1a41022e69681ab003e3af40608d1280af015c68980911a6e285c50c85611a0606ac84082850d4a1a8c74f86f71a5a024421e90a906b63d641de837706de115c209831d1e81015e2938d02807f015c01f8085120a07ec0758105011607cc13c4105820a341468a8d230122138424341058366007c1bc81050c76253c39084350a4617e42ee4105812207cc67f40eb803e342468c8d3b09e606ac060c0910c620bfc49786e303c1020618d8f5880af021404080568117348c0fd808a810300fc04280eb03f604140608080820b169c15f8279050a0432040c01f0c5a1ba4040843d122234248408d188103343c6a780811a3d03060fd801f0122347c59091331a3210f41bc80c1173103ae07581050a4e13d2086c2bf09e61d5c13c41058cd61a8c7dd87e704fe0894352827081d7079c04781fd0bb204142938d091a1e10f4263403f810a1c24042803f00af34146a085271a2a07ec0488057210100fe042803f017a07ec216403f89ba021400f80bd03f63b5401f866b0c5a1a4437480eb021a10f468791131aa9043626e8800807f007c048808f1a3e2c8467f8a11141a2e64075843d035601e4374807110c600fa075cd1f1a2217dc5cc40bd89ba219a040c3790356007c2b688b30cd6138432f87210102148a042c03b12b6021407581fb017a10b4086866b0d220a7c08a84cd0952121c8658d4a81d7241404240bd81d607ec21680bd021a19ac3488115099a342c68d91131aa104566948d0109c23442086c091095103ae7988084817b) (ReplayFast.packedGroup 6 0x35c21e867b04fe08240a340d78422012c266811b18f5032602e8059008a084408d897c80bb01648598059008a084409e815d0fb2012c02e80df01ae2f245e380c91711035e00880d7099a37ac0648cb081af37b4659842f1bdd017602c8045042204f40ae87d91bb637741e780cb19560fb476880f080b30164022821100ba046c62a40c9932e022202cc0c900ba011408480df042204f409f81910fb2046c898804b02ba035c21e8c5b17f6238c02c40d7999a1afc06b41098422046c89885a881bf032c02240d7999a041c72340c980ba0114108811b18a50176022804b1b82370c6e5843d00ba1f646e48dc3186a226c0658ca680bb44c430d40458096011402e80d7019238747028e111c1636e45e7843d03f60d9489e8b570dbe1ba400c865102de385c1f98c4a81af017402284cd1c1601c60fe8db880bb0114025807100ba032406b8e751cc22fa4728828500220d941688ce118de06ac2f182f9211e39ca06bc04b0122035c06f8bf117be10f40fd8af109ae0064006880081bf012c00883650122042463d80df0cd608ac1a286910289042604890810062317c37481fb03d62c2206fce5b18f633a400f84e10b3a423c73d40d78122012c7378be300224204633405d809613346e9805d03f611c2038c04500e2032406b8e61035e39c41308c6e81af012c0648071008a024406b810917e2037c5c041098096024400881dd06ca0344374803118f5035e04880271cde2f8c142801103363f247338191027e13fc2a08806819313340224071804e011402584cd00bb37b46f08ddb178a02441b2843d00223aaa022c0c9008a37c45e58df303f615cc5a88019009637f46fa843d1b5e0504620866700f205f40388df706da1374081855f0d3632d40478110808b032402580451c8a38dc6e38e2517b2316404881fb210200245b040458192012c022805d17a62f545ee812516f90176025814100ba38ec7c68c551c42419c00f84bf0bc607ec34e8cc51c722d74771869b00f20db403a405d8122035c1428109087a15ac37286a100621a940c68c5100ba07ec47186348213314c70f908103f600245ad40d78122012c7198c5d1c52007c0d5825d03f6391c5b2817d22b2064c720819106da1a6c0aa4045809605046e08dc31b7e2ef46e58c35012207ec21e801f168e186c0228e9306da3714067c68b011606e433c40c9809603247228df91c6e371c142809103123162064c04b01922f2c6fe8df31bea10f46d78027028231043338375094601c40c880791ec62d42064c04b01922f545de8bdd01220a140c48b7c8193009c02580cf01ae317462980c918a9035e02580d7012238ec7158261012e178c71a869d04da38e206bc1ab009606241428e3306ea0ba40c98ccd036e2d92067c04b1b82370c6e58091186a10f40a9872f0386329a064c091087a0a142b4856b04b61b9431a805d006102fe08c822b01ad02ae0d5912a809702ac1e0804a80b70f64410404b81561ecc06780c9009602ac05f84cd015601347258e5318be43ec2e8404b815601346f88e1f1c4602ac02685010d62389c116804b003e17440ba853700b62f42064c0ab017e140435880cf021213340648e17035e382a064c0ab1f820f8408981af1f820f8463980c917d9044e7338e6d040a0df46334109819e02ac0898df3021237da089c0ab1f820f8408981091c7e05041488c5706ea0c02089ce2d1c6208b48048c528213009c17986d51d3e220a067c0ab009a3f1c08480ce821f13346e9410981563f1c28086b1021213346dc8de71bd608b47e083e1201230f2084c5010d6205046d780d91b923f041f08291060103666e083731b8902fe2ac83d904d61d047de8221021e15f42e980d881571fdc05f80ab1c0e37d46da81091c0207ec5aa80190226383c3a18902822737d40d68ef91205042605f80ab1bea06bc7078261188d02fe3fb8113029a02ac0b9895d038e061c4ae8501001a00640148141099a312c70d808b0356046c0848cbb07ee2f3c2dc8e0b02fa083c70b80bf157e3fe20e3c4cd009e2d5a0b9c113029a02ac4ae817282271fdc0a680ab099a044c6d88e050442046c6214113829a071c05581130116009c0fe82211df2046c0d181ad039631220fec027099a312c1308e170ba20bcc1898998822713340898db883f309343cf8ff883a70df405c41c7815605346d98dff188a009c0d0c1ab09d905363fb80ab028206840a6850103f62d4400c8daf0cce310408d821704c6071c6fb854103a61df41b68381179602fc03c819100ea3dec0c541c798822d4400c81a982fa2f2a0d0c7f7015637c4013814d1b5e310428082611bee0bcc36a86b108b5053605587f71be5046e09e811b027d02ee00f8308815702ac0d480bb029a06844ae850103ce014c09a81c705ae13345f48c6f1ce633840458365003e06ac11683f70ba23d9c2dc8e710322083c05f41c7815602ec0d0895d216506860d4814d0176370c71c80bb03ce02ac0298b5d003208b45ea8c550a6e05f4280819106c638d20a6c0ab12ba02ec71584cd1cc104d6008800d15dd02ee0d480ab017605340f380530122071c0fc850103ce014c2668135003e00643c68b08826b133404885bb0c761a4435181fd09ba1d0c09a81a1082104d626681e700a602445ba8c7917de06ac352827f026907f631d82f303ca)))) (q (q (q (ReplayFast.packedGroup 6 0xe4022804b186a3174142807f036e2fea022c04b000e01c40bf813b012a064402287150a6e023434e822d1986332c1368555134501c60038dc106ea05fc04a8ca7023a1b5474f870f0c3e0d741f0888b1b91015e02b8007009a01c46218db1023608840f74071800e015c013805b01be13340384057800e013402b80a500b613345ef8cd300220b5a052c04b000e013402b80391056032406b805b099a396c72c80a5045a15147294057800e02fc02d80c9007202ec2668027000e00b4055817f1ec602e426a81910a0a062c27c869d0d420cfc7428ead05c2015a06bc775080203b430b40c98192001c02684cd00b6374a064c00700b602fc01384cd19622f14046811d002218ea05fc1b7007102ee01c882b00963d8c0528191099a02fc29b8c731806103c63d40a582fe07e204cc04d0192334204bc007009a37c43b2837305e637ec36a8e9f1d0622341ae407f811a16fa02bc4cd1726336c27f836502c900e601c8057000e013408f8daf16a231046f88df304c206a46fb403980ae012c003805b00fe013401c8c5d18a2025c62d822d18a6217c2328c570346055c33c8387073e12cc16640978096001c02b8039009a314462e807f028200b4629829118ae419c136869c8073015c025800700fe013408f81ab023607fc01c84331c521a9430a84bf0d3a389c08a802d1d0a1c6426a85551c3e388c05d84ea807301fc02b804b000e013408f8039012e38cc5b282611c8205f45ee4097800e013408f85e316c638c40e88e3f02fa2f6a01cc07f00ae012c003804d023e13542aa80b9005a00e45b28b5f0f5a025a01cc007009a012c04c82851c66390405d81750a7a0bcc01c86b6813306ac77b86a502ba1a7409d89770a0a2f5c0528e2c80ff001c02d8057168e001c0268dbf0096372c61a808b023e035c6e4807f1b8a07e40ae88190d221b546e080990e1e0d7c1f083d70599035e003804d1b7e30d40a084d50aaa02e401682911b8a370429e815d027614140528bbc8173155422e4057800e016c05c8057000e013408f80df03de035c13090ec81af035c5a240df9b66068462240c9809a00b466a4057800e01340258057021e01342668e5b18be00b42f18e5880af0324003804b00ae1fc426682611611015e026811f0682035c266826118f62e0401681d706ca015a06bc341099a30f45e283650615032602580072176133401681d71cde178c63340b9800e016c003804d023e032405c80d7099a374c5b48c5f02fa2f7a06bc373099a06bc61e8bc503662d3205cc04d030213346f380ab18e62dcc5f6850d0171016e13580e700b50326003804d023e03245b7819502821e942668be303a6319a064cdd918ca06ac77c825280fb008c03e40bb86ea0de4711407d84563aea03dc317076d0176008800d15d5011602280230456100c33486ed18b90116666846117f5001e022802b000e01147de815d0e82064403e86a7188e0114003807d00ba01ec064874103220a147de815d0d4e088488c813516fe088488c874103220634350874f0d46195c7de815d0ac20d94750806706da107c2e385f90176206c3be8c6c81931d040c88fbd02ba1a9c62a407d800e011411091191696006402e8bc31f7a05746da8dc300221ef465683650e820644025807d1b9e110c6f18c3b10320194328868880fb2d2c6e18bc300220d040a48c3a80f7012c00380451f7a05743a081911bca1a9c638405986ca3f3489e400780ba016402282211f7a05743a081910ac21a9c003807b00fa2dec88c8573087a0d9489e86df0dca1ba4328874f0c7e019c762818b083e068c2e285f9122e312203ec04504421d040c8805d00b2001c03d8fbd02ba1a9c620407b887a158414280910cf606344fd86a30d4208b474f86f70e9e0d741de8f59220a0e4c23983cd08ae0c6c2099091155e3d02003c0451f7a057402c874103221a9c0258c4f0096011411091190a663ef40ae805d00b21d040c886a700f62c2c5c1836501223ef40ae874103221a9c025801903d63f2431d80071df21ba414182810d2219440d2913d0296019c21b822713b601f203dc04b18b901660228221223201743a0819100f610f402c8daf17762d141b2913d0dbe19440328c3280b301740228221223201ec1109119087a03240cc809101ae2b9400c862d03ca1be402c8bc681af44f437481e30c590326048822122322ef45a381eb03e21be402cc059212101ee3a081910096372c5e48dbd169e0d94048895f187d017602287410322012c02e807b1c0e3994142818d0d3a3a147de815d0e820644110911916da006440d88191cbe398c2698ab32122141c2b7407b80ba01147de815d0e820644110804b223201ec06486a7188a0a9c0c882850122056c7e440c984424464025874103222f947068b7122b231aa03dcbd31be638cc5ad8285012200640048fc880bb375c6d98045044244645a48019012237045e080111f7a05742b0863b03ca1a440ea807a80b30f340ed4045808a016402e80c90422133408d8c6e8193032402e8059008a0844266811b1701032602e80c900b20114108813f032204f40ae836501ae037c21e8031099a19ec37086e904fe3a1431f81f70e2a08947d78c0281bf0044108813f032204f40ae87d90096133408d8e7b19d2023c81f810681af032402c836500ba0114108813f0322) (ReplayFast.packedGroup 6 0x6560ad8039032a32840268d8d1b02011c6d1802d1b520fac0c48e98832b1a1467c8195036e2d020cac03902b601346c68d8106820c2c0c4c365176d011e0c4815b176e011c5a080391b02358c1b2883705dd011e01c8d63036236040238d8d03a62eda023c039008e01346ce8d630fee35cc0488bb700ff06c403f4047807236ac6b18195008e3674048808f1ae632843ee8da90856056a023c04d1b1a0df40ca80051b56358c6c081a1215e20ec34e8da91d1e1c64190832b0c8e2d0419f853b02fe011a0cac1951b3a066c0ad41a19ac609fc14286dd1ae5066e6c0804d1b1a00843d1819980222eda0cacd63036236ac0ad8379087a42a414b82af1ae636a413f87e2831314c46c0415b9af614b4082cbb31af613346cb8d7b0022056c6c9911b02462cec01581051ad9056e6bd84d119e6133402d8d96820b00e46ae8cf3002a02446bd8fbd0e82057404b8191176604146cd83f50682056c6ca41878b6213542d282d90751060e1c48d8a830306046c383791b1506061be83751b2905f6048810882f744a46df417780e2254209cc2eb02d608fc09c415982d60874125815882270d94089413b903a1e2c09d813d14da18ca0b9c78b0002207416a81bf033a04ea092c4a1000100e6611817702fa30c401b83cd02e630a40bd8c211846309c01c80ed086a076c37986e3227a2de201cc25f030230940be8c31006e0f340b98c2902f630840488c23184e039c57d8b790b520d040928038830305f44ae8c3082fb308c613817d026905ee611817702f6308a0bec4cd015a05cc614843d16f200441b2913d0dbe1b943288ec904421d040c8802b00ce308407a8ad903b505ee268802b007505de26680ac82eb06ec89d8778822f08bc38b40ad82f6045c62f800109ca05d4056816b1f560b5415482b1037e152427b4175822e317c0268c6f00021274601828b1896023c0568fab053e30f411281a3095a31ea08bcc5902ea31bc08b8177185a00040b583491e5a300a08bc11702f705dc616411782ea31bc63c8c59000227dc58487db003619cc0488117189505de003838282eb05d4601802518b20e0c0038c2d13ee2c243ed834102ee3f5439683eb18f200b4639837318cd05de0038c2d02d602345458c4a82eb0e0c0038c2d0c4e13640b58f8914163eac1e381f9049207640df41178002023c08b8c0282e7308c8608c2300b604d20b7d1191ec607fc0c887c482db001c043803a82cb01346b74125803604920adc7431b0d03e62f9819f043603e415b4155805e34da0a6c16b0299053e79185531e4605ac2a6814d9ff227540fc41478c0e07020a2c4411ec504666558007193627dc58b8b9117fe06c40e940c7865a0ef204fc119013e001c043802f028a34346838805018d05163038d0103820cd204fc087000e027c08cc5bb0232021c00385011a021e3419a40c78122001c063802e823f001c0268e6504ea047a09ac4d1007504ae0f38070824f065c2338070824b0054612411f80e2379208ec0071a42021c714411b802600ea08cc0071a06021c6ea41158bc601c2037cc93193601bc64b8c99213a04544ae8ca4822b013464e8285022a0d945c34115887a40a2089c3730682006c183401d8042007464c4101803a3aa44d340e989a235e205ed09f186101c606484d100e203240248bcb18821eec0af83c480e303a40648087009202f42678101001e135c29c88e10226023c2cb8070822733242938bfa817b238c26781010226057c3dd887118b202f462b411395fe149c5b0410196fa149c5ec40e9819201240808087009a044c07481971c7638d447981ad1d8a2a041a8869d06da1c6429087b70a763d7471c41138202013471a8b5d11722f52080c04d09ba053a078c01f1ded03a60268bd4808b0d2c02240498092134406440e39f7608541ec826b01d2028a064c0070075031e01383e50fd6253476b81cf0de102c627f88af15b619e2024c0491882001c01d80871bfa37c46f98261022637dc058887d1be902c62a7853d01e2049c2c54049800e00ec0248c530a4e2102024c007007602c402485271195012604380070092149c13b404980920dd429380c70aae23cc4c688f0818f01241ba81ab003e1c9c30e899102021b5c3918663087610e43ca870f00ea098420a8e350c42191a058cc5101623154003803b010e3174063843d00be2fec5be80070076021c0cb81df11be315c3f387ed0191031e003803b11be04bc09587e71f76089413f86371d8d02c6003803b010e050446f80e3018e00b405840e381c6237a084c9950b2d04061ba81008193009c112816d10d102c6003811102120324058887117a601b45e840b1800e042405881411c46125c26a85b1008a060c32d83e104d1044e00384a8822300bc690410982ba262421383ac81db17741698e9681cf039c0764107852602aa078c3750dae1ba438786b506b903b622090830155039e0bd821881bf009c46940c9804e234205fc3231f4a0eda05dc207128d02ae0dd844102ed02960f08dbe812f0a1404ac3af0eb23f2203fc379032501c662e85b718a5015e21e84b91eb1012e20080458a9e04341e5403986ca18b43658322800f001c1e080570072001c02680451be2001c026804b1b7e10cc03f81b71981011602280571b5e37cc0138039188205fc13080951bee025c65a404580ae)) (q (ReplayFast.packedGroup 6 0x13440d78155031d06be2678dc7035237140368dc08353133c01f8dc6834b00ec0cc8155031e1a74747800509a2000426780470a9e16b41f0815b1d0606867f08d7e833300040aa818f0d3a3a140268199118e2c920ccc04d0332066e0748cf0833304dc01d407782aa063c34e8e85009a06640cd819902aa063c34e8e85000202c480b81870a9e01dc3d58b6483372dac69b8001026e02c20ccc007094202c20aac28502aa0494058418980b600020aac285000a01340038187031205542688165086601b4720407789a201da0c3c007030d06260038285007e061e0c284cd09a2354a0c2c00704ed06060268dbf025635e20bec04d003905ce0388d6882cb348c0438e3282c3056c038808d016d007600e81610071053e02681211b61051e677812b1a01018602683b300c104ee02688ca826f00641e141199a260234034411780aa02c2030c0e900c1044e1b9894f0d6a203a085c05b008d02c60588d84820f023408b4105830204da07fc62f00e103e6459807081ef4204038401f8a96061a00ec01f003903ce25f807081db103c03840c3800e0412021cfbb0fce0e5c00040358086013401a40bd8a9606f2042c08500e102c626884cd19fa011c0768bb902b602c46d38d67005200e405e878f00f206c41bc83c88163133402384d309fe261c0ad84d3099a011c2688cfd1b4203b427f84cd008e00a400680f31b22359c1e890e31aee02445dc8365017a18ec2ce86a306da02c4061848f08da1832079c34117720d94185803881df3f341ad40eda2362d0a069c12f13f5034608c8cd8815f009c1d240ab818a0e9466a40a780de3252049c7f71ad101ce1da8d8280cf05f40384063899e011c03883aa80c302bc0268cf080ab05b4030812500a90186092818902da35a4029818902da355c0b6818902b601846b881f3184101860c4816d00c6056c5d68d6906ca01840a38d7501ee3082030c16d0312140405380671ad201843c6805280cf05b405381890a021364000814f1ea205ac033813b1be1019e0b584cd02e63812031c16d0312140403380a700c63c8c0fa854d120637d2033c16d031201cc0338fc703ea011c2668d6880cf01cc033816d031214046b78df513ee053c5aa8e0f179a044c703407380ce12840b6805480cf05b400080550312000401d816d0d25018e0b6818900c2029c0b24049800e012467f40618312034c6b5405581a203b40ad80a7007200841ba806301fe018421a844d01de0d7407c86e11dc601cc03c8067129e117c20480551afa20ac0558e9b02160f9c64b4067811a024464e8b3d021620ac055406181fe029c1ba802100ce0184049836500d61b843748ee30c5a01cc046809100f2327459e810b01160512049c0211ab235f404882bb012a18b46bf827f0dae17843218d8280cf03fc0538409002220ac08380f90156042c16f8c971d8625546c1406382b600e406880ed00ce018c204882b020e03e407980ab05ea05fc88c809320ad018e053802100c2018c048862d0dae1ba4321806b06ca35646c182bb012a249c6bf4061814e0dd40108fc107c2203c1978e99011a1b441af83651e121a7c38d8d5900c2224c6bf40639afa0d9403586df0ca2022c03181990685019e0ad80a700720dd40688435089a019c20480111afa1d6c1f083e70c2e168a033c0a706ea10d41ae86e11d1e1b8c22680210c6202340488c9d1afa0cbc43083e10c2e2cf2031c06700c6064403c8184820f0a3408340d18b762ebc06884cd0ff903460768baf02b6029c04880d1175e1334023911b081103b60768091007613442678d7d02cf3f1c02340ed82b603b446680eb09a20a7c0538fc71afa360c1f28a71007103b60538cef099a011c384802e814f140407680a701da04940cd90d3008e056c06284cd01da04940c481fb081201345d78d7d166e33bc048808b0332356401c80f900fe005478b81671afe18b4351868b0dd2173c449419b89ae03b609280d39762066c6c4809101d233c46bc805302b600dc2f7854d1af2362428083651f7a08843a083db0af606740cf827b0c8a0bdc07685df086a1824320860b05da0b6474d80d30389066e6bc844d1f82159c26680470bba03b424485991df50666146829302cd065679083c683130a547ed80011d7a079c07e8071010e19820c2cf63167904860388d6a819b02340488cc4817f13342688047005633aa032c065007101ee0268d5f02b644e4675804f088a2ccc0238741032235641b2802b1aae02444af803880a71334023c68519f236040ca8d9d02b6014c002808f012232846b987dd04222edc6d4873706ca36ac018843d0dc21b947478ec9008e363482383e500f5011e0ca8d9d00a602446b9868519f2084439b8dab02b636045db836500621b9476486df0d921944370864d087a023c65080050006011c6d184d300720f5405f80dd168201e41884053832a36740668d731ac61a1467c815b1b0204846c680531682003401c8015012a09fc0238da309a6101c5db835706ca06144af41219b02056c09080d181a200e2090c1991b0103360668d8d033636ac0ad81951b3a36043428cf9176e17941f287d91b5103360ad8d810312066c6d581a11b5206546ce815b087a011c6d184d31b021a1467c812107d208446508bb7007203340088407168106860238fe71b45066e34287f719f1) (ReplayFast.packedGroup 6 0x4940ad8003003a0f8401c80a914e100760928025003a00bc00185ad00890096005800d0006006c09283410e5a13341f085ad008d0076268800b804a002c0178125000600cc00e8aff05221b6200ec00b005e00cc0018109003900ce0928032804b0494012803380720084005802f0006356414886cf175d0096005802f000602bc004800301ae316c5ed88db1b910076005802f010e002400180af1b92012c1d5400b801206dc092800a802f102404b400b800e2cdc6bf800300720a441be8193175d002600b800b0002000c00484e301b624fc3ed861b00de14ca004c017001600240008051000627dc0fa8459000205ac09e81ff13ee1f6c046847500662d9403784a6802f002c004800100060144012803d044a282a004c009002e01345e84017802e01340048bbe802f0024005804d00d21f6c5758051002e00740048003009a025c02a8be080d300744fb800a803b00040054009801207d40054009809a00240018051186e01346e68dbf014a0d940808dd1007e043a004c01d00160144001804d00d20a14037851b164a005c00480b480d30074005804d1a6e01a472e804d017238a427384cd02b2396a034c01d009a34dc0058051000608bc4fb8b6b002e002401ec1631e19007601e800b809a002c034806b00da33c400e804d1762000c03c80111af101e602a808a80db01ac005804d01d101ae02880230456001c034800b000601ac31d80f90d5e3d0c03684bb099a020a036c007009a01b404380759a6600fc377406d809a396c01f8e5680d7001c026811b11ae020a034c00b009a356c0268013800e05ea005c00b0026056c028802500062eac034862d0dd235641b2806b007101a6005801300223562009c0510016004c01f809f019208ac2688dc501b2372c0b88dc9052202f2009c3ab0191002e028800b0026001c034802f0f660cec0038069005e134c115802500060a147a18eb900fa1aa435786ab0346057474787331d3e1a7c28882c5005a34fa034c4cf00d203cc056406989a2021c0c24013800e00fc0178051045600940018013007e01440018069010e001c07d4069810e165c07c8c7680270a1406990ac8017004c005800301fa011602384cd166e05bc08b401382b60144001854f007e004c0a88038802700940ad8045002601d2005c051004a000c0348079007e01fc005800d008b01b46bf400b804a153c005802f0052013428481131d1e35fc1a0872d0e0e0f846d2801f053e05e4022400b801613440898d7e80ff001c343802e80f3014403c8007008e01fc222408d804a0fac083407f80a201a403f80788117025c058407f800e011c0288025099a01fc2ed84cd000e000c04b80b1088e35fa03fc0070052014401280030f6602c404b8007081101e607e8687019101a6061815b00d2210427e406980a200fc01784d11b8205940768e2c80a3014403480c3016d01a60288cab00d2000c000806f19be1ecc0688cc280ef001c2a3407580b600ba034c04d199e0146034807713ee01d40288079195e00fc850407980a201dc03a8069000601bc03c81f519c901e601f86952145014603c807700ea01a4028800300fe1e8c03781f509f501fe1018b1080f301a403b807513ee1f6a03bc069000e01d4414805100061334023803f193e05f43d1407580d2001c64b8ca700d21364001806f0ace3332034c06900ea329a034c06900eb014426684d1005e00fc646406980a200040018c97004e320c0438ccd050a122c09781310f89014602881e700d2029c026807503ea335a03ac05103ce01a40538001009a32a4001806f941614d47d540698b02013400183b3000e01a405584d101bd01460268bfd009a335404c804d1952000c0d880510322062c351807500de001c497811b198101d6026800109c624fc58a8f170fb63302028c04d19820134654800307660144037800700d2046c2cb40518002073458a807f171d000e092800300ee023402d80071045000e0288077036e022c02d8007013a011c01c80c300ea0014001804d099a01546ac8baf166e360c058828501c235fc26981f9019e15040ae87af029216e4745405180ee016c003809d008e01d4061803906ea15543ba84d5086a1134266835d0162040c6ac86e9050a01446bf407580ee016c003804d0116128401c80750346060c33c8157005a1ebc1c383a1056501d60268077000e12845d881b7167200e403c8d5b000a015405890670d3a3b8c03a836d019e041204ec4a100ef01dc04681e7009a0ecc04e884502310276000813500ee020c07f804d1196153c04e8d791fc2388c0d68055033103fe03b804d0e06340a03bc00500ee00ec26881ae80ef01dc00081550076133c26880ff008d055603b81ab00ee000401d84cf015a134407fc54f1fc20a4203bc16d034a05840aa808d01fe134403b8b1281ff00bc59184cd007e2cb203bc005010e133c268807715d22d840cb83d901fe1b6c5b1416d82c205541dc8b1e82c30694000808d007605b40d98161059e035c26884cf030e237c08a8e4282c3001413585ad013a10d41f08161007e1b9c0368c00836702340f6826b0b5a027421a83e117ee1b9c65541a5800200ec0d29138813b0f6404e826a834b01540ad80b1050a00e43ff843511a9055601d8155000244e40aa802900aa06920aac005007604dc043868d0d3e))) (q (q (ReplayFast.packedGroup 6 0x1c59b84091afa00346b48091012a005401c400d8006001c0ad8d7d0fee3614193800d0de61f646c18089002f032c64b400d800600046be869f0dc61d340c6818f00620d742e585c903220d7c28f85e721f235fa005c001050a01546c2400980760004001800702b61334023800b00122cf43a0802b176a06446b7836500aa02c4142818d0d46195c0324009800e056c006805500020244003815b01620a14004400d800e0154058843d00562cd43a08bad03220d9489e86df0ca20192004c0091f660632005c007006500263518e9f0dee02040184005877a10f43a24001800a002400e80110002002c003800d00420094599834100363ef4110815d002e0f3405080d50082192c84886cd1092359200bc0210016001c01282211f7a00242b080170122007400880011666006c0028341034e35940bc8ab3003e17bc0ad83e1018e02c2012c00b0f96008600284cd0016001c2508046801b002c0038001001a0012000c001004200ea00bc007002d008600389f70066001200ec00b0942002c0038bab0016001c03d4017805a355a005c0010075002600180052166000c0008d07000e1f2c6af4005800204946ac80071a0100062688a610012048c00080130042002c5a38019010e00146e58dc1087a1bd47af8413006a229c2398bbd03d61ba4018845706c218f4199863b0d220db43a98137099e068c33c8dc50a3e17142e5829b0bd9002e2688009000a048c00080130042021c6e58dc1069e00440a98c348013048c0044005811e005c0028ca7001632aa00bc0910d75001600e81230002004c0438017000a08543f38fbb0fda089413f84d11b82372421e8025168e057c0a586910d1a3a7c3a6835d128a172c1b685191b89009606e80e50135005e6ef800b1b95004e89c8017005e004c0ad81fb0072009404880c5099e011c02a80371daa02c4142812d055e1d8459f4025804a00be00184cf008e1544268815b007a004400b812301d60154193805f192e1fb40178d82807b145400184d1099e011c2a8807b00aa0c9c0588fe11f7608546bf827f123e1a843a7894500e6172201bc15b087a045a009c01302b5009626881728027004c00bc0030c1d004e28a801109a2004c0488d6880271a4c0098117087a18e43518e9f0dee0ca41ae40138d2618141428116802300440008013033500460088017004a2f7a00bc011000e1f2c5d84011802e20b400b80110079005e01f8011006e001c00b8120807f001c6bc8011105a37c2008c03f008600440038d788087001c02180550162001c021815b007e13340238365006e10f41429028808700fc008c1e7002100fe00181b50006001c3e58d888023015401e8091006e1f2c00884cd00de396a008c091002200da01ecdf1099a1f2c70240379b7e043c0018dcd1b9e001c6ad803d079a00dc6ea8fbd04421d04051843d02d206445df805d01ea016201ec0031b9e001c6ad81391b6202446e684d921a6375402b8bbe804b13345e840138006001c01d81c9007a001c01d809100261344003803b023a0094628403d800e05dc01d4033899a05fc7de8046805f015405884d110de0682016c02b008d008600384f4802f00ac029400b803a002c0038ebd002e134468740178016005c00e843d00423eec147855104fe001c01685c90bce17c40ba84f50ac2107c21e8fbb04fe001c01685c90bce15242688b971a1a0d9407789450322342427f850e805b1d4474f913d09a22e5a010cfbb051e09fc3f382250aa217c410a833d156642440dd85e7079a15242e48ad51eae1d240028eda803b002c0038141003a0eac0a3401d800e0cd200bc0031b86005c00e8d5e802f001c004400b802e002a00ec0432165005e4168000801702fc6ac40098aca000e00580090006007400b81e700c5005e1e081468013002400183ff09a20f04017400d8fb60034599400b81c6000a004c00b000e0134001812b1a060504004400b8006002c00b8043009a04ec4ad401d8002005e1e080028017000c1e08060801313440c04003801604940018007009a00cc6bc4003801601340bd800b024a053c0048021002e000c3ba8401005a0434268804d1225000e005804d002e04940a78003004213446788d371a6a08b425684cd035a01d200bc00b024a053c0018021009a38a45e88d211af2049c7138125001601340a7802100121dd4200802d021a2322008c06f1c51002e00e800b00020024313814100221f1c0a6400b803a000c010800b000e02c401e8d5900b601140b7801b002d00f600380328017002c01d401d8016007401e8001007e37dc3e38048807f002c00e803d0002133401f8e17009305ac26c8541005a065201fc00b031200f60268049007a33b200ec00b009a012428b802f003a00f66b48033899a042a00ec00b0a2e1284017400b8016007403886ba803b007401984d1035100ce00e800b000602bc267803309fe00847f080b90a9e39ea019c003004a133c01f80ac804b265407b400b8246000434984cf008e153c2688fe1001500867e380250a0215640108f23000e014a012c5010ab23c8c01080070f6601346bc800b012500862ac804d004a00840128559099a3f84026802f1f8e34ca012c1f5010e133c0b340219fc2044200ec00b00ee00460058125003a35840ad802100222eaa010c0030072008412a401d8016) (ReplayFast.packedGroup 4 0x574747800f03f63cac715898f0021003e00480030199003600380050016003400780270032004426881fb15d1003e0048001000a003c0488013050a1f14097848a8027001402a84d1001a2f72007c0050012000402a800d001e134405980090002001404881310915003e00580550012001c0028201004e008c00c801103f62b7c2218af0801b00240008005000e002c02a8091010a0034009800f004e008c00884d103f62c4c2218b60801f00040048005000e003c048848b03d204a43dc4013800a0004004800b000e01540488085032e13443e28013004e00440fd8b64802700040048007000a003c0cb80910265003626780048017001c09580008013001c0388000800f04940098005824a00ec00480030002001c6be8baf002a00a4005800d1ad207ec0488011008a039c15c8741032206344fd86a30d423a7c37b874f00aa000c0ad8a391afa3614193803102860ef400285cb06ce0d84163400b8006000400a800702b635f4005801b02e61bcc05d86e30fee3614193835d06da013c0a2868b0022050c6bf4015800600040038d7d08122cdc00a800b02e61fdc19387d91b0622a400b401b8002001c00581730fee36140018001000e002c0b9827f02b635f410887d9027e07dc6c1819d033e29b404481bb0482325a00ac0030002)) (q (ReplayFast.packedGroup 2 0x12006c00900020014003800300aa003c0af8013002200342688e3b050a0d1c62a400f800a000c006800f12e9004e02a8003001200140038001001a0304007811f18c62db4142815f01e1003e0028003001e13440068c54801f0154004800700020014005800309a200344ca85971c760a1435280f10d3a) (q (ReplayFast.packedGroup 1 0xc02a80090016001400683a5012238ec08a8c54801b003c001800d000e00140008c5b00ce38e2005c00f000e238c003800b004e07ec008400f89a2) (ReplayFast.packedGroup 0 0x38001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28912 : (runProg 6 (evenMask 217) (s28912,get4 s28912 0) p28912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h69 h74 h77 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s28912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4950,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1316,Z6290,Z1316,Z1316⟩,⟨Z2231,(R Z7064 u71 71),Z2231,Z2231⟩,⟨Z3234,Z7698,Z3234,Z3234⟩⟩,⟨⟨Z360,Z5227,Z360,Z360⟩,⟨Z1471,(R Z6488 u85 85),Z1471,Z1471⟩,⟨(R u112 Z2429 112),Z7309,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3464⟩,⟨⟨Z741,Z5565,Z741,Z741⟩,⟨(R u96 Z1651 96),(R Z6739 u71 71),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7502 u85 85) u98 98),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3721⟩,⟨⟨(R u116 Z1034 116),(R Z5998 u101 101),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2009,(R (R Z6898 u70 70) u71 71),Z2009,Z2009⟩,⟨Z2999,(R Z7594 u98 98),Z2999,Z2999⟩,Z4760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5067,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u74 Z1353 74),(R Z6372 u101 101),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2260 48),(R Z7096 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7734 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5328,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),(R Z6541 u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2467 48),Z7329,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3522⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5662,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u50 Z1732 50),Z6795,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7522 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3824⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z6066 u70 70),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 Z2061 112),(R Z6952 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3047,Z7617,Z3047,Z3047⟩,Z4782⟩⟩,⟨⟨⟨Z165,Z5107,Z165,Z165⟩,⟨Z1398,Z6414,Z1398,Z1398⟩,⟨Z2327,(R (R Z7118 u71 71) u98 98),Z2327,Z2327⟩,⟨Z3331,(R Z7765 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z538,Z5391,Z538,Z538⟩,⟨(R u32 Z1577 32),(R Z6616 u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2485 112),(R Z7353 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3615⟩,⟨⟨Z936,Z5766,Z936,Z936⟩,⟨Z1822,Z6815,Z1822,Z1822⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7545 u101 101),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z3860⟩,⟨⟨(R Z1199 u71 71),(R (R Z6129 u71 71) u98 98),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2112,(R (R (R Z6974 u70 70) u85 85) u101 101),Z2112,Z2112⟩,⟨Z3115,(R (R (R Z7644 u85 85) u98 98) u101 101),Z3115,Z3115⟩,Z4848⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5179,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1419 32),(R (R Z6455 u85 85) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2375 112),(R Z7143 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3386,(R Z7800 u101 101),Z3386,Z3386⟩⟩,⟨⟨Z616,Z5520,Z616,Z616⟩,⟨(R u32 Z1628 32),(R Z6717 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2615 113),Z7380,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3663⟩,⟨⟨Z997,Z5864,Z997,Z997⟩,⟨Z1928,(R Z6845 u98 98),Z1928,Z1928⟩,⟨Z2946,(R Z7574 u85 85),Z2946,Z2946⟩,Z3880⟩,⟨⟨(R u96 Z1244 96),Z6242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R Z7008 u70 70),Z2189,Z2189⟩,⟨Z3155,(R Z7670 u85 85),Z3155,Z3155⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5001,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u74 Z1336 74),(R Z6354 u85 85),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2236,(R Z7082 u71 71),Z2236,Z2236⟩,⟨Z3250,(R Z7708 u101 101),Z3250,Z3250⟩⟩,⟨⟨(R Z404 u71 71),Z5234,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u77 Z1498 77),(R Z6494 u98 98),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2433 112),Z7313,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3498⟩,⟨⟨Z749,Z5579,Z749,Z749⟩,⟨(R u96 Z1655 96),(R Z6745 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2770 118),(R Z7508 u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3741⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z6029 u70 70) u71 71),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z2026 u71 71) u101 101),(R (R Z6920 u70 70) u85 85),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7598,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4764⟩⟩,⟨⟨⟨Z141,Z5072,Z141,Z141⟩,⟨Z1371,Z6390,Z1371,Z1371⟩,⟨(R u112 Z2274 112),(R Z7100 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7740 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z517,Z5338,Z517,Z517⟩,⟨(R u96 Z1549 96),(R Z6556 u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2473 112),(R Z7334 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3555⟩,⟨⟨(R u50 Z898 50),Z5692,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1783,Z6799,Z1783,Z1783⟩,⟨Z2823,(R Z7529 u98 98),Z2823,Z2823⟩,Z3828⟩,⟨⟨Z1155,(R Z6092 u70 70),Z1155,Z1155⟩,⟨(R u112 Z2070 112),(R Z6958 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3051,Z7630,Z3051,Z3051⟩,Z4791⟩⟩,⟨⟨⟨Z187,Z5130,Z187,Z187⟩,⟨Z1403,Z6424,Z1403,Z1403⟩,⟨(R u77 Z2334 77),(R Z7124 u71 71),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3339,(R Z7772 u101 101),Z3339,Z3339⟩⟩,⟨⟨Z557,Z5397,Z557,Z557⟩,⟨(R u32 Z1581 32),(R Z6624 u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2515 113),(R Z7359 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5816,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u116 Z1850 116),(R (R Z6821 u85 85) u101 101),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7551,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z3867⟩,⟨⟨(R u32 Z1210 32),(R Z6134 u71 71),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6981 u70 70) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7650 u85 85) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4868⟩⟩,⟨⟨⟨Z308,Z5200,Z308,Z308⟩,⟨(R u32 Z1431 32),(R (R Z6461 u85 85) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2386 112),(R (R Z7150 u71 71) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,(R Z7813 u101 101),Z3424,Z3424⟩⟩,⟨⟨(R u77 Z654 77),Z5534,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1636 32),(R (R Z6721 u70 70) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u116 Z2661 116),Z7396,(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3670⟩,⟨⟨Z1018,Z5871,Z1018,Z1018⟩,⟨(R Z1950 u54 54),Z6853,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u50 Z2964 50),(R Z7578 u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z3885⟩,⟨⟨Z1255,Z6250,Z1255,Z1255⟩,⟨Z2205,(R Z7019 u70 70),Z2205,Z2205⟩,⟨(R Z3179 u54 54),(R Z7683 u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5057,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u74 Z1341 74),Z6359,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2241,(R Z7086 u71 71),Z2241,Z2241⟩,⟨Z3259,Z7715,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z426 1),Z5262,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1505,Z6508,Z1505,Z1505⟩,⟨(R u112 Z2437 112),Z7319,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3505⟩,⟨⟨Z777,Z5584,Z777,Z777⟩,⟨Z1723,(R Z6767 u85 85),Z1723,Z1723⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7512 u98 98),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3760⟩,⟨⟨Z1095,(R Z6048 u70 70),Z1095,Z1095⟩,⟨Z2030,(R (R Z6924 u70 70) u101 101),Z2030,Z2030⟩,⟨Z3029,Z7604,Z3029,Z3029⟩,Z4770⟩⟩,⟨⟨⟨Z155,Z5086,Z155,Z155⟩,⟨Z1380,(R Z6401 u85 85),Z1380,Z1380⟩,⟨(R u112 Z2285 112),(R Z7106 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,(R (R Z7746 u98 98) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z525,Z5359,Z525,Z525⟩,⟨(R u96 Z1559 96),(R Z6562 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2477 112),(R Z7340 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3561⟩,⟨⟨(R u50 Z903 50),Z5706,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1796,Z6805,Z1796,Z1796⟩,⟨Z2835,Z7535,Z2835,Z2835⟩,Z3832⟩,⟨⟨Z1164,(R Z6113 u71 71),Z1164,Z1164⟩,⟨(R u112 Z2076 112),(R Z6962 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z3080 116),(R Z7634 u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4814⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5138,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1407,Z6442,Z1407,Z1407⟩,⟨(R u48 Z2349 48),(R (R Z7128 u71 71) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3372,Z7779,Z3372,Z3372⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5404,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1601 96),Z6692,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7366,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3645⟩,⟨⟨Z969,Z5831,Z969,Z969⟩,⟨(R u116 Z1854 116),(R Z6829 u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2928 113),Z7564,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3871⟩,⟨⟨(R u32 Z1221 32),(R Z6156 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u10 10),(R (R Z6992 u70 70) u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3138,(R Z7656 u85 85),Z3138,Z3138⟩,Z4892⟩⟩,⟨⟨⟨(R Z321 u5 5),Z5206,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1445 96),(R Z6468 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2405 48),(R Z7157 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7827,Z3433,Z3433⟩⟩,⟨⟨(R u77 (R u69 Z664 69) 77),Z5541,(R u77 (R u69 Z664 69) 77),(R u77 (R u69 Z664 69) 77)⟩,⟨(R u96 Z1643 96),(R Z6728 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2673 116),Z7492,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3699⟩,⟨⟨Z1023,(R Z5958 u71 71),Z1023,Z1023⟩,⟨Z1984,(R Z6862 u101 101),Z1984,Z1984⟩,⟨Z2984,Z7584,Z2984,Z2984⟩,Z4736⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R Z6262 u101 101),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2217,(R Z7035 u70 70),Z2217,Z2217⟩,⟨Z3191,(R Z7688 u98 98),Z3191,Z3191⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5062,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1348,Z6367,Z1348,Z1348⟩,⟨(R u48 Z2249 48),(R Z7092 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,Z7728,Z3264,Z3264⟩⟩,⟨⟨(R u74 Z504 74),Z5291,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z6524,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2460 48),Z7323,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3514⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5607,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u50 Z1728 50),Z6775,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2795,Z7518,Z2795,Z2795⟩,Z3820⟩,⟨⟨Z1103,(R Z6058 u70 70),Z1103,Z1103⟩,⟨(R u48 Z2041 48),(R Z6948 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3042,(R Z7610 u101 101),Z3042,Z3042⟩,Z4775⟩⟩,⟨⟨⟨Z160,Z5096,Z160,Z160⟩,⟨Z1394,(R Z6409 u98 98),Z1394,Z1394⟩,⟨Z2303,(R (R (R Z7110 u71 71) u85 85) u101 101),Z2303,Z2303⟩,⟨Z3325,(R Z7752 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z534,Z5376,Z534,Z534⟩,⟨Z1572,(R Z6569 u101 101),Z1572,Z1572⟩,⟨(R u112 Z2481 112),Z7349,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3594⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5730,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6809,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2839,(R Z7539 u101 101),Z2839,Z2839⟩,Z3855⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z6121 u71 71) u85 85),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6970 u70 70),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3101,(R Z7640 u85 85),Z3101,Z3101⟩,Z4822⟩⟩,⟨⟨⟨Z262,Z5144,Z262,Z262⟩,⟨Z1411,(R Z6450 u85 85),Z1411,Z1411⟩,⟨(R u48 Z2360 48),(R (R Z7134 u71 71) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3380,Z7794,Z3380,Z3380⟩⟩,⟨⟨Z590,Z5414,Z590,Z590⟩,⟨(R u96 Z1605 96),Z6708,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7373 u101 101),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3653⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5837,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6839 u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2936 113),(R (R Z7568 u85 85) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3875⟩,⟨⟨(R u96 Z1236 96),(R Z6166 u71 71),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2172 74),(R (R Z6998 u70 70) u98 98),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3146,(R (R Z7663 u85 85) u101 101),Z3146,Z3146⟩,Z4906⟩⟩,⟨⟨⟨Z354,Z5215,Z354,Z354⟩,⟨(R u96 Z1452 96),(R Z6481 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2409 48),(R Z7170 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,Z7851,Z3452,Z3452⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5560,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1647 96),(R Z6734 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7498,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3706⟩,⟨⟨(R u116 Z1028 116),(R Z5982 u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1993,(R (R Z6888 u70 70) u71 71),Z1993,Z1993⟩,⟨(R Z2993 u114 114),(R Z7588 u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4752⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6282,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2226,(R Z7057 u71 71),Z2226,Z2226⟩,⟨Z3211,(R Z7694 u98 98),Z3211,Z3211⟩,Z4934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4957,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1330 u10 10),Z6349,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2232,(R Z7065 u71 71),Z2232,Z2232⟩,⟨Z3235,Z7701,Z3235,Z3235⟩⟩,⟨⟨Z378,Z5228,Z378,Z378⟩,⟨Z1477,(R Z6489 u85 85),Z1477,Z1477⟩,⟨(R u112 Z2430 112),(R Z7310 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3465⟩,⟨⟨(R Z746 u13 13),Z5570,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1652 96),(R (R Z6740 u71 71) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2718 113),(R Z7503 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3733⟩,⟨⟨Z1036,Z6001,Z1036,Z1036⟩,⟨Z2020,(R (R Z6900 u70 70) u71 71),Z2020,Z2020⟩,⟨Z3006,(R Z7595 u98 98),Z3006,Z3006⟩,Z4761⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5069,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1355,Z6373,Z1355,Z1355⟩,⟨(R u48 Z2261 48),(R (R Z7097 u71 71) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7737 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5330,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),(R Z6542 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2469 48),Z7330,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3524⟩,⟨⟨Z883,Z5671,Z883,Z883⟩,⟨(R Z1734 u33 33),(R Z6796 u98 98),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7523 u98 98) u101 101),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3825⟩,⟨⟨Z1148,(R (R Z6070 u70 70) u101 101),Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z6955 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3048,Z7627,Z3048,Z3048⟩,Z4787⟩⟩,⟨⟨⟨Z184,Z5109,Z184,Z184⟩,⟨Z1400,(R Z6418 u101 101),Z1400,Z1400⟩,⟨(R u77 Z2328 77),(R Z7119 u71 71),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3333,(R Z7766 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z544,Z5393,Z544,Z544⟩,⟨(R u32 Z1578 32),(R Z6618 u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2487 112),(R (R Z7354 u98 98) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩,⟨⟨Z941,Z5782,Z941,Z941⟩,⟨(R Z1839 u52 52),Z6817,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u118 Z2870 118),Z7548,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3861⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R Z6130 u71 71) u98 98),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2121,(R (R Z6975 u70 70) u85 85),Z2121,Z2121⟩,⟨Z3121,(R (R Z7645 u85 85) u98 98),Z3121,Z3121⟩,Z4850⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5189,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1420 32),(R (R Z6456 u85 85) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2376 112),(R (R Z7145 u71 71) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3388,(R Z7801 u101 101),Z3388,Z3388⟩⟩,⟨⟨(R u77 (R u69 Z646 69) 77),Z5524,(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,⟨(R u32 Z1629 32),(R Z6718 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2616 113),Z7392,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3665⟩,⟨⟨(R Z1014 u52 52),Z5865,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1929,(R Z6846 u98 98),Z1929,Z1929⟩,⟨(R u50 Z2957 50),(R Z7575 u85 85),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3881⟩,⟨⟨(R u96 Z1245 96),Z6244,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2191,(R (R Z7013 u70 70) u101 101),Z2191,Z2191⟩,⟨Z3156,(R Z7671 u85 85),Z3156,Z3156⟩,Z4913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5035,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1337,(R Z6356 u85 85),Z1337,Z1337⟩,⟨Z2238,(R (R Z7083 u71 71) u85 85),Z2238,Z2238⟩,⟨Z3252,(R Z7709 u101 101),Z3252,Z3252⟩⟩,⟨⟨(R Z405 u70 70),Z5258,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1499,(R Z6496 u98 98),Z1499,Z1499⟩,⟨(R u112 Z2434 112),Z7316,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3500⟩,⟨⟨(R u77 Z762 77),Z5580,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1656 96),(R Z6747 u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2780 118),(R Z7509 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3756⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6030 u70 70) u71 71),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6921 u70 70),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7601,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4767⟩⟩,⟨⟨⟨Z152,Z5076,Z152,Z152⟩,⟨Z1374,Z6392,Z1374,Z1374⟩,⟨(R u112 Z2275 112),(R Z7103 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3317,(R (R Z7741 u98 98) u101 101),Z3317,Z3317⟩⟩,⟨⟨Z518,Z5339,Z518,Z518⟩,⟨(R u96 Z1556 96),(R Z6558 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2474 112),(R (R Z7335 u85 85) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3557⟩,⟨⟨(R u50 Z899 50),Z5697,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6802,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2827,(R Z7530 u98 98),Z2827,Z2827⟩,Z3829⟩,⟨⟨Z1160,(R Z6098 u70 70),Z1160,Z1160⟩,⟨(R u112 Z2071 112),(R (R Z6959 u70 70) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,Z7631,Z3052,Z3052⟩,Z4795⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5131,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1404,Z6434,Z1404,Z1404⟩,⟨(R u77 Z2337 77),(R Z7125 u71 71),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3351,(R Z7773 u101 101),Z3351,Z3351⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5399,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),(R Z6626 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7360 u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3641⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5827,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1851,(R Z6822 u85 85),Z1851,Z1851⟩,⟨(R u113 Z2921 113),Z7561,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3868⟩,⟨⟨(R u32 Z1212 32),(R (R Z6138 u71 71) u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6982 u70 70) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7651 u85 85) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4878⟩⟩,⟨⟨⟨Z309,Z5201,Z309,Z309⟩,⟨(R u32 Z1432 32),(R (R Z6462 u85 85) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2387 112),(R (R Z7151 u71 71) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3425,(R Z7814 u101 101),Z3425,Z3425⟩⟩,⟨⟨(R u77 (R u69 Z658 69) 77),Z5536,(R u77 (R u69 Z658 69) 77),(R u77 (R u69 Z658 69) 77)⟩,⟨(R u32 Z1637 32),(R Z6722 u70 70),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u116 Z2662 116),(R Z7489 u85 85),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3675⟩,⟨⟨(R u116 Z1019 116),Z5872,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u101 101),Z6855,(R (R (R Z1972 u70 70) u98 98) u101 101),(R (R (R Z1972 u70 70) u98 98) u101 101)⟩,⟨Z2965,Z7579,Z2965,Z2965⟩,Z3886⟩,⟨⟨(R (R Z1276 u17 17) u57 57),Z6252,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2209,(R Z7020 u70 70),Z2209,Z2209⟩,⟨(R Z3182 u54 54),(R Z7685 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5058,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1342,(R Z6361 u98 98),Z1342,Z1342⟩,⟨(R u48 Z2243 48),(R (R Z7087 u71 71) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3260,Z7716,Z3260,Z3260⟩⟩,⟨⟨(R u74 Z497 74),Z5277,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u77 Z1508 77),Z6518,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2453,(R Z7320 u85 85),Z2453,Z2453⟩,Z3506⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5585,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u50 Z1724 50),(R Z6769 u98 98),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7513,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3761⟩,⟨⟨Z1098,(R Z6050 u70 70),Z1098,Z1098⟩,⟨(R u48 Z2032 48),(R Z6929 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,(R Z7605 u101 101),Z3035,Z3035⟩,Z4771⟩⟩,⟨⟨⟨Z156,Z5087,Z156,Z156⟩,⟨Z1388,(R Z6402 u85 85),Z1388,Z1388⟩,⟨(R u112 Z2287 112),(R (R Z7107 u71 71) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R (R Z7747 u98 98) u101 101),Z3322,Z3322⟩⟩,⟨⟨Z528,Z5361,Z528,Z528⟩,⟨(R u96 Z1560 96),(R Z6564 u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2478 112),(R Z7342 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3564⟩,⟨⟨(R Z904 u17 17),Z5707,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1799,(R Z6806 u85 85),Z1799,Z1799⟩,⟨Z2836,Z7536,Z2836,Z2836⟩,Z3852⟩,⟨⟨Z1167,(R Z6114 u71 71),Z1167,Z1167⟩,⟨Z2083,(R (R Z6963 u70 70) u101 101),Z2083,Z2083⟩,⟨(R u116 Z3087 116),(R (R Z7635 u85 85) u101 101),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4817⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5139,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1408,Z6444,Z1408,Z1408⟩,⟨(R u48 Z2350 48),(R (R (R Z7129 u71 71) u98 98) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5406,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1602 96),Z6694,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7367,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3647⟩,⟨⟨Z971,Z5832,Z971,Z971⟩,⟨(R u116 Z1863 116),(R Z6831 u101 101),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2930 113),Z7565,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3872⟩,⟨⟨(R u96 Z1229 96),(R Z6158 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2162 u10 10),(R (R (R Z6993 u70 70) u98 98) u101 101),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3139,(R Z7657 u85 85),Z3139,Z3139⟩,Z4900⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5209,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1446 96),(R Z6477 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2406 48),(R Z7167 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7830,Z3434,Z3434⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5549,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1644 96),(R Z6729 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2674 116),(R Z7493 u101 101),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3701⟩,⟨⟨(R u116 Z1024 116),Z5966,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1989,Z6878,Z1989,Z1989⟩,⟨Z2985,Z7585,Z2985,Z2985⟩,Z4739⟩,⟨⟨Z1281,Z6268,Z1281,Z1281⟩,⟨Z2218,(R Z7054 u71 71),Z2218,Z2218⟩,⟨(R u118 Z3193 118),(R (R Z7689 u98 98) u101 101),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5063,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u74 Z1350 74),(R Z6369 u101 101),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2253 48),(R Z7093 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7730,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5308,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z6528,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2461 48),(R Z7324 u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5624,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u50 Z1729 50),Z6778,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2796,Z7519,Z2796,Z2796⟩,Z3821⟩,⟨⟨(R Z1121 u54 54),(R (R Z6061 u70 70) u98 98),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2047 48),(R (R Z6949 u70 70) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3044,(R Z7611 u101 101),Z3044,Z3044⟩,Z4777⟩⟩,⟨⟨⟨Z162,Z5098,Z162,Z162⟩,⟨Z1395,(R Z6410 u98 98),Z1395,Z1395⟩,⟨Z2309,(R (R Z7111 u71 71) u85 85),Z2309,Z2309⟩,⟨Z3326,(R Z7753 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z535,Z5378,Z535,Z535⟩,⟨(R u32 Z1573 32),Z6585,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2482 112),Z7350,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3595⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5731,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6810 u101 101),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2840,(R Z7542 u101 101),Z2840,Z2840⟩,Z3856⟩,⟨⟨(R Z1196 u85 85),(R (R Z6122 u71 71) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z6971 u70 70) u85 85),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3105,(R Z7641 u85 85),Z3105,Z3105⟩,Z4824⟩⟩,⟨⟨⟨Z263,Z5168,Z263,Z263⟩,⟨Z1412,(R Z6452 u85 85),Z1412,Z1412⟩,⟨(R u48 Z2361 48),(R (R Z7135 u71 71) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3382,Z7795,Z3382,Z3382⟩⟩,⟨⟨(R Z591 u10 10),Z5417,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1606 96),Z6712,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2612 113),(R Z7374 u101 101),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5849,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6840 u98 98) u101 101),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2937 113),(R Z7569 u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3876⟩,⟨⟨(R u96 Z1238 96),(R Z6167 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2178 74),(R (R Z6999 u70 70) u98 98),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3147,(R (R Z7664 u85 85) u101 101),Z3147,Z3147⟩,Z4907⟩⟩,⟨⟨⟨Z356,Z5223,Z356,Z356⟩,⟨(R u96 Z1457 96),(R Z6484 u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2410 48),(R Z7171 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,Z7852,Z3456,Z3456⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5561,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1648 96),(R Z6735 u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7499,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3708⟩,⟨⟨Z1029,Z5986,Z1029,Z1029⟩,⟨Z1995,(R (R Z6890 u70 70) u71 71),Z1995,Z1995⟩,⟨(R Z2994 u114 114),(R (R Z7589 u98 98) u101 101),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4754⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6284,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2228,(R (R Z7058 u71 71) u98 98),Z2228,Z2228⟩,⟨Z3222,(R Z7695 u98 98),Z3222,Z3222⟩,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4971,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1333 u10 10),Z6350,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2233,(R Z7066 u71 71),Z2233,Z2233⟩,⟨Z3236,Z7702,Z3236,Z3236⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z5230,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1484,(R Z6490 u85 85),Z1484,Z1484⟩,⟨(R u112 Z2431 112),Z7311,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3467⟩,⟨⟨(R Z747 u13 13),Z5575,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1653 96),(R Z6741 u71 71),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 Z2764 118),(R (R Z7504 u85 85) u101 101),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3738⟩,⟨⟨Z1044,Z6003,Z1044,Z1044⟩,⟨(R Z2024 u101 101),(R Z6918 u70 70),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z3009,(R Z7596 u98 98),Z3009,Z3009⟩,Z4762⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5070,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,Z6374,Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R Z7098 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7738 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z512,Z5332,Z512,Z512⟩,⟨(R u96 Z1547 96),(R Z6543 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2471 48),Z7331,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3525⟩,⟨⟨Z894,Z5679,Z894,Z894⟩,⟨Z1765,Z6797,Z1765,Z1765⟩,⟨Z2816,(R Z7524 u98 98),Z2816,Z2816⟩,Z3826⟩,⟨⟨Z1149,(R Z6086 u70 70),Z1149,Z1149⟩,⟨(R u112 Z2065 112),(R Z6956 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3049,Z7628,Z3049,Z3049⟩,Z4789⟩⟩,⟨⟨⟨Z185,Z5111,Z185,Z185⟩,⟨Z1401,(R Z6420 u101 101),Z1401,Z1401⟩,⟨(R u77 Z2331 77),(R (R Z7120 u71 71) u101 101),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3335,(R Z7767 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z545,Z5395,Z545,Z545⟩,⟨(R u32 Z1579 32),(R Z6620 u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2511 113),(R Z7355 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨(R Z957 u17 17),Z5785,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1843 u52 52),(R Z6818 u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2873 116),Z7549,(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3863⟩,⟨⟨Z1201,(R (R Z6132 u71 71) u98 98),Z1201,Z1201⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6979 u70 70) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7648 u85 85) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4853⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5194,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1425 32),(R Z6457 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2377 112),(R (R Z7148 u71 71) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3390,(R Z7802 u101 101),Z3390,Z3390⟩⟩,⟨⟨(R u77 (R u69 Z652 69) 77),Z5530,(R u77 (R u69 Z652 69) 77),(R u77 (R u69 Z652 69) 77)⟩,⟨(R u32 Z1630 32),(R (R Z6719 u70 70) u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2617 113),Z7394,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3666⟩,⟨⟨(R Z1015 u52 52),Z5867,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1931,(R Z6847 u98 98),Z1931,Z1931⟩,⟨Z2958,(R Z7576 u85 85),Z2958,Z2958⟩,Z3882⟩,⟨⟨(R u96 Z1247 96),(R Z6245 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,(R (R Z7015 u70 70) u101 101),Z2203,Z2203⟩,⟨Z3157,(R Z7672 u85 85),Z3157,Z3157⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5053,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u74 Z1339 74),Z6357,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2239,(R Z7084 u71 71),Z2239,Z2239⟩,⟨Z3253,(R Z7711 u101 101),Z3253,Z3253⟩⟩,⟨⟨(R u1 Z420 1),Z5259,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u77 Z1502 77),Z6498,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2435 112),Z7317,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3501⟩,⟨⟨(R u77 Z763 77),Z5581,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1657 96),Z6765,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z7510 u85 85),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3758⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6040 u70 70),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2028 u71 71),(R (R Z6922 u70 70) u98 98),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7602,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4768⟩⟩,⟨⟨⟨Z153,Z5080,Z153,Z153⟩,⟨Z1375,Z6396,Z1375,Z1375⟩,⟨(R u112 Z2279 112),(R Z7104 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R (R Z7744 u98 98) u101 101),Z3319,Z3319⟩⟩,⟨⟨Z519,Z5353,Z519,Z519⟩,⟨(R u96 Z1557 96),(R Z6560 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2475 112),(R Z7336 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3559⟩,⟨⟨(R u50 Z901 50),Z5703,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6803,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2833,(R Z7531 u101 101),Z2833,Z2833⟩,Z3830⟩,⟨⟨Z1161,(R Z6106 u71 71),Z1161,Z1161⟩,⟨(R u112 Z2073 112),(R Z6960 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,Z7632,Z3075,Z3075⟩,Z4799⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5134,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1405,Z6436,Z1405,Z1405⟩,⟨(R u77 Z2340 77),(R Z7126 u71 71),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3352,(R Z7774 u101 101),Z3352,Z3352⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5401,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z6640,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7361 u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3642⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5828,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u116 Z1852 116),(R Z6826 u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2924 113),Z7562,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3869⟩,⟨⟨(R u32 Z1218 32),(R Z6142 u71 71),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R Z6985 u70 70),Z2136,Z2136⟩,⟨Z3132,(R (R Z7652 u85 85) u101 101),Z3132,Z3132⟩,Z4881⟩⟩,⟨⟨⟨Z310,Z5202,Z310,Z310⟩,⟨(R u96 Z1440 96),(R (R Z6464 u85 85) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2388 112),(R Z7154 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,(R Z7815 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z5538,(R u77 (R u69 Z659 69) 77),(R u77 (R u69 Z659 69) 77)⟩,⟨(R u32 Z1639 32),(R (R Z6723 u70 70) u101 101),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u116 Z2663 116),Z7490,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3680⟩,⟨⟨Z1021,(R Z5954 u70 70),Z1021,Z1021⟩,⟨Z1977,(R Z6856 u101 101),Z1977,Z1977⟩,⟨(R u50 Z2966 50),(R Z7580 u101 101),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4733⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z6254 u98 98),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2212,(R Z7031 u70 70),Z2212,Z2212⟩,⟨(R Z3184 u54 54),(R Z7686 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5059,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u74 Z1343 74),(R Z6362 u98 98),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2247 48),(R Z7088 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3261,Z7717,Z3261,Z3261⟩⟩,⟨⟨(R u74 Z498 74),Z5286,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u77 Z1511 77),Z6520,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2456 48),Z7321,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5586,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1725,Z6770,Z1725,Z1725⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7514 u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3762⟩,⟨⟨Z1100,(R (R Z6053 u70 70) u85 85),Z1100,Z1100⟩,⟨(R u48 Z2035 48),(R Z6946 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3038,(R Z7608 u101 101),Z3038,Z3038⟩,Z4773⟩⟩,⟨⟨⟨Z158,Z5092,Z158,Z158⟩,⟨Z1389,(R Z6404 u85 85),Z1389,Z1389⟩,⟨Z2295,(R (R (R Z7108 u71 71) u85 85) u98 98),Z2295,Z2295⟩,⟨Z3323,(R Z7750 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z531,Z5362,Z531,Z531⟩,⟨(R u96 Z1561 96),(R Z6566 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2479 112),(R Z7343 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3566⟩,⟨⟨Z920,Z5727,Z920,Z920⟩,⟨(R Z1812 u97 97),Z6807,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2837,Z7537,Z2837,Z2837⟩,Z3853⟩,⟨⟨Z1181,(R Z6118 u71 71),Z1181,Z1181⟩,⟨Z2084,(R Z6964 u70 70),Z2084,Z2084⟩,⟨(R u116 Z3092 116),(R Z7636 u85 85),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4818⟩⟩,⟨⟨⟨Z260,Z5140,Z260,Z260⟩,⟨Z1409,Z6446,Z1409,Z1409⟩,⟨(R u48 Z2351 48),(R (R Z7130 u71 71) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩,⟨⟨Z565,Z5407,Z565,Z565⟩,⟨(R u96 Z1603 96),Z6696,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7368,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3649⟩,⟨⟨(R Z984 u81 81),Z5833,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1866 u98 98),Z6832,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2933 113),Z7566,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3873⟩,⟨⟨(R u96 Z1232 96),(R Z6160 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2168,(R (R Z6994 u70 70) u98 98),Z2168,Z2168⟩,⟨Z3143,(R Z7659 u85 85),Z3143,Z3143⟩,Z4903⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5212,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1450 96),(R Z6478 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2407 48),(R Z7168 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,Z7831,Z3436,Z3436⟩⟩,⟨⟨Z671,Z5558,Z671,Z671⟩,⟨(R u96 Z1645 96),(R Z6730 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7494,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3703⟩,⟨⟨(R u116 Z1025 116),Z5974,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1990,Z6881,Z1990,Z1990⟩,⟨Z2988,Z7586,Z2988,Z2988⟩,Z4742⟩,⟨⟨Z1284,Z6278,Z1284,Z1284⟩,⟨Z2223,(R Z7055 u71 71),Z2223,Z2223⟩,⟨(R u118 Z3202 118),(R Z7690 u98 98),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5064,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1351,(R Z6370 u101 101),Z1351,Z1351⟩,⟨(R u48 Z2254 48),(R Z7094 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7731,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5309,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1530 32),(R (R Z6538 u98 98) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2464 48),Z7325,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3519⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5631,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1730,Z6793,Z1730,Z1730⟩,⟨Z2797,Z7520,Z2797,Z2797⟩,Z3822⟩,⟨⟨(R u118 Z1134 118),(R (R Z6062 u70 70) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2050 48),(R Z6950 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3045,Z7615,Z3045,Z3045⟩,Z4779⟩⟩,⟨⟨⟨Z163,Z5105,Z163,Z163⟩,⟨Z1396,(R Z6412 u98 98),Z1396,Z1396⟩,⟨Z2312,(R (R Z7115 u71 71) u85 85),Z2312,Z2312⟩,⟨Z3327,(R Z7763 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z536,Z5380,Z536,Z536⟩,⟨(R u32 Z1575 32),Z6586,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2483 112),Z7351,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5743,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6811,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R Z2865 u52 52),(R Z7543 u101 101),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3857⟩,⟨⟨(R (R Z1197 u71 71) u85 85),(R (R Z6124 u71 71) u85 85),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R (R Z6972 u70 70) u85 85) u98 98),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3108,(R Z7642 u85 85),Z3108,Z3108⟩,Z4825⟩⟩,⟨⟨⟨Z266,Z5172,Z266,Z266⟩,⟨(R u32 Z1414 32),(R (R Z6453 u85 85) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2362 48),(R (R Z7136 u71 71) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7796,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z593 74),Z5422,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1607 96),(R (R Z6713 u70 70) u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2613 113),(R Z7375 u101 101),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3658⟩,⟨⟨Z989,Z5858,Z989,Z989⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6841 u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2939 113),(R (R Z7570 u85 85) u101 101),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3877⟩,⟨⟨(R u96 Z1241 96),Z6237,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2181 74),(R (R Z7000 u70 70) u98 98),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3152,(R (R Z7665 u85 85) u101 101),Z3152,Z3152⟩,Z4910⟩⟩,⟨⟨⟨Z357,Z5225,Z357,Z357⟩,⟨(R u96 Z1458 96),(R Z6485 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2411 48),Z7307,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3460⟩,⟨⟨(R u77 Z707 77),Z5563,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1649 96),(R (R Z6736 u71 71) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7500,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3712⟩,⟨⟨(R u116 Z1030 116),(R Z5990 u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1996,(R (R (R Z6891 u70 70) u71 71) u98 98),Z1996,Z1996⟩,⟨(R Z2996 u114 114),(R Z7590 u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4757⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6286,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2229,(R Z7059 u71 71),Z2229,Z2229⟩,⟨Z3225,(R Z7696 u98 98),Z3225,Z3225⟩,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4978,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z1335,(R Z6353 u85 85),Z1335,Z1335⟩,⟨Z2235,(R Z7067 u71 71),Z2235,Z2235⟩,⟨Z3248,(R Z7705 u101 101),Z3248,Z3248⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z5231,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R Z1489 u13 13),(R Z6492 u85 85),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2432 112),(R Z7312 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3495⟩,⟨⟨(R Z748 u13 13),Z5577,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1654 96),(R Z6744 u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 Z2769 118),(R Z7505 u85 85),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3739⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6020,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6919 u70 70),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z3018,(R Z7597 u101 101),Z3018,Z3018⟩,Z4763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5071,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1362,Z6388,Z1362,Z1362⟩,⟨(R u112 Z2273 112),(R (R Z7099 u71 71) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7739 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z513,Z5333,Z513,Z513⟩,⟨(R u96 Z1548 96),(R Z6554 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2472 112),(R (R Z7333 u85 85) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3528⟩,⟨⟨(R u50 Z896 50),Z5685,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1770,(R Z6798 u101 101),Z1770,Z1770⟩,⟨Z2817,(R Z7527 u98 98),Z2817,Z2817⟩,Z3827⟩,⟨⟨Z1151,(R Z6090 u70 70),Z1151,Z1151⟩,⟨(R u112 Z2067 112),(R Z6957 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3050,Z7629,Z3050,Z3050⟩,Z4790⟩⟩,⟨⟨⟨Z186,Z5114,Z186,Z186⟩,⟨Z1402,Z6422,Z1402,Z1402⟩,⟨Z2333,(R Z7121 u71 71),Z2333,Z2333⟩,⟨Z3337,(R Z7768 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z548,Z5396,Z548,Z548⟩,⟨(R u32 Z1580 32),(R Z6622 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2512 113),(R Z7358 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5815,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1844 u52 52),(R (R Z6819 u85 85) u98 98),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7550,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z3866⟩,⟨⟨(R u32 Z1203 32),(R Z6133 u71 71),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6980 u70 70) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7649 u85 85) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4866⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5198,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1426 32),(R Z6459 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2385 112),(R (R Z7149 u71 71) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R Z7812 u101 101),Z3397,Z3397⟩⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z5531,(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,⟨(R u32 Z1634 32),(R Z6720 u70 70),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u116 Z2660 116),Z7395,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3668⟩,⟨⟨Z1017,Z5870,Z1017,Z1017⟩,⟨Z1933,(R Z6848 u101 101),Z1933,Z1933⟩,⟨Z2959,(R Z7577 u85 85),Z2959,Z2959⟩,Z3884⟩,⟨⟨Z1254,(R Z6246 u85 85),Z1254,Z1254⟩,⟨Z2204,(R Z7018 u70 70),Z2204,Z2204⟩,⟨Z3158,(R Z7682 u85 85),Z3158,Z3158⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1340,Z6358,Z1340,Z1340⟩,⟨Z2240,(R (R Z7085 u71 71) u98 98),Z2240,Z2240⟩,⟨Z3258,Z7714,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z421 1),Z5261,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u77 Z1504 77),(R Z6502 u101 101),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2436 112),Z7318,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3503⟩,⟨⟨(R Z775 u71 71),Z5582,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1658 96),Z6766,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7511 u85 85),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3759⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6046 u70 70),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6923 u70 70),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7603,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4769⟩⟩,⟨⟨⟨Z154,Z5081,Z154,Z154⟩,⟨Z1376,Z6400,Z1376,Z1376⟩,⟨(R u112 Z2281 112),(R Z7105 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,(R (R Z7745 u98 98) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z524,Z5356,Z524,Z524⟩,⟨(R u96 Z1558 96),(R Z6561 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2476 112),(R Z7339 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3560⟩,⟨⟨(R u50 Z902 50),Z5704,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6804,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2834,Z7532,Z2834,Z2834⟩,Z3831⟩,⟨⟨Z1162,(R Z6108 u71 71),Z1162,Z1162⟩,⟨(R u112 Z2074 112),(R (R Z6961 u70 70) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3078 u52 52),(R (R Z7633 u85 85) u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4805⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5137,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1406,Z6440,Z1406,Z1406⟩,⟨(R Z2342 u101 101),(R Z7127 u71 71),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3359,(R Z7775 u101 101),Z3359,Z3359⟩⟩,⟨⟨(R Z561 u73 73),Z5402,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1600 96),Z6642,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7362 u101 101),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3644⟩,⟨⟨Z967,Z5830,Z967,Z967⟩,⟨Z1853,(R Z6828 u85 85),Z1853,Z1853⟩,⟨(R u113 Z2927 113),Z7563,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3870⟩,⟨⟨(R u32 Z1219 32),(R Z6154 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R Z6989 u70 70),Z2144,Z2144⟩,⟨Z3137,(R Z7653 u85 85),Z3137,Z3137⟩,Z4882⟩⟩,⟨⟨⟨Z320,Z5204,Z320,Z320⟩,⟨(R u96 Z1444 96),(R Z6465 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2402 48),(R Z7155 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,(R Z7816 u101 101),Z3430,Z3430⟩⟩,⟨⟨(R u77 Z660 77),Z5540,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1642 32),(R Z6724 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2664 116),(R Z7491 u98 98),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3684⟩,⟨⟨(R u116 Z1022 116),(R Z5956 u70 70),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1981,(R Z6860 u101 101),Z1981,Z1981⟩,⟨Z2978,Z7581,Z2978,Z2978⟩,Z4734⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z6258,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2214,(R Z7034 u70 70),Z2214,Z2214⟩,⟨(R u118 Z3189 118),(R Z7687 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5060,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u74 Z1347 74),Z6365,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2248 48),(R Z7091 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3262,Z7727,Z3262,Z3262⟩⟩,⟨⟨(R u74 Z501 74),Z5287,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1514 u85 85),Z6522,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2457 48),(R Z7322 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3512⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5597,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u50 Z1726 50),(R Z6771 u101 101),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2787,Z7515,Z2787,Z2787⟩,Z3763⟩,⟨⟨Z1101,(R (R Z6054 u70 70) u85 85),Z1101,Z1101⟩,⟨(R u48 Z2038 48),(R (R Z6947 u70 70) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3041,(R Z7609 u101 101),Z3041,Z3041⟩,Z4774⟩⟩,⟨⟨⟨Z159,Z5094,Z159,Z159⟩,⟨Z1390,Z6406,Z1390,Z1390⟩,⟨Z2300,(R (R Z7109 u71 71) u85 85),Z2300,Z2300⟩,⟨Z3324,(R Z7751 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z533,Z5374,Z533,Z533⟩,⟨Z1570,(R Z6568 u98 98),Z1570,Z1570⟩,⟨(R u112 Z2480 112),(R Z7345 u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3591⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5728,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6808 u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2838,Z7538,Z2838,Z2838⟩,Z3854⟩,⟨⟨Z1192,(R Z6120 u71 71),Z1192,Z1192⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6968 u70 70),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u116 Z3093 116),(R Z7639 u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4821⟩⟩,⟨⟨⟨Z261,Z5142,Z261,Z261⟩,⟨Z1410,(R Z6449 u85 85),Z1410,Z1410⟩,⟨(R u48 Z2359 48),(R (R Z7133 u71 71) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3378,Z7793,Z3378,Z3378⟩⟩,⟨⟨(R Z588 u10 10),Z5413,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1604 96),Z6704,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7369,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3651⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5836,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1873,Z6836,Z1873,Z1873⟩,⟨(R u113 Z2934 113),(R Z7567 u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3874⟩,⟨⟨(R u96 Z1235 96),(R Z6164 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2169 74),(R (R Z6997 u70 70) u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3145,(R (R Z7660 u85 85) u101 101),Z3145,Z3145⟩,Z4904⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5213,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1451 96),(R Z6480 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2408 48),(R Z7169 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7849,Z3437,Z3437⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5559,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1646 96),(R Z6732 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7497,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3704⟩,⟨⟨Z1027,(R Z5981 u85 85),Z1027,Z1027⟩,⟨Z1992,(R (R Z6887 u70 70) u71 71),Z1992,Z1992⟩,⟨Z2991,Z7587,Z2991,Z2991⟩,Z4751⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6280,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2224,(R (R Z7056 u71 71) u85 85),Z2224,Z2224⟩,⟨Z3207,(R Z7693 u98 98),Z3207,Z3207⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5065,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u74 Z1352 74),(R Z6371 u101 101),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2259 48),(R (R Z7095 u71 71) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7733 u98 98) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5318,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1532 32),(R (R Z6540 u98 98) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2465 48),Z7328,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5649,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u50 Z1731 50),(R Z6794 u85 85),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2807,Z7521,Z2807,Z2807⟩,Z3823⟩,⟨⟨(R u118 Z1139 118),(R (R Z6064 u70 70) u98 98),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2058 112),(R (R Z6951 u70 70) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3046,Z7616,Z3046,Z3046⟩,Z4780⟩⟩,⟨⟨⟨Z164,Z5106,Z164,Z164⟩,⟨Z1397,Z6413,Z1397,Z1397⟩,⟨(R Z2318 u13 13),(R (R Z7117 u71 71) u85 85),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3328,(R Z7764 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z537,Z5390,Z537,Z537⟩,⟨(R u32 Z1576 32),Z6592,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2484 112),Z7352,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3614⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5749,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1818,Z6814,Z1818,Z1818⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7544 u101 101),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3859⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z6126 u71 71),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2110,(R (R Z6973 u70 70) u85 85),Z2110,Z2110⟩,⟨Z3109,(R (R Z7643 u85 85) u98 98),Z3109,Z3109⟩,Z4847⟩⟩,⟨⟨⟨Z267,Z5177,Z267,Z267⟩,⟨(R u32 Z1418 32),(R (R Z6454 u85 85) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2364 48),(R Z7142 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R Z7799 u101 101),Z3385,Z3385⟩⟩,⟨⟨(R u74 Z605 74),Z5455,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1608 96),(R Z6715 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2614 113),(R Z7376 u101 101),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3661⟩,⟨⟨Z992,Z5859,Z992,Z992⟩,⟨Z1924,(R Z6844 u98 98),Z1924,Z1924⟩,⟨Z2942,(R Z7571 u85 85),Z2942,Z2942⟩,Z3878⟩,⟨⟨(R u96 Z1242 96),Z6238,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2183 u98 98),(R Z7006 u70 70),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3153,(R (R Z7666 u85 85) u101 101),Z3153,Z3153⟩,Z4911⟩⟩,⟨⟨⟨Z359,Z5226,Z359,Z359⟩,⟨Z1466,(R Z6486 u85 85),Z1466,Z1466⟩,⟨(R u112 Z2428 112),(R Z7308 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3462⟩,⟨⟨Z724,Z5564,Z724,Z724⟩,⟨(R u96 Z1650 96),(R (R Z6738 u71 71) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7501 u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3719⟩,⟨⟨(R u116 Z1031 116),(R Z5992 u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2002,(R (R Z6894 u70 70) u71 71),Z2002,Z2002⟩,⟨(R Z2997 u114 114),(R Z7593 u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4758⟩,⟨⟨Z1307,Z6288,Z1307,Z1307⟩,⟨Z2230,(R (R Z7060 u71 71) u101 101),Z2230,Z2230⟩,⟨Z3226,(R Z7697 u101 101),Z3226,Z3226⟩,Z4948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28912 ok28912)
