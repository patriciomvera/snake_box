import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s36313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 6272640665065582018582) (lf 57349)) (node (lf 12081004709) (lf 6715371531134182948888) (lf 12081004709) (lf 12081004709)) (node (lf 401441) (lf 9371783754641110941742) (lf 401441) (lf 401441)) (node (lf 16980353237) (lf 1157560355573907498) (lf 16980353237) (lf 16980353237))) (node (node (lf 1006739467) (lf 3391797) (lf 1107996566926999578) (lf 1006739467)) (node (lf 11879686315) (lf 9150548914451132366872) (lf 11879686315) (lf 11879686315)) (node (lf 113813212455051) (lf 9372026963314640552008) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175128777) (lf 9076437670186895654920) (lf 16175128777) (lf 16175128777))) (node (node (lf 1187857) (lf 3309943) (lf 9076897053841562697766) (lf 1187857)) (node (lf 16308986037) (lf 9372080982320913285148) (lf 16308986037) (lf 16308986037)) (node (lf 7583965257) (lf 1107974028146950152) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 6051207673089068548108) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437673631771) (lf 7895981161854204739600) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 7600833269868454576168) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 1157562553255018518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243499579) (lf 9224047654872394416142) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 4764803079) (lf 3457297) (lf 9002902903167637831702) (lf 4764803079)) (node (lf 819750800968704134) (lf 6641611576436974796824) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105505) (lf 9150666020136072118318) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 1071967772794011722) (lf 14967070935) (lf 14967070935))) (node (node (lf 909820592747806859) (lf 3260743) (lf 9076545771971115532324) (lf 909820592747806859)) (node (lf 61026049810471) (lf 8855148809891132719132) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432139) (lf 8855419053356566134862) (lf 14027432139) (lf 14027432139)) (node (lf 16846282987) (lf 1107960283042889736) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 9076743933653255077930) (lf 7674638256168252850316)) (node (lf 1482917) (lf 8043555122140730982430) (lf 1482917) (lf 1482917)) (node (lf 1522263958689046546) (lf 1157533965281181708) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 8389566517) (lf 7453223273088327909388) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569883) (lf 7896044212248988041232) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124085) (lf 8043600163634562908200) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 141303619682330) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227619420) (lf 9224110705267177717774) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 747687700647411738) (lf 13356032135)) (node (lf 11342766217) (lf 6863008534118911098904) (lf 11342766217) (lf 11342766217)) (node (lf 127007486189767) (lf 7822347328837284118582) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056861) (lf 1099009161767583854) (lf 1056861) (lf 1056861))) (node (node (lf 112710479126669) (lf 3227987) (lf 9076707901557701165092) (lf 112710479126669)) (node (lf 131403384971407) (lf 7527055294175667142684) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 9372062999808240975958) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554573144268) (lf 9076545756577952743432) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 17044108140551) (lf 8043465042451602014224) (lf 9224317901636362715206) (lf 17044108140551)) (node (lf 12416639143) (lf 7527109338470707314718) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 1157516373229092878) (lf 14832804051) (lf 14832804051)) (node (lf 69826975031351) (lf 8781415867995595816972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431759) (lf 9298140877041540218896) (lf 52231030431759) (lf 52231030431759)) (node (lf 16980091061) (lf 9150512894450206359592) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 1071946882073083940) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889967) (lf 7748524301755060109326) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 79791760605869319544422404) (lf 3408169) (lf 891806189405683738) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 7822320290746845429784) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512009) (lf 8043699252721969889338) (lf 13490512009) (lf 13490512009)) (node (lf 9445732885817342951584) (lf 7305541231908302716936) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81605370651179753903570950) (lf 3539297) (lf 7748524314949199642662) (lf 81605370651179753903570950)) (node (lf 7583703085) (lf 9371783744745506291740) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 1157502079175065608) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452463) (lf 9076707886164538376200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782161559) (lf 7526983229984559317008) (lf 9076870056433054236754) (lf 118209782161559)) (node (lf 3825655861) (lf 8043708244528061857822) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 1157560353694859278) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 9076743917160580661260) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270353) (lf 6641539518842936737816) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 8855364991469339918380) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1157559255793827878) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 9224470993237368012814) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 8781397859094644441110) (lf 155655)) (node (lf 1324087980348211239) (lf 7600815246673852039192) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564849) (lf 8043708253324154880046) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 945864784204152902) (lf 16980353181) (lf 16980353181))) (node (node (lf 1812062219) (lf 3359035) (lf 1126015363751493658) (lf 1812062219)) (node (lf 11611234445) (lf 9372026936926361485336) (lf 11611234445) (lf 11611234445)) (node (lf 120410416439435) (lf 9371873843126332932172) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081577) (lf 7305586267904576503816) (lf 16712081577) (lf 16712081577))) (node (node (lf 26939175854089) (lf 3449251) (lf 7748524317148222898218) (lf 26939175854089)) (node (lf 16241836212) (lf 6715371534432717832222) (lf 16241836212) (lf 16241836212)) (node (lf 14027448521) (lf 1157503178955145228) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 8781325796003048243212) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738724379) (lf 7600842263873569800208) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 7379481348182792060968) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 141298384551962) (lf 1777753) (lf 1777753)) (node (lf 140204713140411) (lf 891790796242763790) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 8781559988681230073878) (lf 2617434119)) (node (lf 1035927981531652230) (lf 7527055291976643887128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1671368) (lf 9372080992216517935150) (lf 1671368) (lf 1671368)) (node (lf 14967038159) (lf 1107996569813041226) (lf 14967038159) (lf 14967038159))) (node (node (lf 24740957921293) (lf 3408201) (lf 7748398213060121411620) (lf 24740957921293)) (node (lf 61026049777679) (lf 6346436651858344083484) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980237) (lf 9298239990318203011150) (lf 13758980237) (lf 13758980237)) (node (lf 16846250155) (lf 7305649318299359805448) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570224147) (lf 3506557) (lf 9224443987032766529578) (lf 5570224147)) (node (lf 12685058213) (lf 7600842271570151194654) (lf 12685058213) (lf 12685058213)) (node (lf 133605361377491) (lf 1157540562351046668) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 9076536751577721241612) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736280076) (lf 7527172381168909221904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 7527109343968265453608) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 141304022384666) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498824769596) (lf 8781397854696597929998) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 40133852209159) (lf 3408159) (lf 945846087204503578) (lf 40133852209159)) (node (lf 11879653513) (lf 7822239225953552613400) (lf 11879653513) (lf 11879653513)) (node (lf 127007486173319) (lf 9371900852629469298742) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827033) (lf 1157560360137310318) (lf 1827033) (lf 1827033))) (node (node (lf 918820095555379338) (lf 3391829) (lf 9224317882944665042980) (lf 918820095555379338)) (node (lf 131404458745999) (lf 8855220867485170778140) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300615) (lf 9298276025712291807322) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554572898476) (lf 7748398197666958622728) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 47830836371475) (lf 6862891436130552741904) (lf 9076897071433748742214) (lf 47830836371475)) (node (lf 135802102669479) (lf 9150422816960100646942) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449557) (lf 1157533965415399438) (lf 16443449557) (lf 16443449557)) (node (lf 136905775538391) (lf 7453376395475658784780) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 105014031999119) (lf 9372080975723843518480) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 9150548923247225389096) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 1157562554194542628) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099733975230) (lf 9224263827654508593166) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110511187370119) (lf 3195179) (lf 1098971775351734298) (lf 110511187370119)) (node (lf 129205167022219) (lf 9298059816646293913624) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027399305) (lf 9371873833230728282170) (lf 14027399305) (lf 14027399305)) (node (lf 16242262246) (lf 9002641686692668473352) (lf 16242262246) (lf 16242262246))) (node (node (lf 113809185431691) (lf 3309935) (lf 7748542329347709157414) (lf 113809185431691)) (node (lf 11879702701) (lf 8043708243428550230044) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 738678858701897736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017710) (lf 9003083039456151584776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386419859607) (lf 9150296708473952649232) (lf 9224480037820018114642) (lf 963870386419859607)) (node (lf 8120639541) (lf 9371900839435329765406) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 141297310711830) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515448) (lf 9224443970540092112908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1319057) (lf 7526983234382605828120) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 9372026947921477763116) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 1157562554328760358) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 891795194289274902) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1130630) (lf 3326221) (lf 7453250300183650320406) (lf 1130630)) (node (lf 100617059377319) (lf 8855193843688383250456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 9371900848231422787630) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 1098987171535028294) (lf 8523604059) (lf 8523604059))) (node (node (lf 5033385995) (lf 3440961) (lf 1126034055449444378) (lf 5033385995)) (node (lf 103915460010125) (lf 6346391615862070296604) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053955576194228362) (lf 9372026965513663807564) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136355549855912) (lf 738665108095582216) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 9224263843047671382058) (lf 82209907429036952849072140)) (node (lf 1387141674337476644) (lf 7600815249972386922526) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948553) (lf 141296639623180) (lf 16174948553) (lf 16174948553)) (node (lf 2056435) (lf 765688905285713932) (lf 2056435) (lf 2056435))) (node (node (lf 50031738707987) (lf 9150368766067990708240) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751533025091610) (lf 6715425583125804515368) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 141300532297754) (lf 5973385289) (lf 5973385289)) (node (lf 140204578791611) (lf 1098956382188814350) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 10134560903) (lf 3473689) (lf 8781596017478249103382) (lf 10134560903)) (node (lf 89462576903014139050622984) (lf 8043564126041450856472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 47834058006599) (lf 9371873829932193398836) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 1071972170840522834) (lf 14966972575) (lf 14966972575))) (node (node (lf 81000834017446539126980612) (lf 3260747) (lf 7453376408669798318116) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 8043537106642709839900) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810637) (lf 9371909876321398472788) (lf 1810637) (lf 1810637)) (node (lf 16175161517) (lf 9076536749378697986056) (lf 16175161517) (lf 16175161517))) (node (node (lf 14295670937) (lf 3473791) (lf 7748542346939895201862) (lf 14295670937)) (node (lf 65424767508519) (lf 9150368773764572102686) (lf 65424767508519) (lf 65424767508519)) (node (lf 133055538430163) (lf 1157559254048997388) (lf 133055538430163) (lf 133055538430163)) (node (lf 1135043461982863540) (lf 7453232280287582666764) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 990895282853224588) (lf 9371864802941729341456) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107757) (lf 7600959370658021179432) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 891802890870751265) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7305676343195658960910) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133315338245) (lf 3178789) (lf 765703198936973338) (lf 40133315338245)) (node (lf 32438747504683) (lf 9297978751853001097240) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575865442438) (lf 9298122883533751631926) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1810649) (lf 1126034058066739316) (lf 1810649) (lf 1810649))) (node (node (lf 1171471) (lf 3359067) (lf 7305676356389798494246) (lf 1171471)) (node (lf 8781505959783715651726) (lf 9371765730346996776988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 9372081028500401651824) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 9224137723566407106568) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84023517438318590189256710) (lf 8043483056850111528976) (lf 9076743951245441122378) (lf 84023517438318590189256710)) (node (lf 12282290327) (lf 7822320294045380313118) (lf 12282290327) (lf 12282290327)) (node (lf 2007253) (lf 1157536164438687758) (lf 2007253) (lf 2007253)) (node (lf 140204310421687) (lf 9224263826554996965388) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 999887088878010510) (lf 6862891440528599253016) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228309039) (lf 7527055302971760164908) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 1157533967026012198) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 8781596013080202592270) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261177481) (lf 3326251) (lf 945864778902454298) (lf 110512261177481)) (node (lf 1053944579064422538) (lf 7896134288639582126104) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 6051171642093026263048) (lf 1892551) (lf 1892551))) (node (node (lf 113811198697611) (lf 3441009) (lf 9224281855247157641254) (lf 113811198697611)) (node (lf 11879686289) (lf 8043744272225569259548) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 765700456466169864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372022478413690945710) (lf 639588114645499916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10330573028833030774806) (lf 6420223621556246741008) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416639157) (lf 9150566932148176764958) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 1157536164975558678) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130805) (lf 675618011176157198) (lf 16712130805) (lf 16712130805))) (node (node (lf 3020234789) (lf 8043492068447412797464) (lf 3020234789) (lf 3020234789)) (node (lf 9371806279240076607646) (lf 9371756733043346669614) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 1157536166317735978) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 6125057705276382412822) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1105927) (lf 3326223) (lf 9076563778673043652630) (lf 1105927)) (node (lf 100617059360903) (lf 6420241640352802766872) (lf 100617059360903) (lf 100617059360903)) (node (lf 1515681) (lf 9371909855430677545006) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 1126008769299300422) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3547567) (lf 7453232293481722200100) (lf 13624254603)) (node (lf 1433647) (lf 7526983236581629083676) (lf 1433647) (lf 1433647)) (node (lf 1495245659191222346) (lf 8855401038958056620110) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1958123) (lf 909801896485797896) (lf 1958123) (lf 1958123))) (node (node (lf 97316511015049) (lf 3277179) (lf 9076707904856236048426) (lf 97316511015049)) (node (lf 1515701) (lf 9150341752166807830558) (lf 1515701) (lf 1515701)) (node (lf 1728595) (lf 1157516373094875148) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1098955282677186572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85232590957989897410068490) (lf 7896026197850478526480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16845889723) (lf 7379517376979811090472) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 141301337702426) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134010) (lf 7453223274187839537166) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11208351879) (lf 3277083) (lf 9076870023447705403414) (lf 11208351879)) (node (lf 92919941079177) (lf 6715425574329711493144) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468216364308684806) (lf 9372026952319524274228) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778329) (lf 1108000967859552338) (lf 778329) (lf 778329))) (node (node (lf 95118293049483) (lf 3457357) (lf 9076689887159191650340) (lf 95118293049483)) (node (lf 105015105904807) (lf 8043555121041219354652) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523106831) (lf 9372081013107238862932) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517069) (lf 7453232278088559411208) (lf 16980517069) (lf 16980517069))) (node (node (lf 14228553880) (lf 6198790635077291409424) (lf 9224281872839343685702) (lf 14228553880)) (node (lf 65425170161687) (lf 8043591150937750011934) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544308438262711230546) (lf 141296773840910) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 9224119711366920847372) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915351) (lf 9371873810140984098832) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107357) (lf 9150485872852442087464) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 909817295487451172) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243663423) (lf 9002776797980024717326) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 1071947978161569818) (lf 40133852274697)) (node (lf 1342104577880973322) (lf 7896044216647034552344) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1477229061658451976) (lf 9372026953419035902006) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2105561) (lf 5239505895649074839560) (lf 2105561) (lf 2105561))) (node (node (lf 25840603750411) (lf 3440993) (lf 9002776811174164250662) (lf 25840603750411)) (node (lf 3288719377) (lf 8043618171436002656284) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491851) (lf 141300800765985) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192058031) (lf 9002902895471056437256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985504407) (lf 6420178585559972954128) (lf 9076897073632771997770) (lf 100615985504407)) (node (lf 135802505322663) (lf 7600977379558972555294) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 1157555955648282638) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372063017957968363702) (lf 9076707888363561631756) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1318945) (lf 8043483061248158040088) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 9371729710346070769708) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051474) (lf 1157540564095877158) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105599) (lf 9003083042754686468110) (lf 2105599) (lf 2105599)))) (node (node (node (lf 900812294115631238) (lf 3457325) (lf 1126008766681628698) (lf 900812294115631238)) (node (lf 90671650296583557193433100) (lf 9371873814539030609944) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1486237360156401674) (lf 9372026955618059157562) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16040911015) (lf 7453124191697502322696) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 9224317884044176670758) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 9298140883638609985564) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1157536164036034568) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200477232) (lf 7305550241306580729868) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14563877015) (lf 9371702673355143708688) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 9372062969021915398174) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 1157555956185153558) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056315) (lf 7748308128972945932302) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 9371657641756916432920) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 7600896323561772761134) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 1157555957527330858) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 7748371183765775745046) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 7305658333195195957270) (lf 90117)) (node (lf 1368103) (lf 6862945483724127797272) (lf 1368103) (lf 1368103)) (node (lf 96718788214909369626001440) (lf 9371846805035894243374) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1157562554597195818) (lf 14832803997) (lf 14832803997))) (node (node (lf 1812045835) (lf 3424565) (lf 1071972167417741338) (lf 1812045835)) (node (lf 103915460059301) (lf 9371909843336049639448) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 9372062992111659581512) (lf 129207314784459) (lf 129207314784459)) (node (lf 16711999689) (lf 6051207670890045292552) (lf 16711999689) (lf 16711999689))) (node (node (lf 9346855575561) (lf 3342711) (lf 9224471006431507546150) (lf 9346855575561)) (node (lf 16308986039) (lf 6346436652957855711262) (lf 16308986039) (lf 16308986039)) (node (lf 5436416017) (lf 1157560353292206088) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 6124994649384040972300) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029859676187) (lf 9371720687753653223440) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 8043555127638289121320) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 90170758299674) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702429936701104218) (lf 738668406630465550) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 9076689879462610255894) (lf 1543626759)) (node (lf 1035927981531660455) (lf 6715398552731947221016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 9445588753034933305504) (lf 9372026949020989390894) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 1157555959674814538) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155085) (lf 3293511) (lf 9224119724561060380708) (lf 1155085)) (node (lf 34637770743823) (lf 9150296715071022415900) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432139) (lf 9150566958536455831630) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 1125974681820807176) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 9224317886243199926314) (lf 7674638256168252850312)) (node (lf 16443154597) (lf 6862972508620426952734) (lf 16443154597) (lf 16443154597)) (node (lf 1522266157712302098) (lf 909815644810723340) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 68727329169461) (lf 7748371178268217606156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020867438799962124) (lf 8043618164838932889616) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 9150404808059149271080) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 135250735710234) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619388) (lf 7305658328797149446158) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 765702099425329178) (lf 7305658333200028598407)) (node (lf 11879653541) (lf 7379517368183718068248) (lf 11879653541) (lf 11879653541)) (node (lf 113812943986823) (lf 7896134305132256542774) (lf 113812943986823) (lf 113812943986823)) (node (lf 729169) (lf 1099009159620100206) (lf 729169) (lf 729169))) (node (node (lf 112711552868493) (lf 3277139) (lf 9224281854147646013476) (lf 112711552868493)) (node (lf 105015105872015) (lf 7600842270470639566876) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 9372081014206750490710) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554573144236) (lf 9224119709167897591816) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 9003083073541012045894) (lf 30238650343447)) (node (lf 12416639127) (lf 7822257243650597011486) (lf 12416639127) (lf 12416639127)) (node (lf 16443416787) (lf 765700456868823054) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537923154006) (lf 9002776796880513089548) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 86441664369572614550798358) (lf 9371927853336512643088) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 9371873823335123632168) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 1157555957124677668) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578824415) (lf 8781541969884674048014) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 92918464454791) (lf 3424553) (lf 909820588183601178) (lf 92918464454791)) (node (lf 102816082649227) (lf 7896107267041817853976) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270279) (lf 9371864826031473524794) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 7453115184498247565320) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3211631) (lf 8781541983078813581350) (lf 81605370723237347941498886)) (node (lf 3288670225) (lf 7527172387765978988572) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 725157614459142152) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407143362735) (lf 9224281838754483224584) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118209782145159) (lf 7895918111459421437968) (lf 9224444009022999085138) (lf 118209782145159)) (node (lf 3825655833) (lf 8855364983772758523934) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 1125988427059118094) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 9224317869750525509644) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 6715326495137909162008) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 9371873825534146887724) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 1107976778603741222) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 738672804676976662) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 9002758787979561713686) (lf 155659)) (node (lf 1324083581899038726) (lf 7822176175558769311768) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1564833) (lf 9150512897748741242926) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 1157540566243360838) (lf 1826911) (lf 1826911))) (node (node (lf 2885804043) (lf 3350935) (lf 1099009158747635738) (lf 2885804043)) (node (lf 97318390243469) (lf 9372062965723380514840) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768011) (lf 9371900864724097204300) (lf 129207314768011) (lf 129207314768011)) (node (lf 16174882985) (lf 7453160220494521352200) (lf 16174882985) (lf 16174882985))) (node (node (lf 44531361898505) (lf 3473785) (lf 8781541985277836836906) (lf 44531361898505)) (node (lf 16241868980) (lf 6862945487022662680606) (lf 16241868980) (lf 16241868980)) (node (lf 14027432137) (lf 725162012774154252) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 9002686724887965515788) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673615379) (lf 7895990169053459496976) (lf 32437673615379) (lf 32437673615379)) (node (lf 67624193450027) (lf 7600842277067709333544) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973401685) (lf 93469293232154) (lf 5973401685) (lf 5973401685)) (node (lf 139105067229371) (lf 909805195020681230) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 4764917767) (lf 3326231) (lf 9002920917566147346454) (lf 4764917767)) (node (lf 1384489) (lf 7600842268271616311320) (lf 1384489) (lf 1384489)) (node (lf 1736904) (lf 9371765743541136310324) (lf 1736904) (lf 1736904)) (node (lf 17114587351) (lf 1157560357721391178) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 3490121) (lf 8781415881189735350308) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 6420223628153316507676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832738507) (lf 9372026966613175435342) (lf 14832738507) (lf 14832738507)) (node (lf 15772246187) (lf 7453223270889304653832) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570256915) (lf 3359103) (lf 9076897056040585953322) (lf 5570256915)) (node (lf 16443154597) (lf 7895990176750040891422) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970954121427) (lf 1071945231396356108) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641074869) (lf 9224110704167666089996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020239958028) (lf 8043681215233716191248) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094074909) (lf 7600896320263237877800) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 747687708901818404) (lf 16711885001) (lf 16711885001)) (node (lf 16980599029) (lf 9002758783581515202574) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40134925950983) (lf 3440927) (lf 1071946878649925658) (lf 40134925950983)) (node (lf 12416524425) (lf 7896026202248525037592) (lf 12416524425) (lf 12416524425)) (node (lf 1035945575865450695) (lf 8043744286519220420662) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827025) (lf 1157562559160598638) (lf 1827025) (lf 1827025))) (node (node (lf 918828891648401546) (lf 3424597) (lf 9076870031144286797860) (lf 918828891648401546)) (node (lf 7010555477762724118670) (lf 9371729701549977747484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967755) (lf 9372063002007264231514) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 8781415865796572561416) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371463) (lf 7379400270195359711248) (lf 9224471024023693590598) (lf 47830836371463)) (node (lf 12819292327) (lf 9297996769550045495326) (lf 12819292327) (lf 12819292327)) (node (lf 1777877) (lf 909805195020738574) (lf 1777877) (lf 1777877)) (node (lf 140204444672231) (lf 7748524300655548481548) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 122606218043535) (lf 5829873772398985314328) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341815) (lf 9372026945722454507560) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 765703206922960934) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099197104318) (lf 7748542316153569624078) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110512261111943) (lf 3244331) (lf 1107978974740693018) (lf 110512261111943)) (node (lf 1053944579064430763) (lf 9371846792941266337816) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1777865) (lf 8043735281518988918842) (lf 1777865) (lf 1777865)) (node (lf 958501) (lf 9076428662987640897544) (lf 958501) (lf 958501))) (node (node (lf 113809185431687) (lf 3342703) (lf 8781559997477323096102) (lf 113809185431687)) (node (lf 11879702697) (lf 9371873816738053865500) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 1157515273314795528) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8855513644349823500462) (lf 9224443968341068857352) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386017198214) (lf 9297870661063897497616) (lf 9224471046013926146158) (lf 963870386017198214)) (node (lf 3825541145) (lf 8043744273325080887326) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 738678859641421846) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 9076897039547911536652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351717) (lf 7600770210677578252312) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9372062976718496792620) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 891806195512819754) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 909809593067192342) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 872488965) (lf 3211535) (lf 7748398205363540017174) (lf 872488965)) (node (lf 96218610196615) (lf 9150341748868272947224) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548449) (lf 8855401021365870575662) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 1157559257941311558) (lf 6376087583) (lf 6376087583))) (node (node (lf 5033517067) (lf 3473729) (lf 1126035154961088538) (lf 5033517067)) (node (lf 12684992677) (lf 6420178592157042720796) (lf 12684992677) (lf 12684992677)) (node (lf 1053962173263995018) (lf 9372062994310682837068) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131956832010408) (lf 747672307484540936) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 82209907429036952849072136) (lf 3195259) (lf 7748542331546732412970) (lf 82209907429036952849072136)) (node (lf 1387172460931514421) (lf 7822176178857304195102) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027399313) (lf 738678858970333196) (lf 14027399313) (lf 14027399313)) (node (lf 1990867) (lf 891789696731136012) (lf 1990867) (lf 1990867))) (node (node (lf 85231410240267290920763402) (lf 9297942718657935556624) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107371) (lf 7379508369780556333096) (lf 12685107371) (lf 12685107371)) (node (lf 8120901717) (lf 111061479538714) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 6125057700878335901710) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 9002956946363166375958) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 9150368770466037219352) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 47834057990151) (lf 9371900851529957670964) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587295) (lf 1157555960211685458) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017453136196747268) (lf 3293515) (lf 7748524313849688014884) (lf 81000834017453136196747268)) (node (lf 97318524477583) (lf 6420241642551826022428) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679501) (lf 9371927890719907987540) (lf 1679501) (lf 1679501)) (node (lf 16980467917) (lf 9224110701968642834440) (lf 16980467917) (lf 16980467917))) (node (node (lf 14295670941) (lf 3506559) (lf 8781560015069509140550) (lf 14295670941)) (node (lf 65424767508503) (lf 9297942726354516951070) (lf 65424767508503) (lf 65424767508503)) (node (lf 133055538446547) (lf 1107974028415385612) (lf 133055538446547) (lf 133055538446547)) (node (lf 1117027414004367540) (lf 7748380185467472363532) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1302559) (lf 7896134284241535614992) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 7822320299542938452008) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 891802896977936420) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243729007) (lf 7453250295785603809294) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 40133852209157) (lf 3309861) (lf 891803990382395418) (lf 40133852209157)) (node (lf 10994520702001000833034) (lf 9371765728147973521432) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 1157562559563251828) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3318163) (lf 7453250308979743342630) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 7527109337371195686940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439695047) (lf 9372081032898448162936) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826438094895) (lf 7453376393276635529224) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84023517546404981246148614) (lf 9371648630159615164432) (lf 9224317903835385970762) (lf 84023517546404981246148614)) (node (lf 16577388711) (lf 7896107270340352737310) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 945844441963970574) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 7748542315054057996300) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581619609750) (lf 7379400274593406222360) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228309023) (lf 7600842279266732589100) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 909818394999078950) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 9002956941965119864846) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261243017) (lf 3375405) (lf 1071965570347876378) (lf 110512261243017)) (node (lf 1417261) (lf 8043708241229526974488) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9298140900131284402234) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892519) (lf 6124958618387998687240) (lf 1892519) (lf 1892519))) (node (node (lf 113811198697607) (lf 3457393) (lf 8781596026274342125606) (lf 113811198697607)) (node (lf 16174686381) (lf 9371909845535072895004) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 891801246032773128) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 6051171644292049518604) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 6862945479326081286160) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 9298140884738121613342) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 945844442500841494) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130745) (lf 6051207674188580175886) (lf 16712130745) (lf 16712130745))) (node (node (lf 2751766533) (lf 8855148807692109463576) (lf 2751766533) (lf 2751766533)) (node (lf 516157) (lf 7600878309163263246382) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 945849391041364010) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 6272631657866327261206) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1006706695) (lf 3375377) (lf 7453376400973216923670) (lf 1006706695)) (node (lf 127005875364007) (lf 7379472332187444281368) (lf 127005875364007) (lf 127005875364007)) (node (lf 2105529) (lf 8855419035764380090414) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 1157562556476244038) (lf 8523604047) (lf 8523604047))) (node (node (lf 11476787339) (lf 3162439) (lf 7748380198661611896868) (lf 11476787339)) (node (lf 26941189316623) (lf 7600770212876601507868) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 9150548944137946316878) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056427) (lf 945830694041632776) (lf 2056427) (lf 2056427))) (node (node (lf 97316510998665) (lf 3309947) (lf 9224281857446180896810) (lf 97316510998665)) (node (lf 16443187381) (lf 6420241643651337650206) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 765700456734605324) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 6125057699778824273932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 9150404794865009737744) (lf 1286173) (lf 1286173)) (node (lf 16845856939) (lf 7600878305864728363048) (lf 16845856939) (lf 16845856939)) (node (lf 8120901657) (lf 130852689133594) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 7748371179367729233934) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13355835527) (lf 3293467) (lf 9224443976037650251798) (lf 13355835527)) (node (lf 11342766245) (lf 7379508360984463310872) (lf 11342766245) (lf 11342766245)) (node (lf 1468220762355195910) (lf 9372080995515052818484) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778321) (lf 1157560358258262098) (lf 778321) (lf 778321))) (node (node (lf 112710479093899) (lf 3490125) (lf 9224263839749136498724) (lf 112710479093899)) (node (lf 96218744414351) (lf 9297933718055750565916) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104534087) (lf 8855419057754612645974) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980517037) (lf 7748380183268449107976) (lf 16980517037) (lf 16980517037))) (node (node (lf 14228553884) (lf 6346364587667236257808) (lf 8781596043866528170054) (lf 14228553884)) (node (lf 65424633159703) (lf 7600878300367170224158) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287651155091538) (lf 738678859104550926) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 69827109511255) (lf 7305676342096147333132) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431771) (lf 9371900831738748370960) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 9298059825442386935848) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 909817293339967524) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634616894) (lf 9076563774274997141518) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40134926016521) (lf 3260711) (lf 1098969576328445978) (lf 40134926016521)) (node (lf 102816082665643) (lf 8043618169236979400728) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 9372062982216054931510) (lf 14027399367) (lf 14027399367)) (node (lf 1777825) (lf 630578716367486984) (lf 1777825) (lf 1777825))) (node (node (lf 43432789794827) (lf 3473761) (lf 9076563787469136674854) (lf 43432789794827)) (node (lf 7583703087) (lf 8855274910680699322396) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 141303216980001) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191861423) (lf 7748542312855034740744) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118208171548823) (lf 6641539514444890226704) (lf 9224471026222716846154) (lf 118208171548823)) (node (lf 135801968320663) (lf 7896125284738862252062) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 1098966829294845966) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968232630) (lf 9224281840953506480140) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270367) (lf 6198817661073102192664) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 8043618180232095678508) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051466) (lf 1071947981584711718) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105597) (lf 9076870019049658892302) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900812294652502150) (lf 3506477) (lf 945866977925742618) (lf 900812294652502150)) (node (lf 11068316686594672508940) (lf 7896161310237346398232) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1486237360290619402) (lf 9298276008120105762874) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577781959) (lf 7748272096877392019464) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842271574581174410) (lf 3211639) (lf 9003083055948826001446) (lf 7600842271574581174410)) (node (lf 8855234388183685070992) (lf 9371927859933582409756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448841) (lf 945844441561317384) (lf 5436448841) (lf 5436448841)) (node (lf 1974511) (lf 7453124193896525578252) (lf 1974511) (lf 1974511))) (node (node (lf 7969822190145161576584) (lf 6420241635954756255760) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 9372080983420424912926) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1098966829831716886) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979483) (lf 8781325797102559870990) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 98967590600869) (lf 6346436649659320827928) (lf 98967590600869) (lf 98967590600869)) (node (lf 499761) (lf 8043618181331607306286) (lf 499761) (lf 499761)) (node (lf 16980353243) (lf 1098971778372239402) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 8781388851895389683734) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 7453232285785140805654) (lf 155653)) (node (lf 30239724216359) (lf 7379454317788934766616) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564861) (lf 9371864819434403758126) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 909835987185123398) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885787659) (lf 3424567) (lf 1098993765584617498) (lf 2885787659)) (node (lf 95119232770189) (lf 9298140881439586730008) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221707) (lf 9372081006510169096264) (lf 120410282221707) (lf 120410282221707)) (node (lf 15503794345) (lf 6124994647185017716744) (lf 15503794345) (lf 15503794345))) (node (node (lf 26939175854093) (lf 3408249) (lf 9224480013630762303526) (lf 26939175854093)) (node (lf 12483739828) (lf 6420223629252828135454) (lf 12483739828) (lf 12483739828)) (node (lf 7583965201) (lf 1125988426656464904) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 6272568601973985820684) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029725442067) (lf 7379481334988652527632) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 6641611585233067819048) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 141298250317850) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936633724986) (lf 747675606019424270) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 2617368583) (lf 3211543) (lf 9224263832052555104278) (lf 2617368583)) (node (lf 1035923583082487942) (lf 6862972505321892069400) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295867593) (lf 9298276001523035996206) (lf 14295867593) (lf 14295867593)) (node (lf 17114587355) (lf 1098989370558283850) (lf 17114587355) (lf 17114587355))) (node (node (lf 15944059559947) (lf 3342663) (lf 7305676355290286866468) (lf 15944059559947)) (node (lf 61026049810447) (lf 9297870667660967264284) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738507) (lf 9298140911126400680014) (lf 14832738507) (lf 14832738507)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 9003083058147849257002) (lf 7674638256168252833928)) (node (lf 2007221) (lf 7379481342685233922078) (lf 2007221) (lf 2007221)) (node (lf 1522266157846519826) (lf 1157536164304470028) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905641320661) (lf 8781388846397831544844) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164982626875817996) (lf 9297996761853464100880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4094124061) (lf 9371765736944066543656) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 141303753916442) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 7453232281387094294542) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3490077) (lf 891802890870751258) (lf 1122313)) (node (lf 12416524453) (lf 7527091320773662916632) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497927) (lf 9150512902146787754038) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194915959185433296928) (lf 1157559260625666158) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552966797) (lf 3293523) (lf 8781596025174830497828) (lf 112711552966797)) (node (lf 131404458746023) (lf 7895990175650529263644) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 9298239996915272777818) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957100478636) (lf 7305676339897124077576) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 47830836387863) (lf 6198808649475800924176) (lf 9076870049835984470086) (lf 47830836387863)) (node (lf 16577405111) (lf 8043618172535514284062) (lf 16577405111) (lf 16577405111)) (node (lf 1745107) (lf 1157518572252381198) (lf 1745107) (lf 1745107)) (node (lf 1684415537855774774) (lf 9076563773175485513740) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664369572614550798350) (lf 9372026932528314974224) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 7896161319033439420456) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 1107975679092113444) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204310388959) (lf 9002902898769591320590) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 110510650499207) (lf 3457321) (lf 945849385739436058) (lf 110510650499207)) (node (lf 129205167055019) (lf 8043681219631762702360) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 8043708259921224646714) (lf 13490512009) (lf 13490512009)) (node (lf 1990887) (lf 7748263089678137262088) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723245044522893318) (lf 3244399) (lf 9002902911963730853926) (lf 81605370723245044522893318)) (node (lf 7583703081) (lf 8043699236229295472668) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 1157503178686709768) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 8781596009781667708936) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 819742003801809030) (lf 8043492064049366286352) (lf 9076897078030818508882) (lf 819742003801809030)) (node (lf 8120639543) (lf 9150512888952648220702) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 1157562552718147598) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393785) (lf 9003083041655174840332) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319069) (lf 6862900447727854010392) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 8855419034664868462636) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 1157560355305472038) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 747680004065935382) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1161938600137375748) (lf 3244301) (lf 9224119716864478986262) (lf 1161938600137375748)) (node (lf 1324087979945549830) (lf 7895963151853741735960) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 2105535) (lf 9298086850338686091310) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 1071965573770756166) (lf 6376087639) (lf 6376087639))) (node (node (lf 5033287691) (lf 3375425) (lf 1108016358136594458) (lf 5033287691)) (node (lf 11879686309) (lf 9372080980121890029592) (lf 11879686309) (lf 11879686309)) (node (lf 1053962173398221003) (lf 8855419052257054507084) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16711753897) (lf 8781325793804024987656) (lf 16711753897) (lf 16711753897))) (node (node (lf 44531361882121) (lf 3506553) (lf 9002902914162754109482) (lf 44531361882121)) (node (lf 16241868982) (lf 7379454321087469649950) (lf 16241868982) (lf 16241868982)) (node (lf 16174948557) (lf 1157507577001721868) (lf 16174948557) (lf 16174948557)) (node (lf 2023667) (lf 738667307118837772) (lf 2023667) (lf 2023667))) (node (node (lf 50029859659795) (lf 8043564121643404345360) (lf 50029859659795) (lf 50029859659795)) (node (lf 67623924883483) (lf 7895990182247599030312) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 141298653020186) (lf 5973401673) (lf 5973401673)) (node (lf 139105067032763) (lf 945833992576516110) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 9076707893861119770646) (lf 4765048839)) (node (lf 22542605918217) (lf 7822203197156533583896) (lf 22542605918217) (lf 22542605918217)) (node (lf 1736908) (lf 8043618184630142189620) (lf 1736908) (lf 1736908)) (node (lf 14967038111) (lf 1126010968322555978) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 3195211) (lf 9076563786369625047076) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 6862945485923151052828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 9372062995410194464846) (lf 13758980237) (lf 13758980237)) (node (lf 16980517099) (lf 7748371176069194350600) (lf 16980517099) (lf 16980517099))) (node (node (lf 12147990681) (lf 3383707) (lf 9224471008630530801706) (lf 12147990681)) (node (lf 1499191) (lf 8043564129339985739806) (lf 1499191) (lf 1499191)) (node (lf 119861130461395) (lf 1157555955514064908) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664330421) (lf 6272640659568023879692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 7600977371862391160848) (lf 12684861581) (lf 12684861581)) (node (lf 8389107765) (lf 8043618178033072422952) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 765702107411333156) (lf 14564270233) (lf 14564270233)) (node (lf 16980598973) (lf 9076545759876487626766) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13745036271621) (lf 3473695) (lf 1107975676205760538) (lf 13745036271621)) (node (lf 6789194545579406164104) (lf 8043600154838469885976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035941177416278150) (lf 8855401025763917086774) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105567) (lf 1108019659557224564) (lf 2105567) (lf 2105567))) (node (node (lf 918828892453707914) (lf 3473749) (lf 9224443983734231646244) (lf 918828892453707914)) (node (lf 8781505959783715651750) (lf 8043591149838238384156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 9372081016405773746266) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 9002776794681489833992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 7600761199080276983824) (lf 8781596046065551425610) (lf 47832447049751)) (node (lf 12819292311) (lf 9371783745845017919518) (lf 12819292311) (lf 12819292311)) (node (lf 16443482325) (lf 909815644944941070) (lf 16443482325) (lf 16443482325)) (node (lf 140204444672183) (lf 8781541968785162420236) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122608365592727) (lf 6198808653873847435288) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 1157518573862993958) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881518900173848766) (lf 9002920913168100835342) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92919001391241) (lf 3260715) (lf 1125993373518610458) (lf 92919001391241)) (node (lf 1053937981860438154) (lf 7600977376260437671960) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646729) (lf 8043744288718243676218) (lf 1646729) (lf 1646729)) (node (lf 1958119) (lf 5534662808028219293704) (lf 1958119) (lf 1958119))) (node (node (lf 96217938911371) (lf 3375473) (lf 9002920926362240368678) (lf 96217938911371)) (node (lf 11879702673) (lf 8043735265026314502172) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 747686057956655112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762365821102) (lf 9224470989938833129480) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 963870386419851398) (lf 9371657637358869921808) (lf 9224480056511715786868) (lf 963870386419851398)) (node (lf 8120639529) (lf 9371909846634584522782) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 1157516373765963798) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070710259286072) (lf 9224470992137856385036) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 29140078370853) (lf 7822131139562495524888) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1157533967294447658) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 945838390623027222) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 2483101701) (lf 3244303) (lf 8781415873493153955862) (lf 2483101701)) (node (lf 100616656707719) (lf 9297915701458217795608) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105533) (lf 9150548926545760272430) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 1107994370789785670) (lf 6376054863) (lf 6376054863))) (node (node (lf 9597722763) (lf 3506497) (lf 6272640672762163413028) (lf 9597722763)) (node (lf 11611185293) (lf 6862900449926877265948) (lf 11611185293) (lf 11611185293)) (node (lf 1053962173398212746) (lf 9372081008709192351820) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136354878521512) (lf 765686706262458376) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 8781559999676346351658) (lf 82209907429036952849055752)) (node (lf 11363716799950966136868) (lf 7895963155152276619294) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 1157515273583230988) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 909804095509053452) (lf 2007157) (lf 2007157))) (node (node (lf 85232590831888008332066826) (lf 9371729694952907980816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16845873339) (lf 7600869298665473605672) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 141300800765978) (lf 5973385241) (lf 5973385241)) (node (lf 138004481663163) (lf 6272631653468280750094) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 13355786375) (lf 3195163) (lf 9224317875248083648534) (lf 13355786375)) (node (lf 10920724719606218129416) (lf 9297942723055982067736) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1468220762757857351) (lf 9371909858729212428340) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9371950412022486253726) (lf 1098993768604794962) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 95117487743115) (lf 3342667) (lf 8781541981979301953572) (lf 95117487743115)) (node (lf 131403519221927) (lf 6862963500321660567580) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 16980467885) (lf 6272640657369000624136) (lf 16980467885) (lf 16980467885))) (node (node (lf 12080873624) (lf 5756068777307456864272) (lf 9002920943954426413126) (lf 12080873624)) (node (lf 34638307581975) (lf 9371729702649489375262) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1125988426924900364) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 9002758782482003574796) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044242358287) (lf 8043708236831480463376) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 7896107275837910876200) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 891802894830452772) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243728991) (lf 7748398200965493506062) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 40134925950981) (lf 3162407) (lf 909818389160312858) (lf 40134925950981)) (node (lf 1342097980676988938) (lf 7379535382582227583000) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1477229061658452038) (lf 9298140897932261146678) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1810593) (lf 1126035157578367094) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3375457) (lf 7748398214159633039398) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 7600896313666168111132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 10805583898) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648379043718479918) (lf 7748524298456525225992) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 84023517546408279781031942) (lf 6198817656675055681552) (lf 9003083075740035301450) (lf 84023517546408279781031942)) (node (lf 16577388695) (lf 9150485867354883948574) (lf 16577388695) (lf 16577388695)) (node (lf 48934106587207) (lf 1157540562485264398) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 8781559983183671934988) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609742) (lf 7600761203478323494936) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 1157536166049300518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 9076743918260092289038) (lf 1056889) (lf 1056889)))) (node (node (node (lf 756688309946753158) (lf 3391789) (lf 1098987168514752538) (lf 756688309946753158)) (node (lf 24741897609229) (lf 9150512885654113337368) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486237360290627659) (lf 9371927876426256826426) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577847527) (lf 6272532570977943535624) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 9002956955159259398182) (lf 6420178585566483398790)) (node (lf 11879653521) (lf 8855419025868775440412) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 1157533965012746248) (lf 5436465225) (lf 5436465225)) (node (lf 1657395039200723024) (lf 6124958620587021942796) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10330573028833030774792) (lf 8043537100045640073232) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416639129) (lf 9371927861033094037534) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 945838393777602582) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114393) (lf 6124994650483552600078) (lf 16712114393) (lf 16712114393))) (node (node (lf 3020201989) (lf 9150296712871999160344) (lf 3020201989) (lf 3020201989)) (node (lf 516153) (lf 7896026214343152943150) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 1157540564364312618) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1543577607) (lf 3408145) (lf 7748524306153106620438) (lf 1543577607)) (node (lf 127005338427527) (lf 7600833261072361553944) (lf 127005338427527) (lf 127005338427527)) (node (lf 1450145) (lf 9298140893534214635566) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 945866983227408458) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624270987) (lf 3211591) (lf 8781397866791225835556) (lf 13624270987)) (node (lf 34637770743847) (lf 7895918118056491204636) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458444) (lf 9298122896727891165262) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925323) (lf 1071931485487054856) (lf 1925323) (lf 1925323))) (node (node (lf 6493974569610265067656) (lf 3342715) (lf 8781596028473365381162) (lf 6493974569610265067656)) (node (lf 1548469) (lf 6862963501421172195358) (lf 1548469) (lf 1548469)) (node (lf 1522266157846528083) (lf 1157518572118163468) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528305913909) (lf 6272631652368769122316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537051025421) (lf 9371765723749927010320) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004373065261226) (lf 7822239234749645635624) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384981) (lf 141303216979994) (lf 14564384981) (lf 14564384981)) (node (lf 9372076526007534436538) (lf 8781388847497343172622) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 9076897045045469675542) (lf 11208417415)) (node (lf 11879653543) (lf 7600869289869380583448) (lf 11879653543) (lf 11879653543)) (node (lf 1468220762757849094) (lf 8043618185729653817398) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 761945) (lf 1126015366369067090) (lf 761945) (lf 761945))) (node (node (lf 112711552835723) (lf 3359055) (lf 7748542328248197529636) (lf 112711552835723)) (node (lf 131403384971431) (lf 9371720694350722990108) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 9371927891819419615318) (lf 61028197556295) (lf 61028197556295)) (node (lf 16174915757) (lf 8781397851398063046664) (lf 16174915757) (lf 16174915757))) (node (node (lf 116560313417880) (lf 6420151563962208682000) (lf 9002956972751445442630) (lf 116560313417880)) (node (lf 11437512784544570728486) (lf 7896026205547059920926) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1531287651155116117) (lf 1157515273717448718) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 69827109511223) (lf 7453250294686092181516) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696838159) (lf 8043744265628499492880) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 7822347321140702724136) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1157536165915082788) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186097745982) (lf 9224137726864941989902) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 1107976775717404698) (lf 40134926082057)) (node (lf 96218878664843) (lf 9297996766251510611992) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564270279) (lf 9372080996614564446262) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 6124949611188743929864) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3490145) (lf 9224137740059081523238) (lf 43433863667727)) (node (lf 3288703017) (lf 9150422815860589019164) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 134151224172660) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 8781559980984648679432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834823) (lf 6715326490739862650896) (lf 9224480033421971603530) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 8043699237328807100446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 1157559254183215118) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 8781596011980690964492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270365) (lf 6346391613663047041048) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 7527172396562072010796) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867820241098) (lf 1157555957258895398) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105593) (lf 9224443971639603740686) (lf 2105593) (lf 2105593)))) (node (node (node (lf 900812294652559497) (lf 3359023) (lf 1071967769371164698) (lf 900812294652559497)) (node (lf 11068316686594672459788) (lf 9371900836136794882072) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410416455883) (lf 9372062984415078187066) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 8781289765007005958152) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581174406) (lf 3252619) (lf 9076870032243798425638) (lf 7600842271574581174406)) (node (lf 12550856885) (lf 9372026939125384740892) (lf 12550856885) (lf 12550856885)) (node (lf 7583965261) (lf 1071945231127920648) (lf 7583965261) (lf 7583965261)) (node (lf 1974481) (lf 7748272099076415275020) (lf 1974481) (lf 1974481))) (node (node (lf 17044376608787) (lf 7379472327789397770256) (lf 17044376608787) (lf 17044376608787)) (node (lf 16711622837) (lf 6420241649148895789096) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 1157559254720086038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979451) (lf 9002686725987477143566) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 11544101029) (lf 6420223625954293252120) (lf 11544101029) (lf 11544101029)) (node (lf 1056829) (lf 8855274920576303972398) (lf 1056829) (lf 1056829)) (node (lf 14832853149) (lf 1157559256062263338) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 7748380190965030502422) (lf 90119)) (node (lf 10846928735012546469894) (lf 7527028270378879615000) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1564857) (lf 7896134300734210031662) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 1157536168196784198) (lf 14832738461) (lf 14832738461))) (node (node (lf 5033271307) (lf 3522871) (lf 1108000964973576218) (lf 5033271307)) (node (lf 11611234469) (lf 9371927857734559154200) (lf 11611234469) (lf 11611234469)) (node (lf 129207314800843) (lf 8043708269816829296716) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081609) (lf 6272568599774962565128) (lf 16712081609) (lf 16712081609))) (node (node (lf 44531361898509) (lf 3424633) (lf 7453376411968333201450) (lf 44531361898509)) (node (lf 133053390700724) (lf 6641584558137745408030) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448525) (lf 725157614727577612) (lf 14027448525) (lf 14027448525)) (node (lf 2007283) (lf 7453160222693544607756) (lf 2007283) (lf 2007283))) (node (node (lf 50029725442059) (lf 7527055287578597376016) (lf 50029725442059) (lf 50029725442059)) (node (lf 67624059232299) (lf 6715398561528040243240) (lf 67624059232299) (lf 67624059232299)) (node (lf 9076798001593970114710) (lf 91270269943834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140467) (lf 765690004797341710) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 4764852231) (lf 3227927) (lf 7748542320551616135190) (lf 4764852231)) (node (lf 1035927981128999046) (lf 7379481339386699038744) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14228750536) (lf 9372062977818008420398) (lf 14228750536) (lf 14228750536)) (node (lf 14967070879) (lf 1157559258209747018) (lf 14967070879) (lf 14967070879))) (node (node (lf 15944059559941) (lf 3375433) (lf 7453250307880231714852) (lf 15944059559941)) (node (lf 34637770711055) (lf 9371657643955939688476) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679563) (lf 9371927887421373104206) (lf 1679563) (lf 1679563)) (node (lf 16846250187) (lf 6272631650169745866760) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812127763) (lf 3473789) (lf 9076870034442821681194) (lf 1812127763)) (node (lf 12416622757) (lf 7527055295275178770462) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 945844441829752844) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 9002749775282748817420) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958042) (lf 9371783738148436525072) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 7379535391378320605224) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 137449758998554) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227422780) (lf 7748380186566983991310) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40133315338247) (lf 3359007) (lf 909817289648668698) (lf 40133315338247)) (node (lf 11342749833) (lf 7600878297068635340824) (lf 11342749833) (lf 11342749833)) (node (lf 118211393151111) (lf 9298086854736732602422) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827037) (lf 1108016361022341230) (lf 1827037) (lf 1827037))) (node (node (lf 774704907479523466) (lf 3342675) (lf 9076743930354720194596) (lf 774704907479523466)) (node (lf 131403384938639) (lf 8043564128240474112028) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 9372026973210245202010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554170245292) (lf 7453250292487068925960) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 47832447000599) (lf 6420169578360718196752) (lf 9224444002425929318470) (lf 47832447000599)) (node (lf 101717107859607) (lf 8855274911780210950174) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443416787) (lf 891801246435426318) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672243) (lf 9224137725765430362124) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86441664369572614550765582) (lf 9372062961325334003728) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091037) (lf 8043744278822639026216) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 1125990077601628196) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099734106334) (lf 9076689875064563744782) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92919001325703) (lf 3162411) (lf 1071950177184858138) (lf 92919001325703)) (node (lf 129204361715851) (lf 9150485864056349065240) (lf 129204361715851) (lf 129204361715851)) (node (lf 1712329) (lf 9298086856935755857978) (lf 1712329) (lf 1712329)) (node (lf 1990891) (lf 8781280757807751200776) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 3285391) (lf 9224263840848648126502) (lf 96216999387275)) (node (lf 7583703057) (lf 9371864809538799108124) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 88519813054472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 9002956938666584981512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 963857191877664902) (lf 8855148803294062952464) (lf 9224471030620763357266) (lf 963857191877664902)) (node (lf 3825639449) (lf 9371873817837565493278) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 88520752578582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 9076870017950147264524) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319065) (lf 7379409281792660979736) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 9298140892434703007788) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 1125991177113255974) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 765694402843852822) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 7305676347593705472022) (lf 1138823)) (node (lf 1324087980348203014) (lf 8043537104443686584344) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1548473) (lf 9371873826633658515502) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1157555959406379078) (lf 6376087631) (lf 6376087631))) (node (node (lf 2885902347) (lf 3408193) (lf 1108019656671526938) (lf 2885902347)) (node (lf 11879686285) (lf 6198817663272125448220) (lf 11879686285) (lf 11879686285)) (node (lf 981897982156300426) (lf 9371927886321861476428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355549855944) (lf 9002686722688942260232) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 44533509398537) (lf 3539321) (lf 9076689890457726533674) (lf 44533509398537)) (node (lf 1482805) (lf 7527028273677414498334) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 88520081489932) (lf 14027432081) (lf 14027432081)) (node (lf 16846315731) (lf 747674506507796492) (lf 16846315731) (lf 16846315731))) (node (node (lf 50031738740763) (lf 8855220860888101011472) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751533025091626) (lf 9150368779262130241576) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901719) (lf 108862456250394) (lf 8120901719) (lf 8120901719)) (node (lf 140204578857179) (lf 1071934784021938190) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 9224281846451064619030) (lf 9597689991)) (node (lf 31338833174537) (lf 7895990173451506008088) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9371864822732938641460) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1157562556744679498) (lf 17114587343) (lf 17114587343))) (node (node (lf 42334217805837) (lf 3244363) (lf 9224137738959569895460) (lf 42334217805837)) (node (lf 97318524510375) (lf 7379454319987958022172) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712333) (lf 9372081009808703979598) (lf 1712333) (lf 1712333)) (node (lf 16175161549) (lf 8781388844198808289288) (lf 16175161549) (lf 16175161549))) (node (node (lf 14295474329) (lf 3408255) (lf 9224480015829785559082) (lf 14295474329)) (node (lf 31339772698647) (lf 8855220868584682405918) (lf 31339772698647) (lf 31339772698647)) (node (lf 133055269994707) (lf 1098966829160628236) (lf 133055269994707) (lf 133055269994707)) (node (lf 1135043461982863572) (lf 7305658327697637818380) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14832345229) (lf 7896125277042280857616) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 7527172394363048755240) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 1157518573728776228) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 9224119712466432475150) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 22541129293829) (lf 3490079) (lf 1125990074983677978) (lf 22541129293829)) (node (lf 1400875) (lf 9150404799263056248856) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789254) (lf 9150548930943806783542) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1826977) (lf 1157560360539963508) (lf 1826977) (lf 1826977))) (node (node (lf 918828892453732493) (lf 3424599) (lf 9224480012531250675748) (lf 918828892453732493)) (node (lf 8781442908838841073806) (lf 7896026204447548293148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 9372063014101892137072) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 9076563770976462258184) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84022336846697872777953286) (lf 7895909104260166680592) (lf 9002956974950468698186) (lf 84022336846697872777953286)) (node (lf 16577454263) (lf 7527172388865490616350) (lf 16577454263) (lf 16577454263)) (node (lf 1810645) (lf 909805198712061966) (lf 1810645) (lf 1810645)) (node (lf 140204310421719) (lf 9002902897670079692812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 855771900802154638) (lf 6420169582758764707864) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341883) (lf 6862972516317008347180) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 891803996489564198) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105473) (lf 9076707889463073259534) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110511187435657) (lf 3309867) (lf 909835981346619418) (lf 110511187435657)) (node (lf 1053944578930204810) (lf 7822347312344609701912) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14564270217) (lf 8855419042361449857082) (lf 14564270217) (lf 14564270217)) (node (lf 2023655) (lf 639585915622244360) (lf 2023655) (lf 2023655))) (node (node (lf 113810124955787) (lf 3408241) (lf 9076707902657212792870) (lf 113810124955787)) (node (lf 11879686313) (lf 9371900838335818137628) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 1157516372826439688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 9224479997138087886856) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 6346436645261274316816) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 8855419026968287068190) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 1157533965952270358) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710125068344) (lf 9224479999337111142412) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 24741763391493) (lf 7895918115857467949080) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325151) (lf 7600869301964008489006) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 909820594022334506) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1098960780235325462) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 2483134469) (lf 3293455) (lf 9002776802378071228438) (lf 2483134469)) (node (lf 127004935774343) (lf 9371702677753190219800) (lf 127004935774343) (lf 127004935774343)) (node (lf 1515697) (lf 9298122879135705120814) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1157560357452955718) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476770955) (lf 3522881) (lf 7305658340891777351716) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 7379409283991684235292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 8043744299713359953998) (lf 1679437) (lf 1679437)) (node (lf 136355549610152) (lf 891787497707880456) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 79724190736521) (lf 3244411) (lf 9002920928561263624234) (lf 79724190736521)) (node (lf 12416622757) (lf 8043537107742221467678) (lf 12416622757) (lf 12416622757)) (node (lf 8855378520966094717072) (lf 747686058225090572) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 945832893064888332) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590957988797898440714) (lf 9371756716550672252944) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325099) (lf 7896017203845363302440) (lf 12819325099) (lf 12819325099)) (node (lf 8120901705) (lf 115459526115354) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134042) (lf 7305649321597894688782) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 10134610055) (lf 3244315) (lf 9003083047152732979222) (lf 10134610055)) (node (lf 101716168335525) (lf 9371729699350954491928) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027664488512367419398) (lf 9371927873127721943092) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778333) (lf 1157559258746617938) (lf 778333) (lf 778333))) (node (node (lf 112709673787531) (lf 3391821) (lf 9002902910864219226148) (lf 112709673787531)) (node (lf 131403519221903) (lf 7379472334386467536924) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139655) (lf 9372062998708729348180) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772262573) (lf 7305658325498614562824) (lf 15772262573) (lf 15772262573))) (node (node (lf 14228357272) (lf 5829855753602429288464) (lf 9076707920249398837318) (lf 14228357272)) (node (lf 65425170161703) (lf 7379508364282998194206) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531274456747122770) (lf 88520215707662) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1135043461982617780) (lf 9076545758776975998988) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870935) (lf 9150512881256066826256) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 8043681228427855724584) (lf 12685107373) (lf 12685107373)) (node (lf 51133398212635) (lf 1157533966891794468) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243663455) (lf 8781415869095107444750) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 945847186716147738) (lf 22541666230281)) (node (lf 1342104577746755594) (lf 7600896311467144855576) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12101460473106039095304) (lf 9371927874227233570870) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777873) (lf 1157562559697469558) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3408225) (lf 8781415882289246978086) (lf 43433863553039)) (node (lf 3288719401) (lf 7896044218846057807900) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 141300532297761) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648386740299874350) (lf 8781541966586139164680) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 87421443301511) (lf 6346391609265000529936) (lf 9076870052035007725642) (lf 87421443301511)) (node (lf 105015642742935) (lf 9298059819944828796958) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 1071945231530573838) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372063017957968363734) (lf 9002920912068589207564) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140627843072142) (lf 7895909108658213191704) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867210) (lf 945847192018108454) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056881) (lf 9224317870850037137422) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900803498022609030) (lf 3440941) (lf 1107994367903711258) (lf 900803498022609030)) (node (lf 33538124898317) (lf 9298086838244058185752) (lf 33538124898317) (lf 33538124898317)) (node (lf 1486230763086635018) (lf 9298239979323086733370) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040911047) (lf 7305550239107557474312) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600770206283894702214) (lf 3506545) (lf 9076743931454231822374) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 9150566931048665137180) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 909815644542287880) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323012656) (lf 6272532573176966791180) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10268893321) (lf 9150341744470226436112) (lf 10268893321) (lf 10268893321)) (node (lf 16711622839) (lf 9372026940224896368670) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 1157540563022135318) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812229816) (lf 7305586271203111387150) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10773132750418941878276) (lf 9297870665461944008728) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 516145) (lf 9150404811357684154414) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 1071950180607967274) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 7453223278585886048278) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2617319431) (lf 3440913) (lf 8781541974282720559126) (lf 2617319431)) (node (lf 127005875298439) (lf 7895981166252251250712) (lf 127005875298439) (lf 127005875298439)) (node (lf 2105521) (lf 9371927869829187059758) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1157540566511796298) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624500363) (lf 3227975) (lf 9002758795676143108132) (lf 13624500363)) (node (lf 25841409253391) (lf 8043492070646436053020) (lf 25841409253391) (lf 25841409253391)) (node (lf 1495245659191222284) (lf 9371909873022863589454) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1925291) (lf 1098953083653931016) (lf 1925291) (lf 1925291))) (node (node (lf 7674566190327676371080) (lf 3375485) (lf 9002956957358282653738) (lf 7674566190327676371080)) (node (lf 16443220149) (lf 7379472335485979164702) (lf 16443220149) (lf 16443220149)) (node (lf 12470404365078758055954) (lf 891801246301208588) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8389566549) (lf 7305649320498383061004) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069837) (lf 7600896307069098344464) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 134151224066074) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 9076536752677232869390) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 9224470997635414523926) (lf 13355901063)) (node (lf 12416524455) (lf 7896017195049270280216) (lf 12416524455) (lf 12416524455)) (node (lf 118211393167559) (lf 9371846809433940754486) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 1157562557281550418) (lf 761937) (lf 761937))) (node (node (lf 95118293082253) (lf 3195219) (lf 8781559996377811468324) (lf 95118293082253)) (node (lf 105015105904783) (lf 6862972507520915324956) (lf 105015105904783) (lf 105015105904783)) (node (lf 43435743043599) (lf 9372026971011221946454) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980222125) (lf 9002758780282980319240) (lf 16980222125) (lf 16980222125))) (node (node (lf 1237015) (lf 6862873421732043227152) (lf 9076743949046417866822) (lf 1237015)) (node (lf 11437512784544570728470) (lf 9150404802561591132190) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564368595) (lf 747686058359308302) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 7748398199865981878284) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882882575) (lf 9371909838938003128336) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058205) (lf 7896134297435675148328) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 945846092506480676) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711701987074490430) (lf 7453376396575170412558) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 1125991174495322138) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 7600959361861928157208) (lf 102815948431499) (lf 102815948431499)) (node (lf 1646791) (lf 8043681238323460374586) (lf 1646791) (lf 1646791)) (node (lf 1712289) (lf 6272523563778688778248) (lf 1712289) (lf 1712289))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 7453376409769309945894) (lf 81604190059559036492267526)) (node (lf 3288702993) (lf 9297996768450533867548) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 725156514947497992) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407411798191) (lf 9002920909869565952008) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 118207768879239) (lf 6862900443329807499280) (lf 9003083080138081812562) (lf 118207768879239)) (node (lf 1515577) (lf 7896134291938117009438) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 1107974028549603342) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957162926262) (lf 9002956940865608237068) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270361) (lf 6420178589958019465240) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 8043708252224643252268) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868874) (lf 1098969579348983846) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105585) (lf 9076897040647423164430) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1138699) (lf 3457327) (lf 1098989367538040858) (lf 1138699)) (node (lf 97318390292645) (lf 8043744270026546003992) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 9372080998813587701818) (lf 129206509478091) (lf 129206509478091)) (node (lf 15503777959) (lf 9002650693891923230728) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574514024582) (lf 3277175) (lf 9224443984833743274022) (lf 7600842271574514024582)) (node (lf 16308953269) (lf 9372062967922403770396) (lf 16308953269) (lf 16308953269)) (node (lf 5436448785) (lf 1157559253780561928) (lf 5436448785) (lf 5436448785)) (node (lf 1974449) (lf 8781289767206029213708) (lf 1974449) (lf 1974449))) (node (node (lf 17044376608779) (lf 7600833256674315042832) (lf 17044376608779) (lf 17044376608779)) (node (lf 12416524441) (lf 7379472340983537303592) (lf 12416524441) (lf 12416524441)) (node (lf 8191327264458147414166) (lf 1157560354231730198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727731871803) (lf 9076473702282449567758) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12080971941) (lf 6641584554839210524696) (lf 12080971941) (lf 12080971941)) (node (lf 466993) (lf 9297996778346138517550) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 1107978977626996778) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 9224110709665224228886) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd60da8335009e000c0009254866b01340278013002a12d406b8207065a1efc19a809f1e8e156c78e4829809e013491b8013002a001400180010552082c103885910b60cb43f487ed102a20a40728151096a130c2a987bf066a003c04f8f4524ae3cea19ac38f06691efe7ad8f210ab71c4493d438f8d56125219acf471e7a1a9c24a432f809e01340da92370c82066c08481e10202034492e829905520a9c06b9245225e0e3c00980050006000491f847b074a22b445887e50fda209448c8151029e0cbc19a924f10021e0c49587d10c2e1efa1c7c04d03c2000c1c7847a8aaf156c2ab8644871f004c0028003000222b445887e50fda209441c838ea25f013c02692370b62170c2e3926b012e49c4027804d246e014400a8005000244bc388927924b2499445087ed1052053c196927b86420c2293cd24121514966933842d24b215148845271812e49c293bc6750cd149c624b8015000a000c000912f0e2211dc45687e5104a05440a78553065a14cc1848321215149ae027804d246e080c09f8101002a0114063927124d549d644e92738fca22b423b5271850a498c86490cf24df1c2c008926d0085498e3549262a4db15bc299526b827e0114897926724b249a60218010a25f448c92d912ea4cf1c4433486a124824472922c19b002a4912932c00108710e3e0cc814f074a0e3c19a892d111148de0028001067648da931c39b04e149863508668a4bb013c0da800300024954027804d036a081c19d86410336040400a8005000212d492284c1097e082c42d87ed105205442a9925f001e025c25980cf24ba4964228525f8966032292ec2952149496e3859240a4b319dc33d9126a4af19ec228525581ca491e40a87e910b2082a922d245018e03241449246a48b025c04c92450642429a929c7d10c361efa91dd23b033149463e887be866b20f44468334a49f1f4c2fa84030356223c926c923107d492e3eb86f72493100c47988f51125489e1d7827910ea21e43fb87fb111e210c19ad2270669491e14a84ad214d491604b8099214e490e14a8200a4831514298523f800a000c0cc88390fda22c423d4917924623ba468c8c111fa245a2e4c4b3019d15662af85590b921914468892d11a948f622f844aa47746fc41a5239812e0a140635237829e20a43f6885b04190cd6197833508053dae383870d1ed548d63868668a46724b445e5231860a0c3438687110642433a917d1af23711906320804f053e000c000922b04a9190608481e1002600541d78641245b06ac42187fb10f209f2915d1bf10d119060da804d009e0a7c103832f066a0ebc00a801303c204243208403111e1fdc43a827ca453220444187f70ff2223c4208403244f19040d54207800a0004103814f244b216c911c8e7105132a63ef87db0fb232bc3678ca8a4430a841548d44a43f17148fa52198cba108420f80c3024121ae43586a10e2248643345203a40610e290ec8d31145486e23d91af04b14866336886aa42f022c14f8258a42b00bc07b52138cb219342a2852f026e05dc2c251cd864247323fac7f510e1484643787f1801a1fbe3f887eea41f11ec8d79192a33f467c21c520d8fea217a905c85f087a48263fa88a4a40f24544095205805a1f7c3ee868f0d22114c11584390416480e45188d310b94806336868ea3ff14d42165185a30a10e28fec89d0fca22b423d51fb8a4a47e68f9843ca3ef19b433451f58aba10f48ba91f3913a47c648a88be915f23f4457486b8fb61f6434d886b0e221e5a8f7c45f089d21ae329864d10d6175c34d91d6a3db1c4433451eb895210b28efc7df0fb6477a8f4c66f1c9e15743388e12a3cf00c400851e591a623128f1c25b0d85478647388c2a3bf0a1c36151dd88be1a3a8edc02d041947661508254a3af1f7c3ed84a70d81475601282a9041d474e72484bd1c2d21ae34d870f0ba61f6c3ec8799073621aa8e8c01104be08028e7c67109cd214648888509017244440551cd8a8a04ea8e5c7dd0fb6151c39751c988f2471e00688af238b23f43f351bd80ca048a435c3850b621f7c3ed886b1bf236748de86c0822f045c01791c3812a03e28e0c321040146fe8be820aa37b388c04787df0fb6125c8dc88b30fe221bc8dbc257234f09cc36151818cde3922435c6690fbe1f6c36084970b620e142068203083e0b3443587e910b2227c8db85b1092e469c43787f1116646e433786711c560a843ef87dd0fb2381c0169181041608ac34b845308761cfc8ddc741184d46e60498478a36f0e1443587e9113e216432e864d1be219c42738ded005a12f421e843908a619bc6f6802d0fbe1f743ec8e010d2e08ac1068741236b1cfc656486b90d622bc8d38d8d1be2024423c5173812645ca8d9c095235146c68d6847aa35f21bc8d6c8d3116546ae048847aa35300ec0085181854246048d3c2a122ee09640498d94a34b12f48d1c47b234310f48cfd18f1159467601b8010a3370c943985199812a465e0178010a32b02540085193811e09628c8c86f04b1463e48a889ca31b23f4435518b805a46025f7c7dd0fb62fbc605871b1819462665386cf1941461e3ab83550afd4616229868ea30745dc8c0c20f22ff21a48bec91510ad45ee25e843ca2f31f7c3ec82bd0dd145de04782a104b145d60958524a2e712f423d5171805a083a8b7c67d0eb1) (ReplayFast.packedGroup 6 0x3dbc12990af1b5a36bc1cc831908451726067849708f1156e103801510262c9c04c90a72132430c2ad801510262c9c04c8db91b7a081c84c90a7043a066c0da813f009e04040688ba90c1e0d041a58385039e0c2c18e84230b923dbe17482ef16092ea60028003061a0e140cc88390fda21b412c4813843a06d402680050006000493d832d029e20943f2883503320e1410fc32106150876103819b027e0054022821f0b8608743888713219243e419081ff026a04ec11b828b8b5236ea10ec21f0b86087406b81890b62081c0cd81b50516003c7b780d7053201340808015000a000c0009279054a204c196814f104a1f9443488ad1751204e920909b102643127b7c1b50336081c2d88189043a035c10f85c3051604fc0268101000a000493d832d029e20943f28869115a3dba5d4cba908ee09cc24b80ce9edf000c7b780cf092e11da7b7c04504e602f421684290b4a2ea491b83411b763d8e19081349753000c12b48138cf208a2145c101002a031c0648273092e0a2c93c8003052311dc8d78256851704040648497009a0014001800124f60cb40a792731049087e10e8299040e066c09f8101002a011410f86650e22204c04c90f11c5a430c148828a90271c440648011102612a486148138e222ea4332881305fe446a5d4c4a921e1204e254828ba1e238b41118321046e0a2a10fc21d0312081c0da8015164e003c04c821f2382426485390c30ab70a9485f86a10ab319e4334429186423dba145c1350ab604ea10fc04d002a0014001800104e6087c196814f104a1f94434881304e6000c148828b04ae434c6f78df106821562593c19b0202497a409c257214d15661a58422843b066c09f8015008a15642e1821d0e221c4c71e8f63219108762ac85c3043a06242d88207036a04fc026804f01a2005400280030002204c196814f104a209c3f287e910d22054072847304b248dc93c91c1017a2c9c17e81f917512c9e18581ff24b2084459348138ab2170c10e800f031216c4103819b036a04fc026810101a20054186830924b2204c067849724f649e400280030002096492b8869096a130425f87e5104a05442a9853321364314859867908a1204e2d88051009a013c00a80450006000413980bd0642457423980e510261f94434825324f1457658789e9169e0de47a2c1e70b5a05ea6ddc1e702f5156610e8099001e062410381b5002a183c2ac86650e2243c4861822906420804182829107be0e72307c04d002a00140018001065a053c41287e510d2183c8e08259214d183e001827304a6434c6f790a71be20d041a582910516108a2acc21d0132003c2f48189040e06d4026810b03c20054002800300020c241909099214e36ec12c88690fca204c41280e502a212d430785530ab242c433f8450843f0c3418483b524f642648618dbd1b720e6418c842305d20bbc110421d8bd20624103819b036a04fc026804f021607840808015000a000c00080c7019209cc10e825310d21f94409882501ca05440a7832d0aa6183c2d880110952087c2e184bf1e8a1c4438990f9008245027a2c53306120c8484d80412165087e10f927b0e1a1c44389915d0ac2454a10fd0991b7601042ac90b0843b125c2d880d1002a12a40088f450cca489c2e19237043e087410b830d160a49660f183e1039d489e33290d3214e087c93d4f458b6200547a28667244e170c91b804124ae130425f92672221495e001800101ca11dc91dc813122a22b291bd24121a9489e33390d3214e0c84184911b842a07fa7a2cf450b8619a4388871322453dbe09d81350682156a7a2d1ed2235246e33e867b24d11f068f888568c8322bc460433591a6246a197cf3b113d081e197804f009a06d491b8641033604fc0098015008a0cd43e08f6f040e48ec15480d7013e489c7ac8f550cea3d1292ad17d1159493e8f98524a477011400a8013027e066c320804f009a06d491b832f0f820cd410180d11ede081c15480d7244e0044021923b1eb23d9c35592458cee19a291dc0130cf63d14918c6ab0cd1489e0028003000244be23d923f115a0e143f2830d104a0cb40a74207808a0054009813f033648dc1038f6f8e1a34cc7948f63864204ec09a81ff0b520dfc0bd4f459eaa1a943344207800a000c0008207065a0c341c2923a90530ecc92747c19a363d1478e870d06420c2409d8135068a156e2d4817a866b0cbc027804d036a48dc320813f002616c419a85c50b8e156c3e0809f1eb2496c7a947c1840603440098045000600043e0838f002212d402184d510520aa492a4f5b81ca216479dc8fd102920a67b3926f1eb91f067ac926f1ea5156e7a2925b1e7d0cd62d8832f009e01340da92370c82080c09f810903c203440098015008a0cd423885c30ab620a479d82a90f823dbc92d8f628f831c44354839b0f3a48c418583e906e20d743aa87c10a663d7279dd237027e004c00a8207065a489c91883970736098c12f8d35039e2c6a414c013009e013491b8203027e005402288290736498c9188299065a081a414cf6f24de3d8a2adcf45014249bc79f4335809e01340da923700260054414855b1e761c441cd8335013e0c2c1908f20866b004c027804d036a48dc4148f3b0ab60cd47a3c29924c53cee7b48f5b1ede1a8c3dfc70d24ed156e7a38f411e8a3cf438886a724ed)) (q (ReplayFast.packedGroup 6 0x110c3c485530e82085c346823b0a8a1d7c85c855f218d0c060da804d008a005400981e1021604240278051040e08740e789cb1e4e0efc0f289e713b604fc068813313da49744ee887708460bac2ad80d713d60c0443d89e90c0e49a40d8487b8bd621ea934c0bb002208f43c4c44300850c06022804d00a204fc02789db13960efc0f2842305d6156c17b89f3002a004c099925d13ba27b4002800300020e8c1d889e5032627dc41a86090fca20940a8814f0aa60c9419083010f5e14bc34d878d0f1227c44fc851b0d9e1d0486290c70cea1ba243bc7db0fba27dc4fa85ed07621c642c9853d04fa232c4848876a4bb4974897c0c508593c9e0da804d008a005400981e1021604240278051040e08740e789e113ce276c4e5912f073e0f0c1e381ad13ba27dc45d89e9084a27b410087231e4e1a3439b48bb8be221ee13e849f10f6237c45d512f83c2042402681b5040e011400a80130216013c028821d039e278489789cb03ca279c4ed813f08460bbc17b82eb13ba27cc2ad83a90fae035c4f59265245a06c42f086030c1227b44fb872304fa1ea443c88f5124d48b60f281af245949963eb83a90026005400280030002182c311862f0c5227c44fc89ef07b21b3c932814f104a1f9441a819304a21e0413c87bd246e21ca932c3610e82497e2019251111b223491bc92d125548b628486612453169409c512f802a001400180010f9e1f643ed87dd13f227dc4fa83ad0e360da418a88810fee223c20183cf07aa064c0a7883516af24544124b4f8f9e1f643ed87dd13f227dc4fa83d911070eb41b486278e36220a0e7c045002a004c0f0810b0212013c0268051036a081c10e813f01a2078c0e781d107ce0fac1f7912f246e0f2420286470c4e18b431889cf03622c2c58f87d1062227545aa8b4f13fa035c5044b55944e035c52f4b4f82661e042048015008a2d3c126852d23d649fc5a84b538e7a1d045404b51a192170c8614b4f826604fc0228563952e02ec216431187420d84201856306212cde4918880963f28dc06b8a789617288c06b8a46952f08ec22f926893ab288406b8a3c939f273c06b89d4843b04fc06881e71b76162432486510cb216a42d685af0b4607445868b5316a22d5454b87d5025a2cdc38e8369043a0a8c2f585ed169e2d5c1e3842303620f240628b1f0752220e18a84030ac72204491888e85471f5429e88c90fee235c48286450ac61daa10ec2ef05d62c7c2ad83a9062a220444187f70ff2223c43b8403054609e2103c1b5027e0134027810903c203440098015040e1de410e835f080e103c9138b0b13b60de41b989e113c60eac92f8f6f073a093c188888324521fe41e8887713be09e412d89dc9617103c203835f06f60dfc1ba926516162c24583839d0756093c188888324521fe41e88877160a09e412d8b02843b081c0da813f00a20134027810902160784022927122ba276c10e89e70ef2066c009922d00260054940925d13ba279c0cd9285026d49ae0cc88c1106f23f441b421d808a013409f9271036a014400981e10216081c8ae89e7043a1de40cd922d826e1034202854f0aa24a0c3d783b313ed0876022804d24e201444f3819b020204d418e8779033604dc0cd84250a8a153c064809701320e742ee89e5031227c2103c1b5027e0144026804f021207840688013002a08741038407244e066c9358417081e066c1bd837f24ca2c2c5868b07075604ec9448b03084a48b4587528983fe3cac1cd8296a50710944f485f30356155e42187fb1172127a103c045002a004c0f0810b009e01340288207043a04fc9388557033645749418134a50f1a6c3635285875e10944f4922d8be648b2941c3211e5649fc78d5281833604d293fc399069649ee388830ca2bb04fc8ae4557836a155a68ac68d13e9155e0cd855713b6279c93d8135026e0c8418e8d151a263cac211842505ee49f634d86c4a4f704d492ec2ef077a07e468a8d130845210617783bd03f20a5a2abc19b027e36ec92e85890b5216b42d785a3163e2d4c5a88b55075e17bc3ea81ab107e21043fb87f911ae232c2ab8536a4bf0eac92f4dc99b8e3724211527983ce36ec32c8422a4e71aa4334527181a2078c0e7912f031248da8aecdbb0b524572937c425019d49ae4ed926786f204d2932c3a506be0dec1bf8375160e2c2492fc3cb24520c4292ec1e71b7619642d485ad02762c3492bc3bd05de108a91bc40b01a207441f586490c4e18c46dd8a3101ae29ca913c1e3039d47c634d8668a2bb16b4215512f881603440e883e107d619243188dbb2237295c06b8a249edf2c2c1bf89e49b97211420187fd11292eee50a8f4517752ea66e58dcd08452c9e339866890270c9c11b81fe851704d4145813a8c1f1a84922455b964a3d144ef421d8336040410e809704a70a24063421d843a066c0da813f009a005402280050002094c38687110e26156c86790c90ac2054429285c9a3e220922adc321026a04ec0ff837f0515094e10e8207033606d402680d1000a000c000855b1026094c06b912e84a704fc026804f0202005400280030002094c196814f104a1f9441a8869115a06641c2830b0b920dc40018273077a095484a8dad1b5e0d2c0e78f6f0845094e0278101000a000c1868309070a49640cc88390fda21b445885c9076a0e1400a800304e6) (ReplayFast.packedGroup 6 0x29561908f0c9447278c0698a22942f295450b8d8494ab27549374a1783f249ba4eac1f91b06495a296c52d0a5e1c3c2ed49cf808a457248dc24d111b19cc114475f8f760ff6446840283a30ff40f1813f009a013c068875f07d607444fe80d7139e28220e8c1e3027e03444e781d0872324ac40088ed0ded07461c8875f07de0fac1f383e1080a0ff40f1814f027e0144026810903c2034400a804516162d5458f911b0fa20aac4ea81d10c8e18b43468b530eb606c409985638ac641320e8c1e3027e03440e848898eb6246c3ac870b002211142bf487d826610b21c8c75f07de0fac1f383e1081a0f241fe81e3029e0144026804f02120784009887d140a273450b8a03140227f43e883a501ae068c504883d107e18c428488010fee2224447840306ca284c1c885ab0f021df43308a0f0bf6285243ec75f07fa078c0a7813f00a2013408480d1002621f44e7c63103a121f61f783eb07ce0f841e4887c91c3274c5358a5514861f441d281a3107a20fc40087f71112223c201836514ce0e443bc87810efa299453487290bf61eba43ec1e116162d5458f911b139e1f441d281a3107e1fdc447840306ca1a3453a80d71465146e28d8a6a90f7117427448738886004241ac4e909de209635186e88ebf04fc06892268eb71d6c332875e8fff0d743c6c70d06151e2e3e887d51515185e3ff88e08a371f4423fca4314760aac52a43fd827e0344022915d080e489a1f8c2cb05a219e411343cb8eda0ce63fc890686230694180c645107e248c46b41cf8bc6073a10ecdcb0345081e2f085fd0c0627c44f681cf8c1a146a0a7c1e102160424027804d036a081c0a780d1027e101c91381cf13b60e044fa8001000a000c00a837913c20dcc4f187d50556064c41a87e5104a05442c78f6f1396106c207835f043a06bc38a871d0e3627b44fb86030f5e1e2c18442ab87960c4210ec1e102160424027804d00a206d4103814f01a204fc2039227039e276c1bc89e113ce272c20c840f008a0ea41d683a113ba27dc7b786090362085e05c8417080e0344008821713be035c4f5823f0f11085e12d82130595073e207835f002a0014001800106f60dfc1ba8383151e2c245838b19025e2c4c38e8593035e0ea41d08b03032614ec41a8b0f0fca17ac41282a302a106be3ea831511021fdc447890508060ce43b5414f829e0c0420281b5009a011400a801303c2042c084804f00a2081c10e81cf1396079409989ed0e46277410b89e910f60ec40d789f70c1206c20d7c101042e011400a8013009a01440f0810b0212013c0da8207043a073c4e58301080a053c39180cb013206bc09989ed13d217ac4ee813f000a000c00083fd07460ec44f2819313ee0f8c1ef883513f2156c3f280d7104a27ac0a886170a3627c4311878d0bb5085e0da804d008a005400981e1021604240278051040e08740e789cb13b60c04202814f0e46277409989ed079207944f3813f01a2181c28581b101760044916928313d6110c3c48203042e0854109855b08fe0e1412883f104f218bc43984ef10021b2c43e82aa88ff0014001800113ca064c1f1883513f21f943e8882502a2185c932850b09d213bc23f868b0dd14a0e1e489e703c2035c2ad83e507da278c4fc868b0d1a27cc4fa86cd06ca492a916c045002a004c0f0810b0212013c0268051036a081c10e81cf1396053c180840503ca181c0d880bb00221c8c4ee813313da279c09f80d1000a000c00083fd074627940c983e307be20d44fc855b0fca035c41289eb02a2110c30b922d24cb188c4f885e30a3548b62858f27895a13a2391c133085a14ee0f28607018a06c20a7c045002a004c0f0810b0212013c0268051036a081c10e81cf13ce04fc18089e124e2156c06b89eb081a10144e581e513b6053c4ee83a90d1627cc932922d0362180c30389ed10f627a20a7c301080a06d40268045002a004c0f0810b0212013c0288207043a073c4e581e51e4e27b40a781b10bc217f4303860913e227a44fb92830fa61c8c942877f0f4a249449387f90ff6232c45c853b0b86126a0a7c1b5009a073c0228015002607840858109009e0144103821d1e4e27b44f3813f060249c42ad80d713d6142420689cb03ca00140018001035e03144f485eb25064a141c2928913f20fc43e8832d029e20943f28835032a184428d89ef0b3e18a4330451b8b16146c3228537251b235c945c92311914a26284840d07920fa431789e30cc20c442d587d513e94a161e48005000600044f2819307ba0f8c41a89e313f21f941b087d1104a100c0a888950b16185c46ec7fd11ba1912938c3df24e22792941c5eb06020f240e78045002a004c0f0810b0212013c0268051036a081c10e813f000a000c00083fd074227940c983dd07c60f7c41a89e313f2156c3f280d7104a05442c586170e82191446a88d710021fdc49588b70f76126c2e3923e9e4f0c042068405036a01340228015002607840858109009e0144103821d039e272c0f289e713b604fc06886030b4a06c405c80111e4e0e14938855b01ae27ac28487890cc2085431783f0a4e30f241f283ed13c627e4934c7d106213c9e0228015002607840858109009e013402881b5040e08740e789e70602276c09f80d1000a000c00089e503260f741f183df106a278c4fc855b0fca035c41289eb02a2))) (q (q (ReplayFast.packedGroup 6 0x1a344fa873f0be60d844f743918ab6278c1e487cf0fb21f743ef89f913ea27cc30d83d50e7a1b341c892508793156c4f182eb077e079421183c907da0f7c4fc89e50c36209434689f50e7a04cc4f685930ffe189c4f885fd14a9189e3e885e30f02191431387ba904b0efc0f282eb08460fb44fc87d10ab6278c4f787410d1a1d6c09989ed039e27c42fe8563877e07942b181b08fff186c3e8850b0a2227a44f985eb0d9a19149288627a46e2352305c1e101a2273c30586590b3e16ac2d289ef13ea27b43ea81cf0c4e27c210ac21509120872313c1e51615182e284820713de1a344fa87d5026627b40e789f1062a103443b925d13b908564398011042a010a2f9c7d90eb636921b0c9f50faa142418a89f1039e04cc4f6431583ca209a0a8c045002a042c084804d00a207440d283d1029e04fc0f080d102a206f40df80d50c16189c2c486590b3e16ac2d287ff0666156c17581e5062a292c5408a7b06c21f5438e82ab035e29641cf85f2862b0bac0f2814d149e29243ea8369062a1c740e78423054629342f5887b14890cce09f8a710ab60cca3ffc13f0ffd189e175813f104a189c284868d0fd2156c0f289d314962a043ea82ab14b20ee41ef84230fb21d6c541873d1b49274e0a68a4f062a274c3ec8a530eb61cec6d249d383ca108c1f683df14a6290439d83fd149a209e2fe8b0e862b0da43ea839f078e100c528888f0e361fdc44083148c4f0bac0f2855b148e0d84413868d14ea1f541558a570772108c3ed862714ed209e1f683df14f249a452b4825827e28f43f487ff947e053451c855b87ca156a3f4c5090c5210fc2bf858509de1c2c33786df0cd1182e06981e5027e078406889cf1442182c2c486490ca219642cf85ab0b4a28bc5198a2d0faa0da438e81cf054628c42f58a290ebf11f4532460b8a12034c0df81bd027e0784068868d14661f541b48207145e0534511875f0c161f6c51a8627875a189a305c1e50c1619823afc5fd0c0628c40e78a2c8c17163c1b487d50c4618bc5188a370e760ff451287ff05de28641d48403079622421fec3690faa1d7a103c5090c5210fc2c286e509d213bc33787d90fbe20920a8c045002a042c084804d00a207440d283d1029e04fc0f080d113c2081c14c82eb24e2156c4f18d15034a07940e8804d0212078400a8005000600043ea836905560ff44f280e50772205421187e90fb6209c4fb8151075a1c6c2c781ae8ab70bac10882cb05a60d74296c66d0d4a48d21fec3690faa079415589e50772108c3ec87db0fbe27e44fb89f307aa1cf41d686cd07fa494a103c13f03c203444e7855b2452081a17bc53b13d1081e0f289e1169e1a344fa87d50a121b944f7852d05ee081c33042f786d21f5430586230c5e27c44fc873b07b20bdc3ff89e50ebf0e843c0875e8fff07941dc83dd08450bde1ec83690faa0bbc17b89dd13e60ea4367925e8dcb14240f286290cc2180c2d4c607085914b64f081e5169e1a344fa87d513c60aac4f283690a1204fc4f7858f0a5a27b438e82a3039e178458789f08a5b27d44f189ef0e7e14240f286030cc218bc3ad83b90c0607940d8904d152e02e410043d1827e3d14097842a84f30f9410887fe843b14b42eb41a583a2053c028804d009e04240f08013034a0d7c10e8279140a2c34557837b070606f45c985a9177109e61af837906fe0e0451d89e713a6277c533421d834a105c203835f03a2053c09f804d009e04240f080d100260054022827907a2276c4e680d3037a03544fe8a0907e208741d283ab075e280c4ff89fb06e20df412d8a0105960b440a686790dca2834113859f0c5210fc2c2800f11110fc63ea87d714261a1c50843d186be0404068837b06ea0e0c1e883f103fe3c321f8c417080e2e3c064800f012e0fc25c7c42502752e162078407073a2aae388830887a307841e880d3037a2e1455585a9171d0f465478b0716322c2458283ab0faa0f4410e49df837a16a61d587d504390c4606b80d513bd09e60d2837f24cd06960e8814f027e0144026804f02160784009804504f206945028b0d155e36ec0df85890b5216bc5d98bb90bde1f5418841a584f2053c026804f021607840098045034917ce1ef84228aaf1c0c33441a5827e3d144e68137084a281c2f9855703492d5619081fe963f227421d4b0f8c4619824e7c9cf12352c2e284862312562994330847d14d716942164a558c42198250bc2eb152e0044109824c93ab1934327842290f7188c284840d081617e423e887a939f035c06a855a925717dc2fc842c8a370fb41ef83e50a35246e4f580d314552386447840284f3273c0e8814f00a2013408481e10026005413c83c9080a103448d89e701a6289c1f683df07ca238428d491b939e24ac13c814f002600540228a55026e040448d83df07ca102420684050a9e154421280cf03f20934186927f0d16199c3d786c09237040420484250192033c00781f9049a0d2c48d492b939e04d2199c14d148d09e64e781d1029e0144026810903c203440098015142e279c4e980d3037a06fc06a8a2714be04d413c8a1b03f236144ea427985d60ebc0d1883d107e210c40087f70ff624ac447887904f2093c16582d104221b2c3728a4314d61f4492883330805285e4e7814f0026005450b813494cb142443dc87b0cc1285e0808137142e) (ReplayFast.packedGroup 6 0x482421d421d883e103401e80370595085e01f8450842b170429142078fbe1f6c34f86c083f71f64317866083a30f840ea41bf85de07e412641af835e0e9c1d18aba835f2ad41d88ade834b1f542c7860d0c89054618081aa829f19343ec8834809f103432681d4809b0144026804f0212042c0f080d1002a01140a781d1034a07940a8835f083607ec0d789db140a034c06a89fd14120fc40df8a0b0666162432486510b3e16ac5068a13029a073c5008a0f06e227fc38e82a30bd61d7c50341bf8a12106c0f2813f0c0616943308629141a053450083610c06105c207840703ca06c4008809706820b2a0d7c1fb081e0d7c0f0810101a20de41b98381040e08740de81bf01aa085c5218a5f1476299c0a687d514c611fc11b8a610b261c740d783a9075a286c534853b0c12085211bc62908360794301859d042a141c3304215881e07940d882151709085e1c0837306f2106c1af813f042e0bdc13c82ab0bfa292c51f8a810b261c740d783a9143e08dc1d0825b14b108de20b840f080e08da155c59f0fd109e61c0837306f2105c207840706be28f45238a7514de1f542c9871d055606bc52b83a904f2287217bc1e50aa605342fe8a471472293c2c9871d05461f542f085eb0c162914311875e842f0e041b98379027e169417b83110fd2292c51f8a810faa0aac10b8a5886230e041b98379147a291c53a87d50556085c52b42f78b4a180c1c0837306f2106c0f2814d148e28e45278509062a1984526862f14a61cec1fe821714810876068838106e60de420b840f080e0d7c0f089e713c2278c4fa87d505563dbc10e89ed0b261c740d783a913ba09e612d8237859608dc8978296843b040410bc60306e60de420781e503622e14212821584c6096c065420786e607ec09f80d10622288c48d821501a605345138a2f0b3e081a10ac1fb0622246c1b98a2307020de420d840f06be04fc0f089e713c227d43ea82ab1ede08544f685930e3a06bc1d489dd042e167c4f782a30bd60bda10bc5090dca0c544f781cf13e10856188891b0a120dcc51183810836079430185a50cc21b9431789ef13f21d6c3a0860306f2103c0f281b1209a085c10041fb88360d7c0f0837b06fe0dd41c181fb043a06fc06a827917262e645dc87d505562e9c0978bb30b261c740d783a9042a2dfa13cc38306ea0dfc1bd841b06be16b409783910a120c541cf8279172e2f245e28bc70faa164c38e85e307910e7e0a68ba117222e745d185e30b261c74151439186be2f045ca8b9b177a1f542c9871d055606bc5d583a9042a2e0210ec38306ea0dfc1bd835f160e2c2458c87d5055604bc7b78b130b261c740d783a91606085612d8b8483f707ec58680d3171107ee0fd81e10b5a04bc10a80d3170e053413c8b8c842b142418a8b1916262c5c13c87d5039e2c520fdc1fb01a603545c541fb960a035c5884151834a07440a7813f00a2013402781090216078408080d1002600540228151042a276c50280d3037a06fc06a89fd141207ec10e87cf0fb61f745dd8a130266158c505421d877e07941f8813314160ccc32486510b3e28340a681cf1402283c1f2842305d208721b0c2190f1108760f2821d0362122423e80ca83f704fc4ff81fb0f9e1f6c3ee8bbb1106284a0fdc9ff140a14240f2813f07e207ec50583330b1219242cf85ab141a284c0a681cf06d21c745008a0f05460f942f685eb142a281c1e3847d084613a427684410dbe0ad4334870d06b90cce5058509062a09e450781cf141907ee50285a503f509e628481e50c5216a433041fb940a14240f2813f0c0619843148a0d029a28041f2827908460ba40fd85452092157c22f904484f328141cf83c3078e27ec5dd88bb084a281a10ac13f03c236ec7a2812d025e162432486510b5e168c5868b9317662ee45da80d50e3a1f541b481cf17620a8c5db85eb175e11f410e4151834a074409f8051009a04240f08015008a0f440a889e701a606f45138215026610aa10ac2eb03ca28ec28d821508461f3c3ed87dd14d2220c533421587720f1c53487d304f211fa0a8c045002a004c0858109009a01440e881a507a207940a7813f03c203440a883bf06c206f40df80d50722162432486510cb2167c2d585a5042a0bac199842307da0f7c1f285fd0ab6292c5418a5916a6189c1e58a7e8ab70fb41f2878b0c160f2e43d887c842b034c09f81e101a2273c5178a33145a05343ea8a23039e0854518439181aa06fc0de813f03c203441c883cb0f9e1f6c3ee81330ab61fa453a8a7714de158e2c985f28ab704fc2ad87dd0fb21d6c2b18a4b15062d4c6d245638fba1f64329813f029a294c527873b0ac517f6524814d14f50f2e17583bf03ca04fc21183ed07be0f94346878b0ffe1fa453c8a57148e29d439e8365026629bc2c9862714e617f431086610a1629b42f58645079623623ffc3bf03ca0bac21183ed07be0f94346878b0666142418a81330c16292c5408a8314b229ec53f859316a6189a305c14d1492073c5264391837e034c09f81e101a2273c1038a2f026628b42c583910f9e1f6c3ee8a35146617ce38c85ed07931914946853c8723142418a8a31039e1f543468a3286c30efc0f080d10c160d8432486510b3e16ac2d289ef13ea27b43ea81cf13e207940d8821d0132285a1b0c55b13c60e444f587e913de)) (q (ReplayFast.packedGroup 6 0x129c25981251376078428282e70df223cc3fd88db034a32cc29785d68ac71f7c3ed87d90f9e199c36086c323ae10942b18cb51376078428282e70df223cc3fd88db122232c438888ec9223196432687130e1a15f22f0c71b0bc123b63ec86530c9a069465987130ba906962f381a4919303a43ef87dd0fb61f643e7865d0cb2194c3268421083e20942a884a7096632d465b872f024a1c043818705137615f42ea81e10a0a0b9c37c8cb1196623cc2f387fb11b60692454c7df0fba1f6c39786670d85220e3ef87db0d8522063ef87dd0fb61a3c33186c281d71974210841f01d60482321c82f121223622c5c7fb1041055e32c864d0842106c20681571b7600bc0eb452980d2019c34b40e9a3fe14d43ee87d90cba108420f84b30856220407481df03c22a2c4e3806f024903a63ec88810fba03a42c58cc10b2a2a2c32186390fbe333c29a91ff0966129c2f687cf0cba194c3268421083e10540d88aff0766220c2eb85db0a521de434d886b0f4e19a449087f711de22a4909812508fe271a454c7dd0fb2197432686750cfa139c6ee8dd11baa12f465648838fba1f6432c864d1996220c2c2857f0e1614c2441c7d90fba1f7c66787cf0cba108420f813f02ee05840ad812507a22de44e383d303060b9c37c81c30c7723b40e7c92d108d03a63ee87d911021f7c66791ff094e17b43e7865d0c9a22a446481cf01d219120e7d1ff094e220445484b30ca6108420a863b0362073a1fec66d0dd1073e2f687dd0fb21f3c329864d039e332c2eb85db0a321de429b87a707fa232a0e7c5350fba1f643e7864d084210340e7861319822de40e9815b026d03a627b8505110632b44e384e901d20042464c5ed0fba1f643e786530c9a235c3fb88c9124214dc3d385190ef2175466588bb8b8a17046ca48a98fba1f6420a83b307622bfc29d8bea91071f643ee87df199e197432684f70a0a32b44e380eb09d122062f687cf0e32164c29e88c911961fdc3fc8905124a1ea41fc876e90fb245447d487b82ee05aa3f4c7dd0fb61fa243bc125138921d63ee87db025e04b439b485f8fba1f6c3ec8cd30e7e330a42ac6450ede0ce446c432b865604d403381fe906b107c20d8415081a00cc01e9278904f1f7c3ee86968b5b198c36042e18fbe1f743ed85ad0d1e04cc17048258aa210b2372c65d0842107c20d80630dca0932401c71b075a0c4c3b78881124624123ffc46d08511fb63ef87dd0ce6090434847e98e0e466a170c6650e6109f617083b104fa1be448b88748fcb100c44887f9120e1dba3c5c7cf120a1dba3c4c6a522f101c632e8421083e01c4092475f8fbe1f74339823b0d21189e3af86270fb61f7c36487dd0c1a07e436086630d211d7e31387db0fbe1b243ec87dd19263254617875f0e361834143833303fe08ec7228dfd0fb2107c20682cd1bc20a84602460d8fb61f7c30686c88ebf1f7c3ee87db0e62199c36046ef907e248c41646278fba1f6464987db192a1bbc38d8627185d1bbe3ed87df0d920a2405187d919221f3c32e864d083e103436083330d361a743778ae7017e26c40f082e70a0a1be447b87fd1046044406882d109da301406b8c888ddf1f643ed8c950f9e194c3268415081a07742fa83b30f5224a43fe884503520e742ed8c630312323a376c7fb11e5189e3ec87db192a1f74649871919161f7c364813315ce0ecc2fa87cf03ba028c0d588450ffa24a43d382890d821a7431346e58072048a313c7790fb21f6c64a86530c9a1054206839d0bb6318c3bf8c8e8c1b107c20a8207052d182e33787588b5b1f7c3ee87db0e5e199434745898b261dba22ac56518a50f461e887d90fba316c3ef87db0d8211542c985970b12312223fc2e70df1115623f87df0fb60f4436087d90fba316c62e87cf0ca619342d687190e36312461581310266129c2128a5315a230fc0ef85f5076611543fb883f1242069c3d385d718ae17f62e285e38b8e387a22ac7d90fbe316428087dd18b60dbc0ef87cf0cb2193441688a9120a05c422a876d027e159439c858118a516b63ec87dd18b61f7c62c87db18ba1f3c32e8421083e16b456881dd0bea0ecc2d487a907fe0db41b7892112522e9452987f70ffa23bc42286f90356140428280a3187e267403981248b5b1f7c3ed83d10d821b0c3ec87dd18b631643e785ad0ede2414483890d0fee1fe43fe892111e220cc2f18a5303be05d40228563133a17ce17385050df1178e3ed87d918ba1f3c097812d189230ac2f685e1875a1ea22d6c36f06d2294c0968c2a8b530ecc2fa876f0f5224142d1c923124111fe3ec87dd18b611fc5d2836d0a321f6c62e87cf0ab6151462445638cba108420f85628b13109461f4563818604922adc7190b2617b43b785392516241223fc47f0a371c148e5447f8fb21f7462d822b0fb60f4462e87130cd20c341c287170ce619bc3388de11c9e384c435802d1ca6083442b885b0fca1fb448988ff0f0a1d142d885530a6511063898668882f1a1433443fd921224921f8c1890efe36a21e8c69b0d3e199c1e5c415081a0e7418643a98dde198c376439f813600421c8c5f507660d860d388450ffa24a43d4435f811a11da1a0ce1b097a392a199c7df0fb61a6436043158a4a0c4600688c311ce1faa180c67708a10bde8c688c08557017c42a82a39222200a13cc85f046f) (q (ReplayFast.packedGroup 6 0xdbc2cd80a30fb633443e7842101d218fc2fa85ed0be22bf465a8627026603140608c3917d2271438d82df025e013c5bb876f03be241c48687f90ffa207c44888330222100c0de8170825f1f6c3ec87df19a21f74667813318721c6c544802f084a3204170805919fd03a63ec87dd0fbe333c05e8a8906de166c3e7812f01d200ec01c81a50eda1dbc39c871502a2126a0d2c7d90fba1f7c66780bd15120dbc2cd81df01461f6c66887cf0cb21934210840d120a24343fb87fd107e20cc0d5817115fa074c5bb8145197e15fc28c855b100632d40998c3882a31f7c3ec86590c9a106c206858506ba32fc0a383d081d304bc3ec87df017a2a2432c864d084210340eb8b7702a2111c0a28cbf088a161439c87d90fba1f7c66780bd15120dbc2cd81df01461f6c66887cf034a03a402283d71969111e3ec87dd0fbe333c05e8a8906de166c0ef87db19a21f3c329864d1ae205c424d882d0e2a1fdc49087a50ef2176c6b485c7198d054609784ad02a10f5e0ba84fd105a1c6c1eb44458fbe1f6432e8421083e111c01a84451956048c64089c500b2035467241518fb21f7c326840d0842075c5bb800f017a2a243ee88250936051465f8529091e12440a88663088a1a3a294c00f0cba1934223815109de1a8c249449b8fb21f743ef8ccf017a2a241b7859b03be028c3ed8cd11afa05c438c871b105a32d41ebcc390fee055e099883f03562bf20a8c7d90fbe1934206842103ae2ddc3ed8cd10fba333c32c857f0a4e32d438c8da11aba06d46be412f8fb21f743ef8ccf017a2a241b7859b03be028c3e7865d0c9a108409f8031006e00fc0b8882d105e1fdc3fc88b711b2013c5bb810f0c8a184c30e8cc7195613a423e84710936189a087c7d90fbe197420f84210246271432684f909fe32ac7938626817b028c3ed87d90fbe33443ee8ccf0f9e1974210841f017a0f5c0ab803102ba057c01b812f16ee0f443ad8cbf02462bf40ed836507a6163c30c873f138a17d41d9882902a2043c68143d781461f7c3ec87db19a21f3c00881c115fa07742fa83b3035621143fe89290f520cce3ed87d90fbe33443ee8ccf0e321c6c65a8131187108c61528ddc825f1f6c3ec87df19a21f74667812f10ea32d438c8230817b107c20d8415081a02f493c42318fb21f743ef8ccf02ba057c1e8875b197e1cfc72741c18fb61f7c0e040bd8fbe1f7405e8529002102f621087db0fb21f7c326840d012a075c5bb80bd03db2bf40e0c0bb01721b2205ec1db012a025c02280a30fb61f643ef8cd10fba333c3e7841f081a17d41d981ab107e1fdc430888f017a2fa40e08bcb06da0b7420183d707a60f3461183d118f20b2c10182fd046207b461c41c18fb21f743ef8ccf00e601b464089c505be070205ec7db0fb21f7c66885f503b6028c0d5883f0fee207404a8097008a107c20680b5017a271431384ff022a0b64611833305a107063ef87d90fb633442fa85030f9e165c0ee88d70c8a186465f888f103a0ecc32c841b022a0444022805903822a242018dbb06ca05841e844fd86de1dac0ba849f921a126646f883288ff37446f682a11c1d11ce04e83f8880317d432241a591921f7c3ee87d90cba1964326841f083610340d2842908561a3c34b8881094e1514331866d0ce619bc273824d037e15f48ef82cd080211cc23f8499093e1b446408431197d127e3ec8c9f18621c6c8f48e3689331f647228e331c921c6c2ae8c3488ff300c6078431183111ce206841f059a1f647098e0f1ba237b438d82a117e110063ef87dd0fb2333c6418cad1982309c21886d11c1d069607487df0fba1f6c3ec865d0ca619340d28cb7084a151431386c106661a6c34e84e70baa32b466584731c5e387c2e28d9487f300e400841a581d21f7c3ec87cf0cba1964210841f0836158c0d284010c4e12cc2128125196a32c44dd81e10a0a0b9c37c88ef11e223cc3fb87f90ff624844178907112611fc61983f9093e12641b7836514fa0f440b08dba89331f643e786590c9a1db439c8585027e05c424c8a7c893f1f643e786590836166c3b38a7d1b761266096815b02c22bbc5b483d107660f4c20143f98fb21f3c23f8c33093e1ea41fc83b30ede2bbc2cd8498893f1f643e7863d0bea1dbc577836f093304b453e447f8e360da42f0863d0edd100646487df0fba1f6c32e86530c9a108420f8415092e1b2421686c10666081c2a286630d361a7427386910baa13f424c87f711de100424f8125052e21043af847f0e36384c7138dfd1c8a378415084bd240911fe3ef87d90f9e265c23f8c38893f1f6c3ef84970d9217c43ee87d90f9e1964326841f0836028c14a849f049a22e43fd8843124e17840d586150afe15f41ad87588c2b30d40998af283570ecc0d544018cba193427387df0fb21f3c2008cd719b2336c37c84bd1955069607485630fbe1f743ed865d0ca61934210841f11da10942a286270d921b0419982070be2198c34d869d09ce1a442ea84fd09321fdc46b88ef034a049405a82950dca00420d2c58f0fbe1f643e781a50c2a19140f084010df227120d2cca7137207840d2449989fa17c43ec87cf116e24842f08911093e12640518473108230c227ec7df0fb213f42798caa92231f7c3ec8cc7186e13f442080a3093d23b62a987df0fb21f3c32e86530c9a108420f8cb5085a) (ReplayFast.packedGroup 6 0x4fc3ed87d90fbe33441d985f50fba333c3e786530c9a108420687190b2605640e98b770306331c2ed85d70ef214643d289250ff2042a0acc7d90fba1f7c66787db19a21c641d985f503ba1f3c1b0415783ba0dbc0a8c1750dde069a087c2970d85043634e80c1894e124a039c06f027e01943ef87d90c9a108420681d316ee01cc66381830c2634440608a890fb21f743ef8ccf06de166c3ed8cd1076617d40ee80650f9e1974210841f034e20fc3fb882d11ae05d43228045021a21da060c7d90fbe1034326806f027e10840e98b7703060ccc3f48da080e71f6c3ec87df19a20ecc2fa81dd0f9e01cc0608a8901d30ccc1b040c180e61f643ef840d0c9a01bc09f842103a62ddc3ed8cd10fba333c32c8653028a050c65f83d1018203a465a85270bb2160435387530f3103a63ee87db0a6a043a060c7d90fbe1f7466780730fb6334406080e9196a043e38c8da1064a1cda085c8cb0a7101ce3ec87df081a1934037813f0842074c5bb8415030231e4060810f196a042c3bc839d013e01ca087c7d90fbe1034326806f027e10840e98b77030231e406080e9151206d4199810f013a12144128d5c821f1f643ef840d0c9a01bc09f842103a62ddc0c08c79018201ce039801081d31f643ef840d0c9a01bc09f842103a62ddc32c8145028632fc1e8852701d21602085c7db0fb21f7c66883b30bea1f7466787cf0e32164c3d28925020f1fe4465853c81d7105420f82970fbe1f6c36440c1882a103435586a7073901ce3ec87df081a1934037813f0842074c5bb81b500ca107c20d8415020e0304313849101d627140558d09005e00e493c8ce1049a01cc54440c188e21f7c3ec847d018232aa083c06f036a04fc0cd86590836041c0858dbb06660cac6ae410b83363d8a083c13f0fbe1f6420f841b082a1034017803b007249e454481450286054465f83d101d319bc3a98668818300643ec87df081a1934037813f0842074c5bb818118f205fc09381b9036a019432e841f08361054060891f1242249440087f70ff222f446b8107005e00e40929279049a27145448bcb01d2209a083c7db0fb21f7c66885f503ba01943ee8ccf0f9e1974210841f0242342469e89c5002e13e40068645098a1fcc2c78597046d03063ec87df081a1934037813f0842074c5bb806f0fb61f643ef8cd1076617d43ee8ccf0f9e17843d48c3905fa0ccc1e88143151101be3ed87d90fbe33441d985f503ba1f7466787cf00de1fdc41f8921020e1ea43d38719196a069c0608be90d6e475c3bc87df0fb2194c32685db0a8a17f466340c18fb61f643ef8cd10bea077403787f7107e24840d580650cba108420f8273015227140908125005e03040084107820e01943064109805e0e7a083c06f0fee24843ed87d90fbe33442fa87dd199e1f3c2f083211871041604f801081831f6c3ec87df19a20ecc2fa87cf0ca6193420a840d0136027436187a70d36176c1ce83d680e7015c5e5406f8fb21f7c0ee87dd199e20b40378a890b360dbc0b8406f8fb21f7c0398c3900de0ccc1928d7c80df01943ec87dd0fbe1974210841f01822714092806d00de1a5a060c7d90fba1f7c66780c1197e163c46b88490fb633442fa81dd00ca1f3c08283f506ca0f440ac817716ee186432281c70216041c6704105920a1f643ef807318721f7466780c1197e163c082888f0fb633441d981dd0f9e100c199876b0e7e0f440ac8b77079a0bf463c410587fe1f643ee87df199e1f3c199876e81831f643ef8073187224143ee8ccf0f9e05841e88365066604c42c48cb480e7223c424882d0fb61f643ef8cd10766077403287dd199e1f3c32e8421083e1c6c1b480c11512043c31c858f0b26165c65f8cb5190204140ad816116ee0f441e98403038e034409089c500e60422082c5511af901ce3ef87d90cb2106c1fb82e3020a2f2c0e3807316ee056c6dd41098fb21f7c3ee8ccf021e165c640858f197e18e441680c115120da444788490fb633441d981dd00ca1f3c686815b02c22ddc1e883d30806071c1718109179601cc670410f8fb21f7c3ee8ccf06d21f6c668871b0f1503061b481dd0b3605c205ec1c1002101963ef87d9017a1f6c03280c100224a040f640658fba1f7c22286730d1e1fb422f87d90fbe197420f842101820c9400880950246271404c84fd00ca2ddc3ee8ccf017a2a242cd81df01461f6c66887cf0c9a043c2748cab0c3a03543228d5d11ae1c643fb8157196914a647a886489fb1f6c3ec87df19a217d42f68afd026632d224dc909105d01962238064891f22442014447884202540274445818200443ef87db0fb2108420f840d012e025422282cb009e308c5bb80d3138a02dc05a86c8888b1f6c3ec87df19a2194c3268415081a025c04a80991a8221ac1ce85db1aca0f5e63c877f198d0ec634c86e6875b1a64374406581820042031c7dd0fbe1974210841f02460194031869685c31f7c3ec865d029e0ea20dec7df0fba48020d2c7df0fb2107c206821305960b4c097c6a50dcd03a617180570fb21f743ef8ccf06de166c0ef87cf105e218c4838173027e03a4119876d04061ce40a840e9801e1f7c3ec864d08421034439803b195633940eb80d516ed0316336869081831f643ef87db19a2105406083b3075a0ec457e8c390e462fa2060c7d90fba1f7c66780bd1512))))) (q (q (q (ReplayFast.packedGroup 6 0x151c29840b586de166c322864302e1018e3ec87db0ca6018c05a8415084202540d88b010cba107c3ee87df013603ac09289c900ca077406887cf0be623dc46f88230a7202a45f680ab192a043c0898691084a210409d411380ca1f643ed865d083e108403180b5012a105432987dd0fbe026c04e80eb024a272428282e703622c040ee806919a6193420686730cda1a1416684e7179a30a4657836d0da234b46ce8ddd1bf2067414e924a821f018c05a809d013601a43ed87d90fbe1f7432e86590c9a107c2068c8508561a3c2a2866f0ce619b42be82cd09ce330c6148caf086211fa075c46d0d2e1a3c1238663021d02d605a8010818b09e410640b58842106c03180370cb200bc0bd803900d21f7c3ee864d083e103405a835d0cde1c3434884c5049a15fc1908545027102d63ec87db0842106c03180370cb200bc0bd8a8d00d21f7462e83ff0fba1f6432c864d0afe1614389860a80db0aec138406b8ce24772033c0970021018e031806708be018a034c45f00cf1f7c3ee86710d1d018e3ef87dd016a01a4339806300da1a3a031c41f081a1f643ed865d0842019c09189c90c9a13bc03582d100c61f7c008825d04ce1b0a036c7df0fb21f6c32e841f0842019c09189c9016a1f7403486730d2201b4032850505ce078466987cf0cb2193436582e10f121bdc10888f318ba23d41b280eb121620c446684251972164c3b6876f0e72217c38e85850afa30ec09f851902e214dc54685ef025a2c02034c7d90fb6197420f842100ce048c4e487df0fba106c034824d018902d63ec87db0cba107c21080670246272403187df0c9a10343af80690cda0b8416586a50dce0414274406d80c61f6c3ec806d016a2dea036c06d0cba107c2108067024602f43ed87d900da2c0405180650cba107c21080670246272428282e70fbe194c32684e9195e03540d18d51030606046668c7f0bb6352425e886b0f2a35646a086790dcd02f62548099019102d6223801080db018c05e406788da1f643ed8067151a1f743ef8697048201b44e4920100d31974326841f081a0512033c06302de01dc008865d083e108409080b51101018e3ed87d90c9a103421081130062075c5bd81db006600d402280650fba01a464285010fbe1f3c32e841f00c61a5c4e4806705ce2a3409786f70d96051627782d300d504be3ed87d90fba334c1b7859700ca14043e786590c9a23cc47b88f511be242c41888ab0eda05cc22b87390aca13e2089c7db0fb201a464284210cba1964326841f0836103409189c90226010401f817b03ae2a345bd805919ca034c0de82d31851044e3ec87db0cba107c2108123139201a43ef87dd0c9a103434b81bd09de01ac10982d280d71f6c3ec8caf00ca30a436881a480d31f7c3ed87d90cba193419589c9022612d422184e90ab601a4336812f029d01a6089855b0d96110c03287d90fb60cac4e4850505ce07843ee8cd30f9e108432c864d081a0114018806b00d2075c5e68a8d16f60db42cd86f711e623d448588310eda05cc39c8144825f0a6419587df0fba107c20d840d0d22084c12682cb025e086410e920519de040c68c421d99ea040c6904219801e0a1425480ca825f35249028d4082271f643ed832b13921f7c20f840d195e0864089803d034a0b4c10e866d025d06963ed87d9195e1f7c61483a901ae3562089c7db0fb232bc0898219065627243ef84210cb2193420d840d02f6075c5468b7b01aa33946ac805707522f3434281a48227086403284f70fb21f6c19589c905ce07843e784210c9a1034022803103ae2dec06a86f7022623dc2b1c8df10450cae210865d083e46f210cc00f0fb61f6403287dd0cb2193420f840d0d961b4461482d3106a086401e803300822a3462e88890655156e32e864d088613ba29cc2e70a0a044227ec4210cba107c092802f024105160a284f98b0a330a262c7dd0fb219bc3ab432b8b0a0caa24fc55d0afa330a222c46d08550ffe3ad832a87ef1c041f9c66f0cd1068e0f080d50c3a044440d8821125a23d44238843038a0fcc0d1439183ba0e421fac57102cd0fc6230842886571f6c3ec885f0656330a1ebc1df06de166c0b8849f0edd0d8649488df10890cce38086688657051c6bf41ab83562bec570818f154d06ae0d58b4d030631d211bc6710cd1081e0c78da883db0db40e0d2490df106ae0c4818116e9056e338845f0899056634e91d682a31f640a88aca82af0e3412b41518fb61f646148c1f07e23002074c1891b5101ce0398953015e260a039c0ab015a2af2037c45f085501963ef87d90ca6108420a806500de06c457e406f80ca1f6c3ec87df19a21f74667865d0842107c20d8415081a01bc09f80e9024a49e44e28a8900e6189c0558ce100ae2f2c4128d310e3630e4364810b840e2102039c7d90fba1f7c667841f081a105420d806f027e03a493c8a8906de166c32e842100ca04944e287db19a20ecc2fa810b0e3232d40398425190201640a8410b8fb21f743ef8ccf083e103420a841b00de04fc074927915120dbc2cd87db19a21f3c2d440e98fb21f7c022810b196a03a454487db19a217d41d980730fba333c2cd815682a307740a840e980e61f6c3ec87df19a20ecc2fa81dd0f9e03a2039c07300de04fc3ef87d90ca61934210840d03a62ddc0c18cc70a8a175a085c07300de) (ReplayFast.packedGroup 6 0x1df465240ed8ca619342ed8415081a0e7433682631c5e388c20f840d0ce619bc16680ed1c55098e33882630cda194c32685db082a10341ce87d90cba107c273826702a219cc33782cd23a62fec60087b30ae1099e20a840d073a107c280838d0ce619bc1668da501db1ecc0764263812619b420a840d073a198c3ef87db083e1b0436184970a7609cc12a886f11a622cc23b858f06ca0d0212fc5890fb232a43be8ca682a31f6c3ec8c6518d21dec63340ef81260a42032c6650cc61f7c3ed87d900ca1e5c1fd806510d6164c13140ed8fb2018c60f877f1801019633187df0fb6019436140e98d9a263c06a8b2e81732f5c3668bd280cb03b4068825f0cc61f7c3ed8065090213e2032c60b082a097c206839d084203b4068804f083e099c168832b0fb6194c0328099036202e40a8855b01d2115c6068c0901de2fe22adc7db1c9614042fe40e982a21f7c07486cd183502e612f826701da156c1954065882a097c206839d083e03b4068826705a2164c1958e23014202e4032460b8cc61f7c3ed86530c9a176c1fdc4850d81099e07680d104be198c3ef87db07f6120413345938cc61f7c3ed86c304be03b4068847107f60cac03f86630fbe1f6c13986c1092e182c2c9835e8c17097c07680d108e20fec26084bf0ce2383a2c9c8b311a621bc12a855b854a0a7c3398ddc840f107c068840d05a211c4329864d082a0e742ed82070ab62fe463282a50ae1156e23886530c9a176c21080d1009e13042b88b4501ba2fea103c4710ca619342ed842101a2013c3ed87d90a020a942608457181e303460480ef8efa081a076c0ed0ab6164c04e860b1baa21ac077460b8cba193433c85ef8cfe139a077c593013a025432e865304be1054076855b1b2a10840d880ef0fb21934206839d0bb638bc0d5866d1c46139c3d9867b1c55164e076855b0cc61f7c3ed8d5109031204360455b8cba1934238866d239d13e632e864d07f613b2076c4f90b2602742f780ed10d6098a076c09d1c4636543298415084202540d8825f06561f64326841f081a0e742ed8e2f00ca0b34076855a80cb3654717838d0ca619342ed87db00ca1ecc715867d1baa0a842fecbfb0ef62ffa032c7d900ca05443688c688bdf365412f832b0cca1f7c3ec8415081a19e433b83a91baa381c14c886b005a0e74717838d232621a42f6c915061a215c196820e8b2713e412f866304ce35646a88d390842013c3298415013206c412f86650cc61f7c3ed87d9081a1b0424287971aca0e740d587b30cde358227cc6630fbe1f6c27c86c28a172f6c3be8be689f3164c04a850b10d613e2285c593012a34e4336847104be0cac329864d082a10341ce85db1aca142c1c685c718c9164e139825f065601fc33286630fbe1f6c3ec86c1092e164c3cc8797070a16c491782568bc319cc1664593882a097c206839d083e0a5c332821e8b1f11c4329864d0bb646e423b857101d303a42c4c6d30da20192074c7df02a21b345fe8ac90f0203a22b8cd9d0b8e392a280cd9d071a392a27cc6731a81098e3398dd484bf1f6433286630fb6098c3cc825f0a0110064c389ad01ba2582131c66d013e194c32685db0842026c0278415012e06c420f865d02421f6420684ed080236547178d511c4613e413182d30ab706ac33e87b31c5513e63ef87d909f2156c6ea82a9131e262436689948ab71f6433f867d1c0e38ac26187b3137113e63ef87d909f2035406b8b2f0d9a2cd2200c09f0ca619342ed84210136013c04b841f0cba048420684010a16130425f8d9d1c96383c2e3867f05a6151e29b896501ba263229bc0d501ae2cb2285c7d9083e10346ac8d391aca12f42e38d490cfe19ec1698d610f6601943688c1e8803027c326809b0cba13b432985db0842013c20a80970362107c09087db0fb210046ce8d2d1ab2392c2e38ca515d2329c4da8b610efa02a40698c6517be096c6044401813e194c32685db0842026c0278415012e06c420f865d024210046b28da90a02097412f845709f2267c0c0894c8a03198c44144f988ae034c56181831811115e3ef87d916ce2d8c3678b288803199420085c70b8249046cc44018fbe1f6c3ec8ca1194a329c367877d1812098c632432b8cc61f7c3ed832b0d82129c05087df0fb6198c36084a71be219b46fc832b083e105436182970cca1f64210865d0ca619340d884011b9a19fc33e8ded09ce380425e84430f2e47342eb4447864204ea221cd8d1be21f64329864d1c06176c2e387b3194d1006329841508420cac0d88d8d0fbe1f6c33186c1094e37c43368df90c9a107c206820310d60b34701839d0bb6171c20087b30cde3802200c7d900ca05440d586d101de329a1ffc12b0a450cae20f841b082a103404c809507f60b44339866f06550fee331865d0c9a099c33b84e886572ea41958e0086cb19fc166432b9bf21f6432e864d013202546f884ed1a8a488443584c1181e1ecc70142e1824e06d401180e5001a471440a42678fbe1f6420f840d07521b9c33c82ca843b0bc40904219a35a23a2109c6250f99075e5fb91bb182906961a6830d07c20592088c1c5108e24b440d883d02220fec0d441a38a1617e4330417b8fae1bda0b9c72d0c021eba0a7c70d0a6505161d987a6825f1c2433791f0825b167c31485090cc1044e01b80f4821f07743e9840081d7)) (q (ReplayFast.packedGroup 6 0x2fc06884f91002193432e84ef00ca199433186530a6614bc2ed84250921220627c86650cc61f6c3ec85d30f2d21de47388fe90eb239c48c487190e2081459f80d3133521c658c80d312ed13e633884f890cb1f743ec8c0f0e76302a430c5c516d513e633984f890bf2d7c06989b29007200c724484781ae03744b1482f8c9a194c2ec86590afa1f7c3ee87d9053220bc40a832b19463284653873b0d9e3922417c291105e392a40ace1b102a395a418c8311bc913e633784f8908b37442618ddc907f193432e80bf01a213bc03286630fb61f6424a85e3181e30346048bef0ef6394a41ac415081a21ac1ce45e39046178c70744f9817e034432e864d083e103427c8e171bca20d4165866d09de3924261886b0fb602fc700829f181a1f646078415081a395c3be839d17f120d627c8e17017e0344032865d0ca6193420f840d1002395c33684ef05a617641c787e8905f194c32685d90ed513e632c864d0afa02fc06886630fbe1f6c20f840d09f20b2c336823103ae0cb441a8803105e20c404591d510ae245443491a704a920d60eb832d0c9a197405f80d109de019433286630fbe1f743ed87d9180e304c60c8c17182a1b346ee8e0f1c66009410784bf10ba388c4698495118a16c428e85350e3220ce3978e44846308c414f82a91bf108c61188dcc906337442ae8dd8905f37d42ae8dec905b10f4414d18f10d1209e33187df0fb6107c20a8297095a1b0227cc66323be13e2411c4c10986381a410c33b1aee487c6b4481f9ba20cec6b7481d9332034c59e44f9817e034420f840d09f2206e33682d2902b157471f44fd9bd20cec6c044f98cb219342be80bf01a2019433187df0fba1974329841f0836103413892630bb213e4196835d05fa19b4277838f0ff213f4229869723ce09323fcc64d0cba03442778e4b1c1e388c40184bf0ed513f632686530bb2019432e80bf01a213bc1c786650fb61f7439884fd1ba2381c70982a909822fba27ec64d0ca6176432c857d017e130c3fc84fd05521cfa401ce0f0aba38ca27cc64d0ca6019493185d90cb215f405f81d709f21b2c1548dd109fa37a227cc64d0ca6019493185d9017e034432e866d09de392c6ee8e0f071e009427c85e3897e388a05fc6730ce202fa195c8bb0bc63662077ce331c92377432c864d083610341ae8581065635e205fc0ef017e20063ec86650cc61f6c3d2c39b0f3102fe07787a50cde02fa3fec43d0daa1bbc44f476b8fb61f6464e8c9f0ef6325a39fc02d240645c227bc4f708790b6e16d889e8ddf23f4472451b8b86325a195c33b0ac2312a05fc0bf0cc61f7c3ed91e3065502fe32c864d0dde15f403286650cc61f743ed87d90ca609c42ec866d017e383c70d8e171c1636443d985c500c632f4665873f07a20bf439881ed8e2e384a05fc6ef00ca198c336864d0ca6176413687f903da02fa27ec7d90ed6377227cce33243e36720f6c66323ad02fe32c864d0afa019433284210cba106c20684e70fd2146c01b802f06ba074c27c830903ae03ec0df84fd017e07b43fe8ddd0b120a423fec20506762efc2c48d788fd31f7c3ec8e491c5638ec25e85c10fd11fe633191d70ff20d0471747fba38e11ea372cd6d1bb21b946c447f99bd2395c71f8da91c5e00b42e191f48ddf199437785450a5d1fde3d987848fdf02442e3847a8f4b19bc3d247e9a31230223d2cd491aca1f6432e864d083e10346b087a50fd235542ae866d05a6356427787b30522162460c47e99aca1e9433286630ca6193429991d70bb51e966b08d4901de019433187d90cba1964326841f081a15f433682d31ab213bc13887b3070a1e9424a8d51097a329c2e38d388f4b018c2a986650fba1f6c2d885270f0a1cbc4898d5d122a23ec38b87428edb00343f7885c87f700b41fd476b9bb236243d9855d0b8a32f227bc89f07b31ecc16dc8fd11ca1b5a0f6c3d10fbe1f743ed87cf18a2310c5fa8c4f189a2cf45678b9f09ee0f6416d81db076607b239bc4f90eda385a27cc76b0e6d0a463ef87d909f2301a077c29101de19cc20f840d083610544358ba881df19bc077479584ea095a077c67301dd1e2e39e8c9a8edb382c2b08d6e8ed715742b28d768ecf0d440b6475b8126483a3a9c55f0bfb00ac30640ef852219c433187d90cca1f6c3cc87970b6219b42fe83850fbe21ac6c48de51ba2023c0778dd50ba63764095855d0a4a230c473886d236d03be25e80ee8bfb21ac6ee42918bfa35143378673082a103414846ef8cb2193437747379c76157c6bf4723a43a10f238ec78511a2149238dc57d0aba3062377c585006e146a372c02b243d1b4e093802b0aca18322fec6730bf9190e4388785111624722fec66f081a17f420a82908c7b083c313c32d061918660b1801085230e74032866508360a4230ac6650619183621e860b801a227448a87e28bfb1054206839d0cda1f6420f8d651ab20b4469c86730cde0e346a08d6124421ecc6004593922a2c7a2c7c0930fb61f646078c0d0efa1dec90d455b8f661b5a28dc0650021075e3ee87d903ad13e664f86cf1931075e0eb84f90e7a1cec5fa44f98fb21f740eb83d10e7e3062240c91511c50fee905820e86cb393c28d8e3a86570194332841b081a0a46186919d06b903be33187df0fb61b04361849704e603ba133c7810efe018a131c151194e) (q (ReplayFast.packedGroup 6 0x13e32c864d0afa02fc03184210cba139c1958737007a0d44114816d0576013a195c6530c9a1de42ea87d90ed612f4715832b0f6632f219fc0bf1ab2098e04d919c82a3054413387db0fb2098a12fc26704bd0cde08180e28663018c90242e58b8a148a14dc5c50a49075e196855307f502fe03186a5088202fa0dec88b103105867ad820e821f234c40b40ed8aca10f205fc0630fba1f6432c864d017e03a638691870eb102fe32e87d900c61f7c35286e70c9a1ba416084e9013e194c06d85d9092610840278299096a1e243ee8659082a15f407480bf01da1a3c334842505fe12a40d8813a81db018c3ef87dd0842194c20f841b082a05b401881bd084a12a434881b1088e093205fc6590c9a15f432985d90e6e02fc71d8e571afe36940da886081d335246a08d391aaa35946b0802d243d036e3ed87d90e221e9205fc737083610341ae86590c9a15fc06d8027017e1b946f440db9b2235bc40f81b5167902fe1fd882109f901962e2917480c719cc338866d017e019403185e3108a220441a8615065a036a031c7db0cc61f7c3618665082a019420680bf0cda08c4074839d0616018c0b081f9104d03a605f86650cc61f6c3ec87990f2e21ac44082e480cb19b4326865d017e0344277840d083e0b4c032866308421054136804f053603b42f18491243214ec074866f03ae130c70b40e98fba02fc068840d083e0b4c19880630cc6193432e84ef00ca178c24a84f90cca1f7c3ed87d90d0a043c06a8995132603a439d898b0a4e1c5c419410f8fba0cc43ef87db0fb21f3c4ac8b35165e2ccc5928a930a0a0b9c30d80e90b2e043c37b86ed11b50cc659880d5132103b614d80bf01a219b4206841f05a6193432e84ef09f214643ee87db18163034076866f0e2e0d92076c29b100202fc068866d081a107c16980ec8537108405f80d100ca198c336840d083e0b4c138804f04da193432e84ef0fbe1f743ed87d9082a0cc42f1884501ae03742c48491054e0a6c66d8e0f243214ec25c896b1286259c4b689690766075c39e895d05fa492c1b4895a866302fc33683310cde37941548e488663108405f80d100ca198c336840d083e0b4c138804f04da2004326865d09de13e43ee87d90ca6106c20a8739066e176c24892190a760cc41ae82fd067e0db439d885f0a4e1d921b6cb6701a626e219fcb6501a626da198c065017e0344336840d083e0b4c331826d0c9a197427788010ca61ce419b85db09224864210804f00c6199432c841b061206fc19891e70b090cc619887dd0fb220743c58c9e866f019427c86650cb2193429985850c3202fc06880650cc619b4206841f05a609b4031866508360c248f381be86631f743ec8331236a0f42198c73b0e823112031c6730ce2018a0b0c64d0cba02fc06884ef083e103416582310bc619bc0768e2b1cae163c70040ed8c9a197405f80d109de1f7460587cf0836103439c833108ae21941ae8337180e04fc17e816117de0f5c5154063817e018c33682310c9a197406884ef083e103416586650fb61f6420a80ed11020e74337830d065a036c6078c0d17f20cdc3be8e5681b702fc1188845004a083c42b891510d2036c70d84c31c95036e19f8415081a0e7421080d1009e036c280838d0986364219fcded098637e206dc231083e103406882cb0fbe1f645fe8c0116461b3406d82591bf10cde3ed87d9181e30345fc88650efa37a41fd8e1a81db02fc031866d0462199433187db0fb2178c07687990f2e21ac172c3850b6237346c48dd50116483a076c0bf0cda178c03182310c9a197406884ef01da19bc6fc84431c01018e3398062840b1f9c0064063817e034420f840d103619c403182e5017e081403180d10fbe1f743ed87d90f9e108432e864d009e19b4277866f0d2e075c70b8da508a6130c6078c0b181a2e2c594873f07aa0db40da833f110e226438b890f0ed10816031820505cb19bc6f2420580c602fc15481d78cda4602031c671040a02fc06887d90cba1934031866d09de37744228c0f0f6620046f440638cc621ac05f8025040a019413880d10cca1f7c3ee87db0cba194c326866d0d2e13bc2298063065a0bf4107873110ba20fc46985db114612440eb855323be10ec6db866b1c25075e27c8665084a14ba031c64d0cba02fc06884ef09f2198c43580650cca1f743ed87d903ae0b9419885e30986125470d85270f661cbc0318c2718221c64709433188ae2fca172c1d70aa6193432e80bf01a213bc27c866310d6009403286650fba1f6c3ec8cdb1c1e392c21d889d1146245446988ad10ba2224107820b092a0cdc19885270e5e391422b84b905ca1cf4031871918210b963ef87dd0fb6308461282e5111d115e3ee87d9181e1cf460542058ce2193432e80bf01a219b427780650fb2108420f8801009e08146ee88451bd2362422b87b301a606d44dc8d6d23ce048a102c421017e0344032866304e2013c27c88010fba1f7c34b84530ce2193432e866d09de1ce413686650fb6196420a80250552336c7078e4b1106154c2c2843b113a245445688890922125490c853b0a4e1cbc722820505fa1d960b0813c840b0a6c15382a90fbe1f743ed88710eca081406b80dd097225ac4b3888f8f3e492a102c7db0fb20814623871918810816102873d178522266ce80890bc6388c2b8847a9107) (ReplayFast.packedGroup 6 0x34a46938422919736646cb84229193484412a48c590ee216a45cc67311710ce619c876e91870cb410647c9804e1f2245ec02904192186094886091131f8c3dd8497117e10a48c7888890c3158419d88609177157441748b98476089245bc8af08f122ce29a852291570c8c184421d8a1e0872451c49708592276020803b1f25215e42b88b49133114c21548978fea23aa44ac477235a2402449c67108992246020803b1f4d22060108880911f0a6412c488b824e185a109c79b0f320fa4109437786ee13f2422c4cf10891f2625f87c89113114c41747c98f9210e2443c45f08510e061c084fc8497092c27e45cf88a610a22e5c5cb0b9e1982442c5430859220e38785328fc31f8429243478ce608fc1a382269103006c7cb487f897a49d48bd487b88a6109a43cc47b10e3190429147e78b861f9a435c10f10dd2196188852090c7010441a48618052055242fc33b0052083a42bc7f504a9213e230842a908b116c226483f88be109a41dc2a504a920e62838428906b19c48f74435897a10d2419c789080520c614f8025041d20be016843a905715442154827885610a42ce85ff0cc120860bb807a903f148440ec453103714d42154819a31a095240bc5350a41189e1c28626860f0e14183460f8e22183a40ac29f04a9204601384bf234211da407c01b0fe120362878122901316bc09c480786520802402c7870cd12006350867923d91fe608180b08fe700ac21d47eb8aba15847fa47e98b86113422784b50aa61f9e23d86410f751f8e2e187bb0fc319048dc46e98036040c00982050dd202c23e7c3850f9b1c441a8830c8f9705dc09b47c988ee1f1e22984970851164e2c985f28f5f009c3d747bd88c200d403b47438f621d0a3ddc5c322e91ebe25f843c8c8b05ec3768644840f1d1429287b10b621e72088c1dd0221077e1278206816b077c05a45a98fa616a2221c6cb088503b601580ec84fb1f4c13e41458fa6051223fc04f08fd1ea61bc92568edf1f543b741a983ba06a20d3c1dd034d1e9e3e887ba8f471f443de41e18fa61e8a08ac1e102291bd63eb86f48df31f5c37c417583be05d20b8c1df02e11e963e987a88f431f4c3d0478b8fa61e9a3c4c8df109d185e44586168eef222c415476b911620423b4c88b10111d9e469883a8ecb234c407475791a6201a39fc8f510fd1cf647a88788e77242446747379212232a398c90911091c6649188b68def239c41c46e991fa2032372c9151009191646d86448d0b2364322465991ae191230dc8d50c89100e44a84028c33224c201400d8fc2003230bc7f3001917ce3f1800c8387076c0e141c583b607120e3c1db038d084e3ec821282e71f6c0b9421d83d2087229cc1e10a7114ee3eb85f283a3078c0e841bf86f206fa092c1e90249047e0f4811e823b07a408e412383d2048a090c1e9024106c60f281b08a371f643e644fd8fba1dda0eac1e303a913c63ec87ca89d71f643e444578fb21f1a210c7db0f5d102604b8456871f027c1c743f9809e37b21eac03110f508ce11984031122242443143d18806191430b88968657100c44c889685c3125c8ff42918aba1704148800700120b5623d82cf8c821492148c55d0b820a4400591fa852315742e091a283a713c432584ea81f30b3c20482d481df022417040e98e1619a206dc039073d03160da8b28809f1a7c27e804f0d52036a05fc7171bc1013e07480bf0cba193402780c5013e1aac1fc861a809f02fc32e86530c9a031404f86ab009e13bc1ea404f817e013c70d8e0f1c2e1ecc07780c5013e4672077ce17083610341ae881f07a1031602780bf1c36383c70b87b30cb219342be8e0b0fb2197432984e71c0e175429d85c1197a35241318736809f03a40274071805a0312027c07103a61aac02780bf00e2074c355842108861964326857d0ca6175432e84e700c6107c20682d3052220c440a92050fd20aa42ae8d5480e319340e980630fba199c3ec8659013601c43ab87590c3215fa038c09b0cba02fc32681d30d56139c03187dd0fbe1a4434780ef057600e407c919500e103be06886590c9a15f40e986ab0cba02fc27380ef0656146a0e9c0e903a5186e2778614867f141432288db11ea23cc2f941d3867e193432e80bf03a613bc027809f0c2b129c248404f817e1084027851a8843194c32685d50cb215f472487f91ab10cfe0e980bf0c9a19742778653067e027c1eac5d909290cfe0e980bf081a107c169864d0cba13bc32c857d067e392c40a844305210cfe329864d0baa074c05f840d083e0b4c32e84ef0cb215f419f87e90ff203ba0e9d1d7017e018c32e864d09ce0f541b280ff0842193420681d287ab02fc06880ef0a360cfe326865d017e139c32c857d06570f541958597097a0cfa2cbce2b0aba387a19fc65d017e19342738063105e4812077c6530c9a175405f8e4b1c66388c2e0833f01dd14ee70d8e0b0fb2194c3268e070baa178c2e08ca683a70d440e940ff81360aec01c80fe80db026c03640e980c61f743ec86590c9a03a228dc65d0c9a139c71783410c9a194c2eb86590afa38bc71f88150a3636a227ec063088113e601e87668973009c8d143358f0a0cd445944578d3e0a2413744438bc612f46a843d7804e130c8fd43d58ca619343bc85d50cb215f44188dd5097a1daa1b4c7eb00190d9615d80390451)))) (q (q (ReplayFast.packedGroup 6 0x7940f3813692d71c4c297496987821ae40b9842c92cf1b0c36283c10c0b181421049618cfe11324aec2bd0cf209c4007822892b7055421e87771149254e388830a92971db410646e9824a047c17686e8925b1a843368556925315cc385852e8eab18ac1f4875509d5248e25388f09243248405580af12f9248655b80ad1295247617c8124923718b40e849198e1249da48bc4b30851245604b826d07be09ba489c6fb0cda24441f686e6922319b437d86ea877b1bec362404f809e0ef2413c04f104d172e02785ca8347013c0d1412d809e04b2487c04f16151ea602787a88cc3013c3304423809e108a483c28104d9230e027826d044a08a41408373084522a63a086d690d7009c21c48578b6212d424a4843854230023c2c78516e520a60c18ade90472ffc600877b17f5120e241866890072a740a189d68ff31c2493947ed95ca2d740c08c608fd32a4459081891639149e29385d68fbf0354069841a8b1706a429c858b10851f761c682588fb7171c8fe47d98aca0cec038478598e6060457c475b8b8e0e343ad475f86a20592065c09701951ba604d826c8cbb01041134653a3c2148a326d1e10a39190e04580e28bc71ecc38e4597806600422c7c86b01c911fe3bd8b4c883f027c1374415813e09c2206c453079712fc013919f06bd03ce020844e81e302443f440b9850a07f2034c23903f9018e24b841a809f02e43ef87db083e10542068069009e018c36186c109660a5c3af82cd059611fc07980f10021018e3ee80630cce1f7c34880b9083e01a4027840d0d320b34108869b009e0f2a2c4c093243515c62a9832d0a0312d41fd441b8126106a23fc0630fbe1f641d844438d3219a220dc85708ed0fe60da80e4875b190c12c434190ea21b2198c8750f09099e15480250415097e01a844e84631a7c33441ed8d3e0a2404b826c83bf08b42608b8a837f168c32c4159a36221ba0a8c09308ed02e603480b882172fec3be8c1c820302043fc40bf81021ba205cc3ad00c6056405c8e23017e0404334870d1c1e37740278df90e2638cc40188891b39040605f841f0fba1f7c031869108361a3c0ac846d049a02e41d68e0f1bba04046ac8e23009e37e4049865d0c9a139c33391c11c1e3774016804f1bf208ac139810b06160e1412b88690612045e8be88c28217210408b81be8203013c2f18230817f0eb40ac80b91c46013c6fc87df0c9a1f6c329841f082a10343af8dc3017e34b414b82750d861a6c2b885010bb60e745ed40bf81720eb40ac80bf0bc624246ac40bf875a02e43af8dc302b2388c3ee87df00c61a3c32e864d09ce013c3ed841f082a02fc14b84b30d8210b4484869b02a102fe3ef87db0d921094454866b1c8902e63ef80630fba1a3c22981590cba0eb432684e7009e1f6c20f84150202077c23680bf0ebe0a5c36480b9092e109445481ed097a042a0f6c3f91b6e09d4690410b8216024c23b88ad231e10e40108ce104ea33aa085cdaf0cd637f205fc7df00c61f74347815903be11b408086910456114c32e83ad0c9a139c02787db04ce07b405f825f005a0a8421c8d1d113e229404388af241a11dc1068497065a1b24360810b0cce0c2212fc7df0fb6107c20d8415081a2ea468c8cef0126008400984391136227c151918d115e017c23b847b092e02b42d886c104ae1a6c12f8de8817f07b41d687df00c61f7434784530d2208ac08081df02b211b4133804f0cba193427387db083e106c20a840d181a302c1988ba90b1e37a434d8557017d07b61d687df00c61f7434784530d2208ac08081df02b211b4133865d0c9a139c3ed847f08863034605869b0aae07b2133c7df0fb6162425e83f91ba233d46908093003e004c105885d10b21d5c8d6918d00be23cc12c8273015a1b0c8dc869b04ce0d02262c69b23d908c6118833088870fe423f858f1c35077e3ee87df00c61a4434781df08da1f7c3ed841f0836093425982950d91077e08087df0cba0eb4326815909ce1f6c25986c1085a1a6c48481df07f2352470d8823054a163a0efc65d0c9a139c02784bd02a3193420a840d11da0e740a88e0303be3592080c7dd0fbe018c348822b0d1e114c32e83ad0c9a0564273804f083e10547038df1098a36f42cb82970886162415282a11aa2375408b8039238633e40808021002a017c21c87691149110e20a804f02b2131420f8597052e09cc6f88e070fba1f7c031868f08a619741d6864d09ce241c6ea87ed19f200844848d510886022c21c882904a9242601c9194920f1f743ef80630d22107c20d82030662093408b84428b2f05642628dbd009e37c43ef865d075a193427387db0d9202e413a84b31a4902e63ef87d9017113160278df11c0e1f743ef80630d2208ac34784530fb61d7c6ea82a1005a082c42e8859243a463421d8553120e1b2436184250cce13142978596920f09cc14a88f31a4923fe17e8200817323fc05c8bd891ff16243ef87d917c21b3c5f148fd8d3a23ee04c84ad092123d6019822491e7021412a43ad80c61f7c3ec83ac91e31a74248407b801e048408f82f500f523b62fb85da91cf027400848e5808208a21f5c3eb03a9238e305843891bf114c34948db86160c241c2832d2305236625e847691af12f430648d58a8a10b2469c6a123ed23461b486f703290ef61de82e90845233e33b844c919b) (ReplayFast.packedGroup 6 0x63c0c4877f154927960f181e51692060c56e482983c6079441449d183c607940f389d10306279253acaf703022dc2539c6a507ed29c60c085f516e527c60f181e503ce27c40c089d8838f050c1b18833038d29be0f181e50f021df43c24a6d83c607943bd882990522d2a534c64f0cbe026c04f84ec94cf296401688a5087110d625e842b085a114c24b9275086929965108660902b022c40a4a63857608924efc2a50da924b6275892d0a35153635589de85e30bc409245498a9215343304a618d4a0b041384a5f811e185a52cc02d0c2d295e010843c8fcf02443f34a55811a130423d8a51115a013490380e287cf130415483e694a70f1417482968b1f163c12c429b8536171493549698d361c0c3d5879a88c325a4363425f88c2097a528c01b09821fea527c8b508f50afe31984ea85630afc158842293eb1a7c4fa499d87ba08044ce81fe8fb7024425e87db22f5293622e842a949714fc2154a498d461252523c9230c46124a22ac03b01ed03a632a864f01d2146422a85d6907b19c422f86928ca7173c21c4455907a03a42d88455096a291c29a847d0016001c21484530872194c4504a4788aa11f42164a458ac2178a41ec83d08aa11f42438a1d148607a40f2807f019120f622a847d00fe20f468f80831b1d290e52180810112343a521cd07010634da22ac69d08a929060f481e3083a102c07d80f700720b324f5c1e303ce314c5b68143150526de2a9816692ef05940b4803f0af9051e0f181e713d6051c5af4615806e03da22ac07f0c29094e337923481d3094c4bb84550cde26dc3558419082610742058a4101d22332520c0831b2e094c22a866f12ee1aac0744a3f83d2078c90a457183d2078c51f4455936e25dc129864f083207a40f18413083a102c03f85710112020c68388cd147a26342e98d3509d611546958a3f8582137407d44559a2e347c699865b0c9e106420587b3147e00dc685835d0b0a0cec22a4a3f83d2078c0f3807f01ea03dc14c84b50ab623a4475921d241a03b48b88d0b13330cb40b24571936e25dc12981e903c6079c03f8d0f010234dc51e898d1b1e361c4cc80370226059407b82990ae2059a4cccd871b1e368c32d864f083207a40f2840b06ba16146b3833b133128f60f481e3146f00ec26b80f6933315944cc80a5159d26de1298a3712ef094c03f8977011e021468781e903ca12b4064497784a6362c0418d1b07eb07a40f280bc84a7094c1fa8977012602346a149779bde022c6a643f584a607a44bb8d4d01020fd4691497784a6021c0468d0708eb07a41fac4b3136d094e12981e903ca01fc064847507e920f60f481e50191126e41e849a84a7094c03f801088eb02440438d0e87eb348c0418d9284b7078c0f383f484a7125c327865500fe16c401c802f007600dc2ed8a3b04a61aa413782710582096c6c980830512348a12dc41903d2079420e8007010e02446b38d0f1b0e339c6c78d9b247212f41268d8308ea08b44bb88ac84a728ec20c81e903c6079420e800700fe094c04380911ace343c6c38ce71b1e031c91c825b049a360c07d822d096a25dc456847484a728ec0f481e500fe364c04182531a4528ee51d8def011e364a51dc0910126362a51cc67501d120f604980851a45126e68d80871bdd073e0d381c3039e20f2247c49b091d28de0f484ad136d28d638383089467034c69d437586ea089a293c37906e2089a07ec5f70c42149a07dc0fb001e03f2518c465006a11322c3c027097e18322c1c5870c92160a517c59f0af928b627f85eb0d0928a6018816c944f009400d8eb685cb04ac1724a25895210a2511c6670cc608a41138309061a0f7c1758379063e108a510c5a50b3a113a146c293051a108a1e0c3c102e5287604e84d709211d5622886eb07521a843aa4a1b8d4613742484357807a0d5c11442398abe1482091c513024501a611c80330ce622e40ff80691433089c1f28371009d285e44f8438942b0fbc31981d4922b0a1448a4a13850e1b12508c247141b0a1c0fe4a0b8cde1fe248ac26d04de24544f447938c4a1e4c2754a078d560f941ee8414940b18bc500c3e909d527fe31789fd87c613aa096c12d0c5210ac2ce866093f710b424984290b4a188c2fb85090cc127e635589df071e113422889c58c4227124f9c2870d8d0fae31683ea93d30a1405c89e913e6080243cc5c110f127d6007826f04da07f410089ed076a27d24f9c3b513e527de352826c93eb0f7c4f9c2eb084527b6100837903f927a614280b906f208024b0c04112c1279e01c8679058e08a24f1c57b02d52786020845093bf027c24849dd8b821492472c67f11c90b562e082d4935b026c15d80390d4a19e44d6806c93af15743f349d38ba6220a1dbc271076e09b24e7c00f04d9271e12088f4938b167c0d149bb898211ea4cfc67f008208944cf8270936f0a2406549b1894a117433049ad844a267e13683dd133b0dcc4cd463184e2266c13643e788f648ec07241d18d4a0af433c863103a21a9415e86790c6225741f381d48c6318c431986f0883f1aac20f499b85de0edc211498d807226324cbc1e903ce00cc4cb475f83c6079c3af4997847201d24c9c1e903c626324c8c1e503ce3d8a4c7c39b0bb1263615d80f4930f231c290497d8116185a4bbc1e303ce463c8be843d117a051c0a689da92db)) (q (ReplayFast.packedGroup 6 0x367c6cd870d0216307c150830d06a6361a085cd9b02e60a94085417383c6366c3db87b919aa07640f3817310462d1452d8c7305b20a843cf81c71b0e0d4c61e41739b361df460e82a10352361a088c24f1b4e104c32a841d0816069c4ca80eb084204440e2878102f6366c16887b301a205ca0bdc4130caa069c07584210222369c4ca81c50f021df432d84190d3205ec66487bf09f905ee36584130caa069c07584210222369c4ca81c50f02079c3be8a85070e0e2c66a81d906de1bec66282e70a0a49240bd417382e6368a0e2c3870716367c127865b08320f4427e81c50efe1c5c66541c583c607946d18cd50cb6193c20c81e903b2104c20e840b03ce33345468b0116f6334c2f486130b360dbc0e28713119617046c9823305a2027451b849f1b1d08ce36586fb0c8a33420e2c41d081607140f38a8d19aa0764101830d04222f3402b82e30465071653c82cc8223069c07584130caa1084127841d0816044463f83631b3e196c20c84fd038904466d381a701d6367c20986550842265432d841908fe368c27e87b30f6a12643bd81108a6f1374524449983ca366c66a81d903ce31cc56f8a5d18f617a42cd86450df631da23fc24f07a310742058363867a06a4166433d8e1a29e20e2c71718f906a6386871a834f193c20584eb0c9e102c27886dd0dc248d20b9c739049e078c6d384130caa107420581e70f6203ac210817307161df45428b730c3e071442587890e6224cc92886cb059a080c1a98c5506c60cf20b9c1e303ca367c5a28ad918e60f6c30f85f50f3e07140d38848822331cc38b8c7081d71c1c07589951b4e04440d4829902e506a60f1864f0cbe06a406885370cda366c1528c1f18121ecc277867b1b4506a633681e903c634dc07d83610352307a1b0cd9b0c9e197c150873b0bde361a0d4cd9b0f6612620b9c1e51b4e093c4ca871501d604441b08387071616cc0b9839101a206a431b861f0c3a2bec6638ca70b161b8c0548d9b11e6225c36b4391883a102c165867905a105ce0f18da70cb6193c20c8413083a102c23f8b7316ea05cc1c888cb1b3619dc33a8d8f1b4615f42ae8b6a835316cc0f281c51092168c92683d10c7e13fc28287a5191a331457a86bf035202a45f245b3883a102c36c85e087a3071442686ed19aa076420e840b03ce0f445438cc705ce05ec0e386cb18ae086c16643d19b4e0e443368d9a82f70b9c0bd4391883a102c36587b3059a19f46d1436183c62d1463a861f07b60d8463782e70a0a0e440e2884d0dda1be21c8c1e3168a107420580d101aa034c6328bfb0dc60b421b0c1e515b20e445ed86bb0d7a31cc63085f5076602ac1b0439183ca2b644d383af01521ae463985f506c31e941b081a8822303ac4ca8391022219a435786b1134e2f6a1c8c0eb132a369c221824f07221df420e840b1b361ecc1e88da30ee21d641a98d87059a0a8460e86ad0cd10e4638a81e519aa2bec33485b3072233322d9c1e503d21acc35a8c8f019e01cc68743d19b3604443be87b31b4619a46cd83d10b6609443678be50d6a33121e8c24f03ca1a7451d8d9303d246e423d84970d9a331457a86b501560f422d9c24f0d3a28ec20e840b116a1fd412a85b3059a1c6e1a9830c8b6709cc0f281e9183a2b1c35980a907a1044663a8c6f0cd21a7434c8d931b361b3c366858881d726541278da70832104c20e840b0e0e03ac6c3871b108618443bd85b313920444334869d0d32364c6cd82cd0b820a8453d8bfe9393361c127841d08161bec6cd82cd05422722088c66303c607946c38995049e369c327865f083a102c53e8d9b059a0a843dc87b317fa2c8c5ff8abf1b461414366867b17f2139c27780d1013a044424980a90d7e2f3a53ec66323ed16ce0f28da70832104c20e840b0bd216cc56f8a7b82e6232a4e4cbff0d761ae44d38bce908729e4421464585ce141432248439b0e093c20e840b1b360b34421471b81d6361c6d38707049e196c32784190826107420587811392232c2e08d930d3a19a453d8d9b059a0a841fb86711b461c6c6c74a7b8d3a47da4e4cda70efe1e040758707082605cc4e48a798d3247da4e4cd87049e10742058d9b059a0a8461440eb9b4e1c1c07584190826107420588cb0b82364c34e8b2693871ecc3a249c18d3a02642568492934f09cc0f481e5019e343c05680a915a526566d381e9082619544d3892d08421c1c20986551b4e07a44d3892d0842093c20c841d081605cc46585c11b261a7433491f707ee19cc6cd8da31b0e0b3415087b31329269e6d381e9082619544d189c30efa270421089a58e0e0c941854173861605cc298492d925a1dfc3bd89a6925b26943c089c88e7702740f481e3053203ec07a84dd0072366c1508d868a73091c0fe42cf859e11e224cc66f1b4511fe23f877f0efa2dd223fc47f168906ee14c81e903c612d40dd440381f634da1e8c0cf1a1d06ee07d81ba834f49340d341bb81ae34da0b8c1bb0a0a0b9c1e88403033e158c24c8539036a05c20ddc2e7037502d6173859b06de0ecc05a81bb837606e4201849902e102d61d985f50a0a0b9c2cd836f07a206dc05a472783c62d140f283db07a606ac3428c3c82eb0dac0ba46858cb6193c205874d125a0dda247c7150edd04f63948727027905d602b82e3091e05d22b3c6850e76159a53bc1e303ca) (q (ReplayFast.packedGroup 6 0x168c376878b0a7617c457a87ed0d121af40fe41c7816a104c32a810b084201b432d864f0832078c0f2840b038e29dc0c4818f154a0e9c2f387170f162a8c48f84fd246e1ce419e84f1035618441e787a6838f02d433584130caa042c210806d0cb6106420e840b10521c5c4f284fd038e0d846e443638d7a10a21b0c4190cb613f433792350d3a38b42e18e3d11aa1adc0fe868d0a8a10aa119c6992469071e337806d0c9e078c0f2840b14da06ac0ddc4f10e8e110a05ac10b1ca2104c32a842100da193c0f481e303ca102c05a869d0d3e1a647128dfb09e2171c1c681ab15b2268c63983b30bea1e9449386ed0a7631bc35886af0a16033c0548d2e816b042c728806d0c9e078c0f2840b016a13c472081ab0f66094c72640b59ca233742098655084201b432d864f083207a40f181d903ca102c0f386fb23ee1c3438984eb09fa38d40d585c514de31bc6388b4515b2296c4d180b518e5042e327840b0d3604bc388879d0a3619b48f640c183c6079453a406d80da25a40f280c11a1e367c0f481bb0216033a0ddc0c10966343a085c295021505ee04c8492818301b4388806d0d361e74060864f081606ec036869b02f603020ddc5590a3505ee33e8668818305ec6c3806d12d2367c34d80c1094e071c03f848d1b1612d41b1823282f7361c03689690d36196c20c8d93010e06ec6c5836102f611dc45688b5231e45f43fa836d08360e1c40a82a11a6e366c27186fb0cda24646c784fd005a46121b6c69b04e609d46c181fd0456091c673801f04160a641508d9b0df647dc0d487870d8505ee6c981bb1b16361c036836d04e612d434d841d08160f4416686fb0cda05ec37343d1896a07a40f180fb122234dc2608d9a86db12d41e8808700da25a46cf838710d245f43358d8306da07f411582470416007c67343d183d2078c14c829f08050e1e0f481e3102a095469b829901f50db6036869b06da1afc388879a86db12d434d836c86c3364c0dd8d8b010e01b434d849706c60d8425a836d8852117c6c784bd1b361bec33691f70d821e1c373436384e609d43628d8303fa1a2c2144361892e362c6c382338ffe339c00f869b0852114c22f8d8f0872227c8c6825505320a846cd86fb23ee06a43c386c0838f19ac6c1828703fa10a434586c4837701b4505806d12d2367c34d864f08161c443ce851b0d3619ac6c182870df619b40bdc8050d8501ce38483f280db01b40dd8d8680db078c6d3817b1b46193c20584eb00e6362c34f81e90cbe01b469b81c7053210540d48d9b09da1ecc119836c838f01cc6c5869f00da193c205817b09d6071c15e81a8838f079469b864f081605ec2758da300e6362c2048d0f1b4e07a432f8d9b0f6608cc2ad88e9235a071c6c984ed06be26e40558aea846712d4260838f1b2506ee327840b02f613ac0f180731b16369c32d841903d2104c20e83611a6e026c5308d9b046612d41c781bb01ee364c2e080370076232c38985850a6508ce0398d8b0d3e026c13782871b06369c0bd8da314c2366c13882990812343c119855b11d246b420c8413083a102c043847b08ee17043358497119622146cf43618406193c205817b09d601cc6c5869f1b4e071c1b083630cca1a7c15491f71b350d8e3328da323ee364c068864f0cbe10742058d9b05a613b43d984c1181d0d866d381c71b26102c0398d8b0d3e1064209841d06c2170422088ca86c305ec327840b09d60d8414c82a90352366a1b0c0d1038e364c01280731b161024687808102f6080c327840b09d61a7c20e83611b060a1c13582d3040207f4115820b10ba46b423d8479096a125c23086e686c301cc6c5866b04621c1c6cf41c780e6071c6c542d98e1a08c20bdc33d02f5071e34f809f018105ee0398d8b0d3e193c2058d9b09e205ec0dd8a69038e08ce0608d92838f01cc6c5869f1b36193c20584f102f606ec534826f050e360c32f847109ce19ec19981c58cd6367a0ddc1e300e6362c2048d0f1b4e07a41c78d930376130425e8d371b1e026c22a41bb83d207944da8ca718ca2ba43be80a9015632945ef86bf190d05ee20581e31b3606ec14c80731b161a7c6d3841903d2104c20e81e7038a34dc04d806d04de361c1438d83038e364c2e088cb0e1605ec07b8a3f006e00ec673824d0a66359c6c7822d0aa612f45048b1102860fea0bdc64f0cbe05ec27341c780e6362c34f809b018107166d3864f081613c40dd80731b161024687869f03d2104c32a841d01a20b4c33e83330842367c496810319ce265c08541bb80e6362c34f8da70832104c20e840b082a09c46c9809b1a6e0cf46cd8a690982069c2e0925b1195069e0f481e316c226d40698c088223008c3fd4073822201cc327840b034e13ac0d4c6990df60ff20d3c33d00e505ce33a8332821719ac6c140eb8cea110a039c1111b4e193c2098655081613c44ca80eb0842042c03981a710461e040b941a79b36193c20c81e903c6104c32f841d08160a9469b80fb0e76364c27385c1119605ee385926c80e7366c6d187b300e605ce411877f185101ce0f181e51b36368c3d9824f083207a4209841d081606ec15282a11a6e361c07d873b00720d846c98a3b045203d411285c1065a02544658d0f0e2614cc185855310821d1403988948217367c6cd865b0832042c6d184fd0f66332c38b8ccc8217) (ReplayFast.packedGroup 6 0x30614a81fc816b0b0407d406d80da07a40f181d903ca079c05a871512d2042c08a80c10faa05140c78b4514b6268c09e859b0356187c0b883af075606841d98bdb185a31cc39686bf18d631840838a2c82e304540f1818f168a079403680b512d204f40d583db021603040f38a5b06de166c0f489a30faa1c540ec817117b60b7c3f24171822a063c0ec806d03c62d140f489a3028a079c52d810b01821f541b781e5016a25a409e81ab07b6166c0b88c6f0c3e1c5435d86bd02ea31842fa87a509fe06fa0c7c1450216045406080b50e2a01b44f8859b06de063c2d48174831f01b408a81d9021603040a283a513e20dbc0f481e3030225940f280b512d204f40d583cf031e067c3ea86b90d762d743f480cf01560b7c69a8619071a1cf413d418f8faa0b9c28281c0828b042c08a80c10faa02d44b4871500da07a40f181d903ca079c56c895113b22a7c2cd836f027a06ac30f814507460e9c1d08ab915f22b3435f872d15ca2bb419c8a2c828b063c0f181e5022a2a7c03680b512d204f40d5861f15b20f3408580c103ce27641b7859b03d225443ea871503b2067416f82e7028a2ae40cf81750d7a078457285a309fe17c432c419d8faa07643f2418f83c6079403680b512d2045409e81ab15b22a7c1e6810b0182079c4ec836f0b361f5438a81d9071229bc3f2814583ca07a44a88ad900da0b7c1738ab90d76067a09ec64f0816051208ac0b512d201b432781e303ca102c08a813d0f0206ac0a2c4f109d61c04075413d80da04540c481e303ce07940c789cb02162a8c1b7859b0faa07a44a180b512d21c5432781d9081604f454c84ff0bca1dbc485890d0dda237429d8611154206ac37d84f0827b078c0f381e513962a8c1b7859b0e2a1dbc0f281e903c6250c482890b0b461bb40ce8aa50d7214ec5504115821602d438a806d03d207944e889e50b360dbc08a8949027a0514569876f120a242c2d186ed0a762b6c35c8829033b179c3d0414583c6079454a861303d225244e8836f0b361f540ec84ff0bca215209ec1e303ca045454a861303d2252403689d1021627941b7859b0faa02d438a81d90b7204f456984ff10a904f603685b903c6079408a8a950c2607a44a489d1021627942cd87d5016a1c540ec813d120a24342d188dd0a0a2b6c35c86bd105206bc3d2413d80da274408589e506de166c24780b4822b01b44e8810b13ca0dbc2cd87d503d2078c0ec81830bd2257c08a8829027a171c2df814516821ae419f8b46828b13fc05586590e32127209ec1e303d2257c05a89690e2a01b40f2876f12161bb429d8b470d721aec0678b410fd202b469a411580da274408589e506de166c05a87150b51042e05a89690e2a01b40f181e5021606744e8813d030617a40a281ab022a20a453687a1124a1cdc2a88b430b2a14f209ec06d033a25a438a81e303ca079c0a281ab027a078c0f28a9507b6184c0f4894913a2079c4148a6d0bce1e8448f8927246e1bb43d387a30e721b2c29d8adb0d121a1c0e38aac833b25a438a806d03d2078c0f281e70312063c4a189cb028a06ac3c08611079e045455283a703c2247c49392370dda1e9c3d187390d9614ec55086890d0e071c547411583ce079409e410b816a25a4036864f03d2078c0f2840b022a27c40ce819f0fae042c27581ab079e09f44a882e70a7606ec47c88ef0b4608d41d383a103f22be213ec7d700da27c438a81e903c607640c083a512ca0b9c29d88f911de0cac2d1836716721ca40ba8a710f4908d638a81d903ca07841958af906ce07e63948acc8377078c0f2806d12d205140d58a9f079a27c438a81d9071229bc3948acd06ce238459b8312833b045405a89690ee206720cfc1e303ca2bd40c08b6e833b078c0f2806d0c9e102c27581ab13e207a40f386fb0d121a1c03e819d0376015c02e89aa833b078c0f28ab103022c5a08ac0b512d201b40f181e5028a06ac08a8c6f0ee207e208ac1e3168a079403680b512d205140d5861f0fa21c9c0f489a303ce296c56c81d905ce141429d88f711f2158c0ce8bad0d1a317c02c8599022a067c46e419d80ae0dac08a819d065507e60f489a303ce296c37d86890d0e2eb40e3c07d00ae06ee6828d010f6633f20a2c64f081613c4275874b0d320cca085c771016b01b432d841903d2078c0ec81e50826195420e840b03ce042c21080b50cd6071c0ba87d30e2e1c8406084fd028a19bc6e4879f03762b6452d89a30e4e30b411a8bad0e1a1a34334830d122e1a7c3428d13108206ac054850a8377106432d84fd00da078c0f28a6f03561d343a3830c818301b40608c70828b02d42098655021610840e381750e421f4c335806d03d2078c0ec81e503ce06ec0d5814515b2296c4d18727185a0ecc11a8bad0d1a091c0fc8c5f00b2341211ac2e300ae0dac30c8529046907e60f489a303ca2b640ba868d0d1207e462f8c6f0a16140c054827c828b078c0f2806d0216104c32a8421037606ac53781448377106432d84fd0cde193c20581ba828b106432d84fd0e72104c32a810b0842071c0ba87d300da193c0f181e508160cf42788145035505d603681e303ca1e120a2c3cf00da27c40f481e303b20e9c1b0818114e205144b2891f124e48dc37687a70a7618e45b781750d122c5a1b0c06d03d2078c0f28951153e187c3d3892f1262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c341a9867d0ec1244e45689118902156a2fcc4b5124515362ec85f90a99243633686f092171c4c18449058d3e09c247cc70d0619182630481b091ef088c1108663139d0be617c812091df0e5c1cd84ea91db267418548e18df6180636286c1078a180421048df8bee1674310866091b7236c21547838b821e0a46ec7bb0c82162a46dc42d138a14c2464c29f054a43ca461c5c503711ee604087b8866f0aa419b48b99e760cda44bc24716a91e860d980e48a53229446385288d6b04ac3d044b9811a12e210dc0270d69067e10d819e87cf02341f342d78ce20b5a161c09b0585186633e86188be319e42f8458f8d4a163a2f0c08d0bc118de354863687431a741d044ff8ce2097a1a3c67b09fd0ce61a3803906711d7e01e875e8347118c0d147978f561e5a32cc4d5119d0b0e33e803905760ce432c82c28603135418048958cde08c2445c4b509190afe34e82be874f010415d833901361a7c1d34729812e1ca2442c4b506c121c66dd865103610e1e04d826e85870e1c15d82c30c611f4e12381fe8df300ec37c42bf813a0afa36ac6d50fa5215e3d5928690ab1bec347484d8d521eac14486c690971eac3614849897a0f423e9c02d231e45f421c87d305d11e3e24a878f0dcd211619d88308dd300ac37447f98cfa1fe2421c69f0d3a429a161c359058608a2420c69f0d3a441a2dcc5c1097a16e23bbc29903511cb63bb920d0e5920a611586928dd3024418886e8904715742f14819858e0d82399c6730e65204638087710e5d055e0478156901b1c343379230900f171489c480590ba099a16fc56105bd1fce2e191aa8fdb06d414d47e98c56115a16fc33b05bd17262e485208fcb1c1c33447dd8b8a0e343ebc7b307591f5614c87548fa708ac46f47d187de146a36ac6f30da90f3e37d83ce8aaf1a6c2ab47c984e61b123dfc02501121ee63b691d485bf17044e182df0a491b2634586c88f6f021477d47b5812202247e547a58cd63b9a3d1c66b22cd1e862e188710b151e7e15282588f2741fc0468f908f17024c23d478991d61b5a3c2c01b1d851e0614382008eff0234528477d8b8643c23bdc96704011dd615088188edf21741064755811e1f7239fc38d242d1cb642f872d10c11ade196816885af118c3ba868e855b022c35b41b98112008c0da871506d106de2b0802910c2217c19d80650e8a06dc0da81b9041a1e8c16b89310e7e0ab2396c0d90c2d0a0e14188068e531ca4396474d850a08023a5c71124c11cf62e384788e771a9c8f647378e2249ca399c8b9047607fc50c81fc8e630cec106472d8d4a2452394c2850bb90f3e27182c7079e279a077c4c101dd1c9e04791770052484235bc0250d6d03be15280ee8e43138426886608e37130489d471981063bea35bc7f10d6d1c5e01182a511911a1601186848e2b1bdc0cc42dfa3ca240215fc2df057d1be626b82df13f11276011897c857f287426b8961093a0afa2c5c0910b151bb604884bf0d22293a25cc4bf09711ba62af87ba886710cc3dd46e3a33e11da370c8b511b11b660cd81948d9f02047c146cd8bea47cc11c46cb81021fc235dc02b09860a940da84028d7300b40108eba8d6f21bc40a46b5854a130c3fe46b1804e02243f846ad8f621b5a348c0270d091a1e8fc85208d0b022430b4659869208a2322c32d02a918fe2af924f0be918e62ae843a893f157c24f45fb805617ea31bc39b04dd123e2e18091091d18661a983648c23157c015843c8bf7157c8fc82388a7b0d4c114451f8b8614f4463851e8beb157c3f945f1857a08a22f7c55d0879179e21189d50cb615fa2f2c62311d9178604980911f0d177e1aa816a818f031c40680cc8bbb07940f480c68b7f04a42dcc55f005647ea2d9c4910c4617622d4c23f0445168e1a982228b370f94027449f8056127a2ccc1e703ca04d22cac3ed09e1163e15e83b687ff170c1ff458b8b8611e211cc1290471161e1a983088af70d441844563871a45da2acc5f70bfe124a29ec091111514a621e88570a49142e2e180912391141609581291ee113fe2bd803f089d127e04881270b2512764e28494893304a4015855f14be261a247c3110a4511fe34f88c288c30a8446d4455811a1f22220c01b14a9067e1b9819e882b02342c344038116163a1fec02b12b50f4604889d6879f19dc3aa429b82560a6a1e6c3df13d10ece22d89b0874f267c47243a593f612421d1c08d102106fe33681be8377141c0dd43a1894e291a080c01302010e26350891885e30bc437443878072298a1b7c7130a650db60138a2686d711ac5254367850e27d21b0c69912210d1e4d689e6867f1a6448943398136264a195c09b13190c4e352895c85d300b4105421f8e26087a173c6771089070635581c0828b00f40a242e38136298212dc03f04b50b7e04e8a3c857f19fc4f042b18ce228c213ec3ef057d03ce33f80f280d3265c034427b8a2a247211ac3e30f2507e6355841483c31c4c18641d9807a0d1a0e3c7130615070604f8492837f1bec34841bb8a1210a20d7c543085506ae26182a907f506861c982b0833f199433183e505d60b34169842301360e4c18587a904dd06762ef86470bb9063e33c803d056a08a20bac00f02ee0f5448d816482e31b5c3778858828b19f41ad8228827b1c341aa8308822b1c1c399410b8bf61082083c2e90595) (ReplayFast.packedGroup 6 0x1a9c06b849484a3015c03681e303ce044e0b1816481af272433440a983d2078c20e840b006e027408980f709ba1d7c166405783d2078c20e840b0ebe28dc02b8037013a044c4e280f680af28b43af81e303ce015c2a9816902ce0d5401f80a91bae378c2ae8dce8153079c0f180570aa6059c018803f02d20d54196875f146e02a41fa820901ae37fc2ae8dea8413357c2ae8d4681af03a406b416385fa166206bc1e703c6154c0b38031007e00640b48355065a035c6808d331b4620c442e80130f31035e2ae88311a3e33cc6c7885d002604ac36540a9883a102c16580e903d207946f98d5319f60a7c4188859231a096405e80a881a7040c13a897a815310640f481e303ca104c20e840b1aa62334465829f0206251c0c0895880af28dc0f3865b0c9e078c02b832d12ee02a40b240ad845a07da02bca3700ae1a04054c00f0e1a02a422484870cd102a6337848311e1015e51b81e903ca02f420e841300ae264414b405783ce196c32781e312ee1074205875f059628dc0f481e500ae34fc68b80a908fa122400891e702c633b4081894f130202bc4d740a98ebe07a40f180a9090a00448f3816319da262c08188471365015e51e81e70cb6193c0f18977083a102c3af82cb146e16c402b8167002215f4242848b091202b46a98d431a6e45d445f917d10fa1d143d880d30542355c33b86f081a707a40f3820f0412007c115807519c502b60548d271a36343c41887c122e902a60f481e303ca02b420080d317a202a456040d381a6035c5ac4057883a102c3af82cb146e07a40f181e5007e00c40b180571a86346c678898b0206211c4a78981136602bc23e89ae80af07a41fd8d471a0e338c4c580571302094413a89a111fe34ea02bc1e7147e287c02c805700e128fe0f2825104ea02a469d88ff15ad262e0f481e5158a262c0548bd487f707a40f181e5053e2b14595898b17aa035405483fb1a3d28f63af8e391bfe378c6af883110ba47942d891751b4528de3278655145a175a518c9911b7d276628e853512d9140601b81e903c6044c28080f69133226421d49cb9396485a4d4c9d91ba5151e0f481e70a8d24860f481e512422b8c4d480a917b928b60f281e70a8a04da513c4a70851287692380e294331af434949f193e238d2504c22d1b0527ee25e86e293eb1a9c1f949f399c6130c67e43338d360cca4f8c66b1b7d275e22f834692ff07a40f3846d00ed250e01881668ae734042b98cfa8d03078c0f389d6815b07a40f18681015a250c057895701ba25ea4a1c1e903c607944a380dd128502b60f181e5015a03540558a908d0325340558680929b07a40f2897f015e25324f4c70923e1279626082a50ab5278e2af85651c71278633c844281d71c2c07549d9897e34fa4ebc35502c9273e40a89cba2fe20c2350c6a10e1e47da4d1c71111a5140614c85008d6f00b40f181e7231e45f421e91710aa61ada340c1e303ca2b0c0698a9a8a8f00c403b41c58e221a6c11b4095932202520a3cdd31bae170c6c3409583d20794209841d052e273c48b842d0192003c04a89b11346275422f841d08321a6c3348673049a0e44327865f09d201cc3408a790b5a1eac0e281471c4237dc67e8e0d1bb612fc14f89d6828f0714327865f09d2151c0a341c5939634ea0a3c1c50cb6193c0f181e7028e059c2a2857c93af07a40f38a2b1312015c5c541478cb6193c20c840b0b0a0d740a38d6b0cd635ea0a3c1b5028d07160e28d82828f078c0a38b3a93ab11b448b45478986274470241a783d2078c2a381a693a312f42608d4682b3056412a49b18c9e19542ed89b0939f107420984b3052d272e3358d5a921b19cc118461583d2078c30a41b9824e06e211ac6ab03f2243429682348893193c32f84490cea13ba4e4c64f0cbe19c433684ee918704a446149c589ba0b324dcc29f05d126c6036841308160e724d6d21102ad26ae6eb8df31c6235cc3938d96934f16c41c2806c9347193c209865508161c4438985d5073a01b24cfc0f501f600ec273441b854212f420d49978a96153c3304995807e278a4c9c70d0611239e01788e6931b0f8c1ce48ab8e0e22aa4c3d1e504710c5e18b81fe92d318a42c048098b4e202208ac551022925960ff899b040116ae2d583768b4719f42d1495f8cfa0d4c4aec22705d608a2497c3bb0739161e386858685eb00f4497412585ea04924adcfa51f5212f47d14953806205924a8c39512a5201e4a8906f100e44c24a8c9512282171c83849518b86170483c49498df619b43494647813200420eac1d50c8e06c2482c3c3052d0be617c86968a2b0f941ee8904832b170c0ca42f98a2a0be2476c0250d961dba191c707064623b2365c0250d95206e40d82388beb08e440e85f482bb0574008479982561fc231bc2a10415166e1b886370b36498a1abc7ab0d3625a43cc86250bee175a1a2c34506320c22162c2c506ad0d6e1ad803d044d24ce09a81390c0606c2498c707061524be2bd83510cca089a15ac2b5047a088a496cf8d1f96171c7eb49299252413c82485c1208d24a65a885c70b8a42f2493c7eb0abe42e2492ca6509dd247e355809f072e0ae4138477d8efa43e482b85c721d11df63be85c50b8241523bec77d20bd14c63898530923b1a7c4f9491b86aa1d8248cc9290ae60d5409e813102d115362a6819c922b)) (q (ReplayFast.packedGroup 6 0xe6c11aca2d0bb102a6022875f08321074054820b9322093206bc6ab101a0e3c4bb830301ad02a605480570c9e10640f481e303ca104c32a841d0816082c4a289550302060c4b98975073617642ed89190e261aac4778979132237146e487b323ee3702105c0710412078c0f281e700b227344ed817f132236cc08980ad146502a602280710ebe10640f2841d03ce07ac116824d015203a41058059139a061c507420b81d207a40f28945030e25d2054c071045a10743af8419008a07ac126820900ae193c0f481e303ca19541058059128a25543f88181030625cc05489748417015c32781e303ca19540f389cd13b61fc40c081831406283c054c39b0bb61aac04f80a88413078c0f281e7041201644e6817d13b508260f481e303ca25140be8954815b078c0f382348153015c32d864f03c6079c429885d041a082c196829904da09cc0fb830f027a242c4bb407180ae11d420e875f083202a40228991049a01c40f481e303ca02b4068801b1486082413c8d1f1b9e0a8c6d98103045a017c4a289550dca05f42f94279841202b40688a430152006c4c8875f0832078c209841d0816079c12d803f02ca0cb413c88cd1a2e344c095822d002a252a13cc0ad0152040c00981e303ce00fc0b2832d02ce154c12d820900ae0344521801b13221d7c15582a71bae04ac1b4831523c216c40828278854f08b415342ab83ce078c01f81670aa6096c02b8dbf02560c542d885c500da0e6c6e342a785560832104c0a9015a006c4c880710ebe078c0f38d871b1e343c1538d83007e040c116816500be0cb43ab876e815b01c41048d8f015a34da104c65b0c9e078c0f38209006e1a040b380ad075d08264c880a900e21d7c0f181e71a8e290c6838d3f1a76096c01f8013003e08b46a981650f320cb43b74105873601b2056c03f073e015a054c0710cb6193c0f181e7015233cc0188681075e059a054c071041202b402b803f0022026c03f810503ce078c0b3855304b61d7c6738cfb19da33dc671812b0b8602a2104c99104120a8c0568cdf002e33a2151cd1f002e36ca104c47500ad02b6232854680e3079c056865b0c9e078c038832d145a25da038c2090ebe01c45168dd680e308240f181e700e2154c0b3803707f6079c0f180710aa6059c01b800f05460084104875f083a102c20088a5087212d425f84c3086e0b4c02b86a503ce078c0b491f705fe166221bc20900ae193c32a9263145a17647188a491c3910060f381e302ce003c0b480570c9e1954906917123b60a64116926314620dbc2ed816303f101c6151820900e208b45168a3087f728b46a943af945a15f2151c209015a10bc516829c846b00dc4db8234853b196c32781e303ce15f44a18cfa84a31a948fb423580ae078c0f38037013626642804209815a10bc3af865b0c9e078c0f385190afa25dc0b3832d006208246c38ce71b4615741d580708413079c0f1865b085e193c05685190afa059c01b801912ee0cb43af80570256094414e855d0412378c04482a30be6299c8be84b5097e130c8b88e291c8e0a6411a838e854707a40f28013002a34cc91c8dc4853b094409581e703c6196c217864f015a14642be8167006e00640078977065a1d7c02b843b114222948f08877241a0a7438886a90736498c1038299041e378a128c1e703c6196c217864f015a14642be81670062003c4bb832d0ebe015c6768d010aba22ec45088a523c2483403291711e8e3412056c05703c6079c39c83550e1a05a44a9830d0aa60e6c12888a123c202b4673857300ca3412056c1e3123204f40568991064a27c2056c1e31232079c1aa81690aa6015c386830d0736094445091e104f2226c42882a3114a1a0401b8019001e04f4187829d1a6e0a9c0568d0f0206017c1d5c991141102b6153805703d2079491c85dd1b0609cc05642a780ae07a40f28013002a343c91c8d82853b07a40f2812b00ca358c3488013002a34d491c8dc684f31d7c6c38dd700ca379a128c64f0caa015c0f1891906aa1c34186839b0bb2079c0b485530d0200dc00c875f086e20bc25a838f1351073e8b8802d04f1044e016876d05d1040626087f281470b04273405780ae01b40f181e70146003c08940a9804a0c52051c75f014602a404a805700da0e1408085dd1a3e345c6918d1b04a246746834101807e0042051c05700da028c0f181e7006e044a069c30314f1028e05480a30936264404a805700da0e1409f841903c6079420e840b07ea034c6718d3b1a861d7c00982750596093469f8257045a007c437886717062c0c5548b7d0fe22144309818d0bd20a740fb83ab039d034e1fa89910152025402b813f083207a40f181e508261074205875f059609340698ba919e236b4116810312ea25144aa897112de17a41d781830c260a9c0e740d3883a264420c83f50ebe093420582cb07f602a4051849b012a015c036838503d2079c0698dab19d2094414f81031b6625c449e805d08be2612069c1e903c6079413a825710de1d940698ced053e25ec58d8ab301561f7a069c2750c9e07a40f1865f03ce040c069810112ae24ec4b780dd092e253402e84e908be24821fdc991015202540f4841d081637bc6a68db90ebe0b2c6e9829f01a633dc1fac46d0a8d094625f829f242e1adc43440a980ae01b4209840b01520944007839d0e22) (q (ReplayFast.packedGroup 6 0x79c3de8ce7003a082c14c817f1b0e0d4c47240fd814601c406780a7008e196c32781e90caa079c07e83fb0bae3874036838901220e141cd8df313560d4c11c857f0f7a23941348cfa880319ec39d43fb819e1c344fa42cd811e020c521805b1a3503f638680cf13ea03f212dc00f00ed03f60518071019e193c0f481e30cbe195420e840b0bae01b41c2839b14760e2412d867d0cf60b3427380fb01fa35346f78e210d76381212dc06d07360e1405380a3008e196c32781e903ce096c6f78e210e4e374c1a982390afe1ef44728cf704d30a6400e820a84b701b41cd8385014e028c32781e90cbe079c2e18269096a139c27687bd00760fec2c4825b053200a400e853d19d90fee05380a319e200743fd426980da0e6c023865b0c9e07a40f1841d081603f452080fb001e0b3411c815b0afd08e6386891503731e4459340fd814601b41c280a70b8606e402384190826107420582d11a86355c3938d3f06a623942f389d11a8e157c64b40cf8e1a029c051864f03d2104c32f840b03ce28b40388169070a0e74296866f246a48c41328269047213b407e82a71aa635343748d470f7a033c28582e1091d03f66d38d971b2603f469b43f58146157c0f481e5017a0e3c69a84b50b8a47ea1d7c4bd0fdd0eae253869d0d810e7e2e08478868f029c1a382a7012235321a3cd93011a34da151c0a30056007467940a7814e07940f480bd012b12cc04a42398c9e07a40f1865f133d029e05181e903ce264411c8017002633a451687bd12fe36fc151802f014e34ec0da8d828473264405180470cb6193c20c81e903c6104c20e840b03ce344c00a8cdf145a1ef44bf8445006611b446682a30afe00bc29a8d1700fa157c683822b0bf608e442388bf22fa0ba2169c5350d99029e05180470cb6193c217855f0afe07a40f181e512c6029c54e40f38ce2011c32d864f0832107427e85810d2a13fc079824c83271ecc4f540cf814607a40f18029003a033c1958cec819f0b4c05140a58146157c09481e903ca12d423e85fd15e202944de40bf84ea02fa064c0a300460da437b8192815f02bc0cb409583d2079406780c9012e02520e0c12700521c9c15085f3070a17b20c9c1b50326269c0e042d3803a008c67142ab9a9a171c6b142a781460aac70e82a71c790aae05181b91186170c71642a78b8e06e214ec55f062903d632784130caa102c0b485d901e909e604e8a1a84b707a40f18617041622d414c847b096a03ea106c5610629082e3f8919084131a6492241c1804606d446841a7896a18320bfcd8b0542366a0b4c06d0c9e19542ec40fd8c9e195428c85c10baa069a07bc8b9040903d60e0839c81af148c21c80d58a6a21ea051c047014635ec056c3250b31028e02389910cd635aa038c129024e365a02dca0b03d2078c19584190816011c1ae80578e220e6c186404b808e359c2b28da28093193c0f481e30cbe03dc05180f4808f016c024804b004a011c038845300ae026c2a38ce280b701c4229854703ce078c025801902ce154c024802d004a011c6738ce319e6185426b825b096a33dc3f38cfa8097011c02b864f03c619540f3804b06aa2464340870d132a05a44a9830d19f6003c01b8cf30aa6339c1cd812b19c6176468285c523f612d44f984bf00b5012e02b804b073601b4056807108a6015c0f181e7001e027c0b380fd085502b63af805724c610742058011006e0b4c02b80a98e220942025c04700e2114c32786550096151c682823500e2114c2a3804703ce078c0b3803719c600fc6798d0119ce07a41b7829d0b8a487c2ae8b6b01aa26f2025c65b0c9e012c01f83ae80b7292467b404b8aa6011c03884530096151c680404b83c6079c0b2805b00960cb4327840b09d601240548777041d02a602b86a5008e21748f283f519ce34140328cfb0e2647da02dc1e303ce0594196804700e2114c02d885b10ee270c2a38d0480b7078c0f38165065a0124023807108a6015c0f4820d23aa083c115829900fa338c04d80f48097011c03884530a8e33f2024c75f0159011e038875f03d2079c022805b0092012c0238021003e24e413c8dce80b71d7c054805b015b01c422989911b5620ac3358dde81530114038875f083207a420e81e700a6014402a820b1271016e02d80ad075602a2056c0710ebe015c32781e90cbe107420581e70e26096c6c780ad1a6e09446cd84ef05a6130c1548a2b00b22622054c05b00ae196c32781e303ce05fc6c780ad01ae02a44bb81818e1a2252054cd97065a0d548ed8da310ba15748f280a881af015c6cb865b0c9e078c0f385b100da0e6c6d385c101ae364a0bfc0571b2e01c422981e303ce00fc1a3816702ca368c2a9832d041a217442d91e510ee1d1405485b100da0e6c6d387b30b82366c32c8d92815327646cb405b808a01c40f181e70152096c01f8165065a016c13c8209054e060402c817f13b50a9e0f481e503ce251402c89cc84f3078c0f3803f02ca096c3af80570c9e106432a841d049a19c439b85d900da0bf48e841818152096c02d81e303ce00fc0b2832d008a1d7c20c81e9083a06041058954830305f40bfc17f1295016e03880570c9e07a40f181e50caa079c02d805d126a24dc0c181811282263c49f40a980e2015c32781e903c6079432a81e70152016c02e8935126e060c0c08941127e) (ReplayFast.packedGroup 6 0xd9e29785e50a650d76382854305990d1e207837912650cae2ce857c859b0b342974323885a10ac24b840c859f482c174402f805e0c8a166c02f11b50aae0178996854f00bc2cd42a3805e237a146c02f12c909a60178924834700bc0d14239805e1cca11ac02f0e41067e017819e83f700bc2a441a1805e06820f4c02f0519079e017836683cb00bc4ce41e3805e288a0d3c02f0c61064e017899a830f00bc1e6412d805e04b20c1c02f076505fe01789f882d300bc1d24163805e11fa027c02f009d051e0178826828700bc2e54141805e243a09bc02f03f503f601787a881eb00bc33040f3805e108a06ec02f01d2056c024800f01b903a622d84a10851037646f8494819f129c007892310e610a2064c4a7107d02f626b8922816b170416740ad8252217c3e0852081570d5447c40a7813a14da052c1fd03fe10a421586bd0d261a5c33785a70e560df427e40a38dde463426182a513be095437987c8812b02741d0407187821b22036c0270c1621aa02dc55d074501661aa8a28809719f491a40498ce248f2023c617116a11ec06e820a805f029c05180470cb6193c32a81e7019e03cc2c2805b0096176c036838506de01c40178e151b1e386470288071c1202442b0829b062a050453f402f8146193c32a805b0096176c067865b008e03cc2c2806d06de01c41c289b1014e07a40f1802b13c600bc6d38da31b26365c2e082910bc60c5425a8d9b016a0d1a017c64f0caa016c02585db019e196c02380f30b0a01b41b780a313c6078c0f3802f14fe2dac0a18163189500be02580f30c9e195402d85db019e196c0238585081601b41b78385014e0a9c05189e3136210640f481e303ca079c155832b06ba00bc4018ace805f012c079864f0caa016c2ed80cf0cb6011c2c2840b00da0dbc1c280a7054e0aac4d8809b009200bc0f481e30656051c20c835d0146278c03881e7030e060c0bf8b3d13de258c02c833b1a01012e51680cf03ca07a405e804b1a6603cc70a8da300b6395432d80470c9e161405386550bb238e407a80fd071e1714052404b81e604dc02580f303ca07a405e80951a3e020c0518127014e08148c680ad01e6016c04a8e190096104c32a84211c221a7425386c704e6055c6f5891d0cd636ca04ac05b0c9e104c32a840b012a0e7411a806c812b028c015804b024e029c2b280950c1a12d402d864f071e28b42a64095814600ac09381e503d202f402d80cf0cb6011c32780f30b0a03a404780831a360fd41b78d26809707940f480bd0c9e102c067805b09d6196c02380f30b0a028c20c81e31b4e363c687804b012a290c0428d8b065615c41ae81931b35025606780f31b1e012c051802b00b6029c516807101fa365c30b809f0d5614a202dc095019e03cc6c780a3005607940f4805b017a05a432d80470c9e161405389d300e2365c0bf836908a6478440d409583ca07a402d80bd02d2033c32d80470c9e03cc2c280a70146049c04a89d3015638e470a855f0056069c04e89228157033c32d80470c9e03cc2c2805b012a274c04e80a3024e07940f480bd02d2029c05589e300560322055c0cf0cb6011c32780f30b0a016c04a89d3013a07940f480bd02d2028c7048561015604de00c897f054502ae70480a3024e029c18a85b102190256079805b03ca07a405e8169012a04dc05582390146049c0538685118e28b4704856104d108e60518023024e029c2b280c98bf21832055c0a3012a06d409381e503d2016c05e8169019e196c023864f01e6161405381e31c2a34cc0648a2d13c6258c05584a716b504de05181e500b6033c32d80470c9e03cc2c280a703ce027c4e982391c2a37fc71c81370a6a126211cc0cf0cb6011c32780f30b0a016c4e980a3012a049c05382391c12158434288c704d3205c4b64239819e196c023864f01e6161402d809f014602540da8023024e07940f480bd02d2029c0f1841d08161594306884716560e443a582d0812b028c09381e503d2016c05e8169019e196c023864f01e616140538d471abe00ac2b285f306d2463c8f089d31aa6148429a80a30aca08e202dc09500b5041625f835e80b728b40b481050a6a03cc067865b008e193c2c280a70146078c32a81e700e2175c02d8e151c12363c70285610a3e170c53f814116d505a6166826880b7033c05189e30056193c32a85d700da0e1403880a70fe217cc1b4886f231e47840b48521014600ac05381e903c6183425a87af1aa6016c07d888f1be505a62908e1c820b033c32d80470c9e03cc2c28a3702d2028c0f481e5020a0fec70a8e091b1e37ac7028d1f0ac2170c3f189bd01562bc21fdca3b014601c406780a70056278c2f9918f014608e60158898820b28dc082417f814e028c01589e30b2505a6387852a81e726440678a2d02d2011c0f381e90f7a106420e840b06ba0934338845f01e61a54383806f0e560c220b4c64f008e196c0678a2d0b02218a07ec41308160e740b440cf945a033c051807101fa365c0bf8389047210046c7423983ca07a405e8269014e028c015855f04721832134cd0f1486021402d8d8a8473366c25a84c31a6e016c04e8a4082ff03f46cb80a300e2033c053864f0caa175c6c9806d07120e6c6cd8a3b02fe363c015855f11ad05fe07e80cf0c9e19542eb838900da0e6c6c58a3b070a028c03880a703d2)))) (q (q (ReplayFast.packedGroup 6 0xa942c44345872e0d140794739898603b218cc56b01e60c641a18aaa8e6700840168ea48b4b15642d284db89b603d2398c38d0a1109e6254827889b3136407a43f98112008c1fc472f9f0a02447d2472b8e5e00a4395472f8e5e3dd400f8e6c8e5f0094011872e86eb0dfc1ba472f80363a12395c023003a39ca393c67b0082161e2c3835305d7149c186424d9dfa09d47cd421185d6084412641538052054c912820e87eb02141fa435786ae1852390c0250f711c5e0458716824302640904197811e065a211c02d08450e76046839c8df304a452246e7827e249a367c69911c1197e332865e8c7f04a431f450b8256142a247c12b091d01c60388200832b02440ca46c981221cf235bc70d12351a5e353924487d31c441f443bb8aa20eea23fc58f08fd0f3e01c83ce87cf00941f344018cda1002342c0290e61177e30f85de856700e41594683811620ea1c8c031072102f604e80bc8d03024c12a460b8cda215208ac32502290ad633982b489c7138c30546618ce6271a162c679058918ce31987d083a30ce40e8465f8d461e3a32ec75d0c561d6232dc0930ff50a5648b84b3052a0304921868b24fa01c60fe842d00e210a232cc03d06a205aa2fdc5fb085101de473801100ee026403d405da31e008402e882e8cab114c48b45138a26047a02ed17d16ae054c02e88bc8ca718a431586e68ca319ac73f464f8cd644320acc09302b10b3e01682ce8ad315a407a464b845a15f613a85fc8a2f15f437e81bb08ce12bc28b4631901213f2316c66b22b1188e0a188828c2b1c0c3d5869b0e5e19a4341882a8bb70f7c02742478dfe0c6a03ec46d088a1f4c123807c8b0b18842c286510bb50c7e09585c30efd0c6e18d831f01e5184e35385d3091917de2538a6b144d09a62538923074209a2106c1290419142628d82a5122221a20cbc157071a065a134c42d08521424155417f8df2027c06780e9021a0e8449180c902fe17dc134407d826201f20c3c409030e07b2305c03b119d17f601685e68bf71a7c506868b142517e614f8815004a48aa2f6c0410cfe08922f4c02100261fc22f3c63722fe0bfa269c67108be1a3c2d3806e8993159419d81aa8307134c26482ab09e2060c21640a38986009c03f869d144e129c22980a3142d096e0bb825a8bcb15748fd45e3802a203a2efc3db0f4d078601e871306a2078418444018b3e10022eec64b0cae15fa2ecc4970ca5175e25080f482431a9c47d8a2523d6142409045d5804a39d22e6c7030d361e5a2e5c4c30bf516e609485b883c3149c0f0447d8cda11f204ac095013a07ec26689228a4f25741148527090515ae18e89508a9315ac2a080f4889f0c842a440ad8ac202b2226c44f12d211322e4c54500dd1686020841e8a1b14340a3459b8e260f022ccc70f0781165e0bb895283bb12cc21640e1a47603820cac1dd03b606522c0c3d502ee14bc2098a2f085515f6289850f08510f8601e8238851b0f841464169813205a226fc03723290fee26f83fa8aef04a42b085c910c115ce01f841e8a4315742904571864a28d22b7c3210e1a1524190878c8a9b0c944988309070a0cb44e5454983ca0c222a3c23d11ed0ca619480f28a870e0c09c453da43a09068d6845481cf09040734537811a26ea256c711095914be38683450066161c33e835312be0c34241822885870b0c50a452b8d3e241a0c9c3df032513fe09485f2856313fc22283f1056216742ff8629037603d211ac45f0ce215bc385844b00de08d42994411801e177a202c535092e1ad2090c6a703f610942e8849281cf19cc47a803308da1ffc03c850f0b2e039c05b812085670acc11042cb880a1044165451b81161e7a283c4bf10d512b61cd81f9861607e4186441f906a056c22f838e853702240da855f05350eee3838735126204ec1dd860886e3270447e8623095a289c0dd842d0b4a24ac07a417f8cee13540bf42ff854223ca0fcc37103f2107c503804e85fb0bf417f821289d30d341cb830485df0a0c0ff820105de03ca137c67f0cb909b634f8287141a09bc136820113da0bac24142178cee13a410b845d0aee03d2280c4a704f113c6214842b0a0e0aaa276c031104113a601f844c89cf04ac041801306d11376094875281fb0c34182866701fa09ba176c35111c9048e176812287df1a9c1f743e987321e741f4830c89af101420882d082430bb409041118982023408844cf87da13aa24dc541085912663608a530d89122e3358f56805f00bc455448982a2024c8e3448788d610aa1c1c3830b5e36ea242cfa711924352241c3b507be03ca0f1c673007a0d4438381e30cd111fe15e86a504e219e42f883dd02c511f637d83b088eb248c0868141144d119600784910282124a0b4c6a3095205a222dc4bd054216221ebc55d07ad11260958314886f020c367442389860aa450e441d8a1203d220cc62d0af9104e31689530b0510363358fde881719ac89544018b4221521fdc4cf01e9044e116801502250fd613a8017242223ca1f7c5cd0925065e4378767032d0f3683f90850b824242179c2f3052d0f062a282cc8767049c34242358c4617dc29f823501ea050441c43a58126021479841558052083c912815485870e9431983ef05860ce428d43a58c660fbc35486a509e10e76260891308f50e460bb8166871f18a42148507028d) (ReplayFast.packedGroup 6 0x14640ce80690cd642441e6837320ea0a4434a855d0b5612d425b8f91211611f419f869906c21bec3d8827d09d60a64160865309220a9c83443738562117c74f8917003e005478c8087041a15cc7f7436b892e1ffa1b3c82b08da05720b8c359098a05c20d7c4bd240618da0b8c06907c206bc1b383eb0e2619a41188a7902e2165423687ff06d61abc349868f06e613f22cac66b1d3d1176335907482e3007c116866b20d241d40b8908a86cf06bc1f080690e0e1f942cd907108ba3a6c23687ff06ce1abc414445d845a0d9e016823114f2419484181718f660a8431b84bd02e106be0d784d307d61c4c334845f0d5e1bf422e8367084d06be22f82b10e0e06bc74d801f045a29e448b90831e2e15fc11890648aff09d42f343e18b3642221acc4c50afe14640ce80690b2a413c2e083590b564114158845f1d22245c00f8f0d010e004c10683e086b3412c82785c10df6134c82282910d2a157425b835889a720f48ee84d3070116ae25e82908b2b413c03485950b0a41122cac6951f06161e0ae81390a851616158815c8aff166c824443f8cd6423a125c9490496182a1f5c66b21090f862b98fe287b31ecc21f407b80ce01ec8f343ad86c228140d4438b8e0e08c21adc707088501ee0bb807b04b50d667c1904b096a413c37d869906c211f414c82c10f6209f426790430922194c153c093075a32ec5b5838b0dea18ec2cf423d8a6216144b5423b812e479a111c02d054212f410783d910b107f61c284d882cb0e6c153830a81b306a43108360814b05941f5816a80d303642d5823b00d20364052834906b216ac0f481fc818307a43bd40a581b216ac034867d0e1a08ec40981ff03fa088c2ed830c80d316ac06c823b2102161c83786eb0aba16ac06c806904720f8474c801900723fac7c58129014a030450684531e2a418c21d8013093a229210ec67d028b0d6c0a2813d015608f410e41478cfa1d643ae865d0b2a05142ee857f028d16ae823866101b2039c0ae45878b4203622bbc4b1084d13a63868586837f25242d581be877f1ffc236866f14310e0e04d826c81b303642b78382827305dc8f38551085a1f2c09c83bf01750e0e82380d90cc2064e2a883f7085a1acc40840d98326225c06c41938326411a05bc0b704b5064e06c84450aa2198206cd08107063a6482a86eb01b241bc2ae81930aee13a47f5833b00ba1f6445f881e89d315dc82a801f01b241bc0c986eb0aba0c845aa8201048a09cc17790630bf217f47c58013006e465478a42ef864213a417745fd8dd61dfc3c68f8b2486020478a457784562d520c9c6eb064208041398b55048a08ac0948feb20aa490c0f487811e2a0d3483183050bfa064c1f181a920f9036682a801f0dd601bc20f85730a6a00ec7f580ad0aee3e2c2b0812905520a7c06c907d20c6219439480131e2906860d083970ec91e363bf807f23391e1e26182a9059d1dfe432881d0b251d8e15083f48707411c330815d822a15c419289a50aa204e409d83b9085a0e0c05d815c8237046c12480748ea3103c14546eba0f61bac0e3c321038d1bae82386eb0cc11d0e33283c08dd70d7483d46618cd641fa0f2c23b16a9071e48581e5038d0b6e8bd84bd05b518c6305847d0ec61d0a303c49708a627ea293c09b1f05101e29383088177181c05d81b087bb101c33083dd132628d43184661880e1e344d286308c8314d4432462984ea1dfa22bc62f08ad18967c384bf20c5188e00f848e8c4318bc3124613854a082a304c5c108be10a403785ef892e14d423c86410429144601385ee89b709d42fc44d981260962265c3c70c111236351848d099613621d5c511144d042e34e83ab021a042c36244cd8d3a18021e2c4cd09b5042e1e2810a8a93026423a45138a26289a225c6650cce1baa1b3c5490c460d9c225445d8a7e117421345699fa23f5c3d98fd489471ecc25145418aea15a220ec4ab0a82184c20e8428835f117c0d7443f85421242151c33b02a903a62d8888a81931a7406484a701d20a8c246843f144d15b63108629091914ce14c866088d312bc2348428893712c424d41438e1e03d40a1856d0a651d3e34c83bd06c21bec19f82c103d2126232fc38d0256197a3a3c70b07811c762af84b88d83199434bd20d0fea1d5a32fc5c50e3918963a88a008baf1714095838d00ca1c7446087b1231a1f5437844d5871a230a1dac30d076a0c22255c4ab0bad124619d849110bd128e19d8685092323143a244638cd63fba180c08b011e3e0a0d1c4d50d4619c41b0847d0df618940d184cf0d2e1e1c32f86c1001e128c255889308c603d20d1c4d508fa068c180874f0411068e33884d508fa1bec31286a3001e2924248820903461d1c305462589aa1a8c32986250602003c524477f8542462c17f44e388be138a3bbc0810ee7040c21145438776154408a83252332150a2fac89f118217d20aac1b5053e05523b7c55d0f5d0e4e0448ef4855f0abc1c980f28ecb0e4c04d852b01e510460bb84108ebf06d41fe43bb864a0eea3abd2170c4e20c23a9c027098620b428d4695897e0a4230ec54506450bae1758308843b0de424140c3818608722cfc61d03850dce1b98379121508461b98210823f143c08f423f8cce198c0ec823f0ee61d7432e86950aff167c2bf43bd8d320ef239ec08b053e46fc2f945898982)) (q (ReplayFast.packedGroup 6 0x686154839c82cb412c33a904c828b051433d867520e50516846867720ed04568d6878a809f03ac33280690ce619bc3368671022a0ddc0a2804f20ba416482990570b56136482f4163865a081a027c0eb0cde0ddc08a80690cca19cc3368671028a058c02780eb0cde01a433986650cda19c408a837706b20512027c6650ce619bc3368671028a013c33583672115013e33686650ce619bc3388145079a013c2d5866b06ce4242027c6630cca051484481a11f1a1ecc335908502ca154c2b2804f1fd9068625e82a90ab605ae37788e9113e0902027c09b02d614541a181a106160e1c027827082d700dc186816b06120dec0d04165805a1994331917b05b6228414c82a910ee3e343a2809b065a14ac138839706360c220b1c6710cda19bc0b1839b0cca19ac0fe816506ae423a0fec357211505961cd866500ae0cb40b2809b03fa42147c882238aba06aa0fec66506ad058e1cd86650cd60d5c83a4145a082413482490452096058c2ae802d22f622949068057065a05948ea8526822b03ac338866d0cde19cc0348377076e058c08a905d20b2414c82b85ab20bd045633686710cde04548359093211a41dc84380930b8212f4150802d08f605642ca88ac822b19b433283eb08ba051408a8344828b199425e82a1028a157484482230ab60cb447587f503fa0c3222ed06720ca16ac83643eb8ce211743328114876f0ddc03480eb0cda19c433786730cc60edc1f584d98cd6118c82d43eb80d203ac33186730cde19b43388377076e0fac835908d20ee12f40168069012619ac359908e87d701a407586630ce619bc336867106ee0edc1f584fd09b219ac231908a89b30a8403484bd0cca19ac0a2855d210a0d5c1c2845b09b216c443485cd09021ab20a2c2a1097a024c016814489fb19ac83484638aa218521f5c06901d6198c339866f0cda19c41bb83b7079b19c41b3845c876f4104821904d2092411482580930aba00b425e82a110fe45ec3fe8497113e1bcc362918d04e647621bbc74301d50d16335908a859f08b42bf4163a09e413482490450b56412a0a2d17b059e227c0f8877481d703ac0b1814506ee1684130c70d06a6012c11f83b5061a0e5c13082af0a8e0d120ebc70103ad0df6189825083c3023425f80270d65058e07585a102c603ac0f0814500d20ddc1be838b076e0f32189c2bd01b20d840d489ff06250f36335908f0f2618f484243b7807a07641a885fd04510e0614c839c86fb413c82690451f061a548244377828a1c4c118423389fa0ddc1be830882c703ac0b1814483c31cdc0a241d78ee2051a0a2c3b70a821a4c31f814503c203ac119870d00d20fac049844301ce0d4c386851900d2051c3b883811d2e075c75143818252146400a801d0c2e22d43358069079a0e021f5c3530e1a110c28c81470ee2118a119c3b70d2618fc0f080eb0e8e08cc3868353028e1dc41f5454180d203ac0f08693028a3f9c11a906120da0d4c3a39065025215042af89e70bc2189416a46b38aa220ac2168453092e1b8a349c9e903c118fe0a281e101d601a431f8fe2886b12f43438535086918fe821809306a627a48278747209208d409490450b72157c82582d513ce12fc7c14235808213a20a2c0eb028a078626283b703c21a4c359806901d618fc3758235012618f63358fef01ce04a431e46eb807a0d44114845d0cd6424434a85ab1f220b1c84546e186a200f4175463f8a3201a407590452086413c494855d0d2a16ac7c1904b13ce0d447f181290c7e1f1c3f046d58f8e18fa0f0c3b7098a03ac34986d503c20faa36ac3b7098a03ac82481e18a8a0782349c4c50d251ace847866b20991a4e38381148cc315844ee465d803a083231ec66b20ea3a7c2ae801500421dfa318c0131e190ede2d080ea86cb17043fd41638d3e00e415d809b06ca0edc28a81628c4312d440c449d82521272088c1290b8204422fec95d05720abc079831d060917be011820c880f09cc14c8680829f154c0a7423d8e2200f41a884070f9907860f0823c870341d4834917321150cd625a84530c6105c619a878a81d705c4075904103260e0214ec02b053917760b28056822b154408a8325134a0f7449787348a8317747f344af8542044a248c4450bde1ffa220c497022f1b3c21640eb81d605c438689e906ce08c408b41d78b723a7208bc33d03ae045c28c866b00d20f3483a908b092241a208bc06908be48d4386841f085201bc00c803b092e12c425786af0a9617842a080f5107a012411584b50c5e11dc3b081171159075e386851900d224a40eb8441208a124419e904a892312f424888ad0f15110638689d705623f8c7488129067a08c48259043054211047c185f98076107a2eed06d20c216e483340eb82e203ac1b3874707d508d6335906881d74124385806901d6075e118904281d708d4822870b03ae03ac82545db854205622cad17d03e218da275c3850c7912de52c86e083af024c1508491097a21a4456847b09b216c41c2836f03ae0c32248c2a1097a0f8221fc029005a3fa21f0c4810da905c60b8905d208201a41f09057087e417c335905b0b0a414c2d5835b20b110fe820866b0aae416a1f0c171208219ac1ae905a870319ac82d417182e241341acc367087d0a9e046860882e305c41ac84c506ce0a9a1b9c42b0c1625242a58380854f) (q (ReplayFast.packedGroup 6 0x59411b812b004a185c45a810103120da48f092230d3601cc09586cb12022174012871123da268c090910b036e0e6c02b848f203e084c196834d068614d43d688ed041e03cc222822b05320a0408f423782561b2c089c12b0e22268c89987bf0b3a0cb408941ab8a6a123a0c8c71106ae155c3d5885707360e5417985ac830719c42ab417b8b6206440c681850f3a1e6c50a84cb1529059604880890e31044e02b9106812b009408940778636025403b83ef2091051623584f0812b10740bd8077012a0514353831b1e2e3e3413a829f0e2208dc1f991ed23ee41c484390830c520d6426187410d821e220a2c09500ee0c6c156906480ef0dc40b280770bbe3c340c18013028a3a420c1c5df00ee059404e830f03563c340428183005a1a9c52c85290aba0be2187c129233a3f8a0b2c5df00ee3e0c0d581830e22129c134842d23e2289c2fb80a30a6a153c229904b02ca12342ae88bb0b62193445041ab8bbe01dc0d542f980e641320c1c0770bbe060c82241ab895a410a0a2c09d0d4e11143ff85ff0a960f1425585d1092901de20e80770bbe17f2089c4c30e46167203bc2ad0e22044c0a285df0a321a9c1f991f700ee06ac2828f8f0afa0be41168e6e8357177c0a281130e221a9c1f991f700ee09d420c83cd1d3a0c3c7504077885e14642f38f8720d6419c2ae8787035608ac116832d00ee3a52187c55d06b1044e18781450bbe3bc421f808b053e044c1e68e5a861f05142ef86a7061e12b42f1430f802e00b413a8085061e1fc4437871105fe47dc7c745e3828a005c2ef8f87010200b430b88c7114a1c442ef86a70a560fcc83541458d4e03740a2443f895a3c420a2c5e30bbe1a9c7898f891fd210fc00b8081095a04a427f906122fa09d44228717028a47b22f1c5df0ae6178a2fec3bb0cd63c622f1cf131f12178c13a89cf0cd60cb42b890748bcf04a42568fe68bc712b483045e18116184a2efc51907dd175604e919c8ba7229406b45cf801e107a2e6c08301123bca1f7c41d07dd16be8ce8ff88b4b3c740098ea68a63004c79444eb854213ac10543ef82f60fba281c7110b3901662a981b300b10fbe25685a5005a02541f785031f363c8c8548711053e268c2d790c5243a043c2618595087a038c0728ff90aa6040c0d983911d59140e2d2812b07de025435387110a063e541f991f71f3e3e741e085468a071a9c04a87110ef2173422c89a30d4e025438891ed07e6432c360853088b30a7c095802d0986151c90e810f0d62144421e843901c603942aa80510a06116445392370bbe1b5c34b88ea8b9b04ac0168f1d07e647dc85690ab0aba14c4261868714b214d400984451d4d16be388809514f2151c86245a5895a02542d786a701ba1a9c2e68f1f0b4a1b2c00983cd1d5116be04a86a7025616bc85945cd9f2e16be33891ec8b4b21bc42e8f97214a1c443ab459d90ba21bc3ab4595853e151c261810f07f1026625a85b10bc9025604c8094869f1c441a783990619035e253810d124616c425a80d68aa319ac7a14095883a02522a3c86f10ba0a848bb862722e1150653c915e812b0ab404a43c1a43a4794295430f853e0c3a074c0e90a45096e12d91e6861f00b41fa41f78cd6447a04ac0950d4e1c440fb830f07820f348fb831b1dfa39ec3258fd087831c441e08fb4861f07dc38880950d4e0f3418791f70a820f047ae80a308e915063888419078219ac1dd8ee6883308b426d4359805a130c41682fe861f0f340fb8711012a1a9c8fb83c11d9208b420c417586aa05d2183c4c305522f4a0fbc71107de025401686a7079a0d6400a822d0f32214c42e886f23b60cb42a085470a2a154413a81f7061e0c1c12b4551a3ee3bfa2a3c3ef0256005452c88a507e63eec45d84a70b9d150638886a707e604ac00a802d045a1cf416d8a59134614c4893435987de00b42a0879906b221bc73a8e5904ea47dc17f8e7c8a83005c1dd866b1cd10d66095802d14b20d641f98ecf0a63231c452812b0a5722ec293c81d0a41106679f877722390bee19681aa823f1bfc362811f05f50be621786290afa0cb41158077a3ce0f542cb8077083101e617c807888df1574224407788de195c007807700f216bc17c417f8ce205fa28ac08f0f32217431b44fd803e136604783b6812b02540c1c6a701bb01bc0c180dc88bb007c2ea4189802e06221f7c083011e022477b436f803e39da156c09f04d1025639d8371012a005c00a83cd1cc10486337866d22890256256836f06e20254090418984ea0ab204ac12b0cda442c7a68275012a02740c440958cda442c13a845d1246129c1f783c50cd611ac8a18095084d1176336910b025606261568fc281670624059436f86de107604e826887d7007c1bbc66b1db10dbe1b8812106de027c23a436f86de04ac1bb83b7003e009473b83cd894e1ffa1dbc79910ba0e1e437863703e247621bbcfb1094e0b6c3ff8ec486df020c0448ef881331a9c04c817a86b30ab40f8873c82f71a9c0a0ca25095223ec0a0817a8133026451291eb11f606ec2d241218e7619c418d873b02423d2c253866d227612b488482750ffe3b54116801f0bcd048618d812104810d1633591428637174c1b785310b3a1a9c253856d08390c263358fd285b708b42f18804854719ac8af42418cd644f2103c127054507f604d82c113ed) (ReplayFast.packedGroup 6 0x7be03b804f00f2076c2e18091006e04ac0ea81ef005a29642378205118e22d441b817b03e202ac1aa8385033206cc0b685530f75081e4698eca83e3268c89341ef83aa161c0e2864e83b707542c382fc83ab026c0d5419f8abe10520c6c4b3110d06160f8825480f301dc03c804e81f303e41f8417b897a1fca0bac617116a1fca0a1c4c106bd047e387846909360b3429f814282271db434240798b32044c00b801500f2047c77e89d51cf5047e03c8113002a047c0ae8650823f01e403b811e82c312f40c28546827b15542f583c8823f1ffc22284970a6a1ad4236882b046d04168d6854681f3101442740a98cd6459204ac66b016d01e605480950226005400b807905e6399203cc0790151031629e885c80f3268c222854b0ffe11b441586a900e61c440d5839b00ae47b4119800f012e084c03c86bf033e09aa05bc2b108da20ac89e40a9812a044c00a8077015202dc7648edb0e2214f42ce40b7934601dc0898095015202dc0018001023e031414f81d50b7a16dc07c885d10de05844dc40f9897e487408791ad0f5e141c1fc80e5020a154c27d858d0366076c2b383911ae903160898095015201dc10180f9085e074c08f80b7097e448488e8175069e04f41549227018905860f78680823f01dc05b8003097e1ffc29e849708ee22b41ab8503223902de8898711016e234c8a640b7853e000c00084c3040e16542a3855302f6409a054c9a300ee044c04a8015015205743d240a9816e02a4158913a8153005405482a90982047c1fc9207115a0dac1af411f85624072054d13105623b6a04ac113002a005c000811f012a12fc2e1816123ea02a438e89a3050206341798e6685030bcc784418d8062019c0ba8f668153044c08f80950b86075438e8001097e47d40b0801501520a040c683891d9d02a60548eca83ab12fc14f81d485030e2480c418d80ee02da054c5c30e3a12fc03b80b70152405205bd1e7016e0282054c7110229025603b8113002e005404a811f01520a040c682fb051e3b820c6c2f31e0e157c0c642fb8062019c7ac828f86aa015a140c55d05e606367aa82fb00ad02564d1809482ab19ac76f40b78ffe11b405b411b8cd640aa04ac0770226047c21780150ef2080c0e980f9012a0a0408d8edd0e22063208dc077085e074c10180f90502005c002828f0236081c8ab8175205205541968571061d05d6055817523cd081e00084c30f0e10f40f7889f231a1a0a08dc0770aa6157c08d9157040e40a208dc55f0ef2046c384818c823701dc08d902c851f02847aa91e70e2216547834281802a445488c8ec705021e1c11581ef077e0c1a140c5530abe4044103c41123cd025600a80770aba02541478edc812b01dc00b855d012a0a04103828f205204e4187428f83e61e1a140c077222a132408d9010812b3cf47aa8711012907560ac878b03de22b48be89b8822b04542ce418d800611620c5c7ff080a111208fc1131346047a0c2d1ad0fe5047e08f8161002a005c0e28ed713aa3d320b0c101115a45f40f98266823f01dc00a8017038a3d244ea8ed28227047c0b08113030a1c440c5839b134a0c220c5c02d1f6a11841928308830b268c7e8413da02604f419281f682c304bc0b0417d88a6141a0bdc10f0f420e420b0c11300ee047c0b184bf0f6a00b42178343030a0e6c38886a90356025c0bd8057065a049c03b87b514f2074c10984cb02fa0f9c0b0903105320d341358281063105f60c5817d15a9061638884bf0f6a00b44d181852242458414f818d0a8d061638884bf0f6a00b4217820303a603e40c2911d053e16740c6c10f235a03940c6847a830b1a6c0938711097e00b4154835710d222b4082847b092e16c40c6818507d203945948ac31e7621643ab90130ad60c640ea86ff051e49f21abc2a9097e463c8be84810f5e22a48ea434394b20cce45288b508a9058e3358367229d047e089811f00ee04bc0b18091005a170c237848f0a6a19ac30a8fde82c7058c0978fce82c715746a78d4b025600b4388833314b21e64237860d0b26219446389030b7616d427a85910c3648cc26385471f661aa41cd816300ad0cce03f808f03563eca08fc077023e044a187c66b22a90bf63359116823f04ac388811f0d520e6c02b830b065a1efc335831b134601cc18782fc863704ac2e186ec861f1eac8aa424789860aa41f041838d36091c425411f8e2204ac358859d02561a4445a811f097e1fca08fc69b0e2204ac0168691118e047c1f9812b0d22229488c855d0a2210ec261845306e6445208fc6150a6a148488c866f0665044e08f81130305077e335914e823f01dc089811f038a077c335913d096621320efc203061e1a6c884829f0e22275448b91f71daa105c0e9913b01f2077a08dc71102ee00c40d2811b06310c3e0e2913085e7025c0d541138226047c03b82f305f20bcc25989d5085a39dc29a862285e70bcc7df420f891e14d421684970a1506ae38885dc8227047c03b81c5011200943cc84b3022606ac21641839f82060c184411f823e07142318240823f01dc0b2811f041e3be417c8efa841f04ac0128617116a07147a4810113463d3208fc077023e083c17982f98ce2117c0788019036d0bce0c182378cd63f32107c11f08c619ac7e241918c2a10140c8411f80ee071408f41b7891e062629a806e823f))))) (q (q (q (ReplayFast.packedGroup 6 0xc0485e800d015a01fc04591971f3102b685e810f1fee039c84c82a1088a14d405690c10e1a01a44c38546821f42f40739099005a0a8423684ed045618dc42e8859231a09641c280ab21820f04029c12b009d00361808eab001a0e547fb855f025200840879099054201d42fa918d04b20e140348755218649ec196815300a6073a087c02100ea004c790810f12123e62087c02109860a940268611065e038a006c3011d5600842458367091e4264034812b092a3c8426f8f990986003408787110e1a430c90f90c0821f130c15080210d2e1674452810f08720144321400d801a17cc3328246892b0a8400983eb04161c441b5448f804200f410e835121821574034812b0efe004c7908673122e12cc37084c5044e10b4333868b0c01123626182a509ed122e04580851f32137c7904489811a021c7ca84df1e3911de25e819088d3009c0168f9288c715142168607085503de00980f688c3062c02744598abe10d20c8c0930322122222ac0130cb5114675585ab1d61105e25388d486230c4417244078aba1dfa202c4a710490fe60428f0c86030c041f3c70d0d3a0fca1ecc31d05150c062cd83d908e619cc073873b080a0c0420383e72096432c7ce8eaf219a04ac2ae8027243e1dfc25a801311fa3c921f3c3f90aba0f9c208c0a304d10f9e7c18fa107ce197a203d0c52092431c7cd8417219110168559043215a42a47ca90af004e130c90f43d98b3611441ec8405213a412c8658077025643341e0886f0e7e10747ce4405880a01dc8509041025610742088f92880b0fe4134841d080a101a1fcc269083a0fe21ecd0c52136412486380772192105c1ec8f9b0baa3fe2228d095215642b485480770aba42bc21f841d1f290b4e22982d287b315941ec443f805a130c15484f6887b00840158e828877049c4d6441789861cc2208c02701460262203c0a31f4110162ae809d0f66028c32f8f8287f3028c7cf43f18a6a02b2086c08307e10266086809912450fc62e2846e87df433c1c6904c87d7004c042800c87d3049c2d743e79f421ecc7cf43e1854a006c1fa43cda476038a1e4c08d010e3bf21e2d24304020a1c05043bf8126021c79643a5874a434a1dbc361099e11f21ccc7e908ae11421cac093011e01a21c3c4990c0a1b0a1bfc2990eb50dce3898a788227049c089436b871a430a1afc01521450d660da85c707cd0d5e1ab8015002e39621abce7100263bca1a7ce8500263c0a1a4cec300263ce21a3ce9300263c3a1a2cf2b00263aca1a1c6fb051d0ca692a91d4864b021c77942ff88e20bfa18cc32904010c1e0f3841e85ff023439742fb8e0e1532119c12904650bce00a84fc85bf04a416f42358cfe08d2166c82b06e50ae625384cc8217129c085423f869208fa14ec12905390abe1bf8346851f19c42694281894210b2135c2b9055d095e2a4851284ab19f4274400b83d6002a124c3510b01011e0468046846700a439642078252147a0f8c45f0a1a221a0f7c497110d076e152839c834b13042844175812204ac0ba40af815e095a0c1c015041d041609486e880f317cc3f8917d070d01d6094855f0efd002e03c81d5001601d403b804f00f2166400a8017000600042fc81830e22268c0828ec91db6069477241058ffe466424b8f531e7e04147ae41839daa46647a5400b80f207542cc800a827b19ac7b240b38cd63d3a006c76d09d5002e03a8077009e01e409e800d0e22268c05981830016161c151400b801600b40d2c4bd032b151c082921d0bb1060e2c381f6820b041446c40b38b0e077a006c07700f2013c03a813d001a00b438889a3016602443f8885d10de0654772911d045a476c335832d0a8249ec55583850732095c1398182832b00b404884bd096e06463e388e28167444c76d914d011e12ba006c7ff232e466424b807f005a003440587f110de296445a87111346064425b911d1eba11e413a80b304ad06468898547229904f603a80790bf2161c1204121811e020c79e40f18ce203c208cc275235e0bfa03ac077009e076c03c871100ea005c00a81190b0e268c09081610316399c26f8e8d0abe2222090c015002e05548cc848a8233005400b8077009e01e408c85f9002a161c0c58376823317e476991991e9101d63888a7900ee01e402781db023204f400c802d003e01d40c5812080eb071403b8079023201d476b84df032104f60e28711011e04ac3cc885d09d60694095808f0b861fec25d8205106e0654388879910ba13ac28584f30c2e231c2c3866b091e1eec721813c834b161c1a2411993461c44047812b0d3604640168a590f322294463854707e607c208cc1c5040e07bc01b80758e2205dc0d283190492046403a41c186c2101c1de4121838a1a6c388808f07e647c411981210382408a119c5c3011e08cc76b901f003e0832119c08f00f206441db8019232903c622f80f08323023c28c8077076e06441f542078e22023c34d81c5203647dc0e0913283e314ac8ab41ef9da6007c11689a30a2a44ca0edc077009e01e40ed8015002e000c000871103aa07bc2e182330bf207c44d182550abe469410391991e81095674391991e0908ce0ea80170b0e137c2a841ef9e7a466476341db80ee013c03c81ef03b5084e04d91a883b7076c048812b03aa17e40f88a59116a05ec37489a3202907c60ea85870c9d) (ReplayFast.packedGroup 6 0x24409042b3871a005c10c82b310dd0cee2e0865c866f0034859432b8b8222da0b8c5c7071a1ecc0b887d7096a1b4414c8961198e1a2c2f643258cd64492161c66b22b50aee14c835111190ace04891ad23ca1e6421987ee84cb12f40b84105897a14cc3ad40d58b8604ac010801502ea17cc0828315097a10c437280d520710866042879482a3275c86340cf8ab608640a840c9819e0322124c38d0df1091e3e787ea847b1a9c3888b268447045438690b881ef006c07b41778952221a064c0c9106903fe0648862818b166c006405d811a0c9202bc5cd086e3c32006c0c5218a003421a90bf02ee3fec094855f00ba3e7425f808d05aa433402b832d0ebe412a02ec00d03aa026c8cb90cd1d5e01740c090ca80bb157c09489dd117e2d5c015800d052212d407f909d0676017207fc039057603fc44681b30c8905de85f800d087e3e7411190cb06aa015c825812b02ed088e2ae876f114247843dd904a82ef42fc04684bf06024332093c61723c2174a062c00d02ee1aa4111871103aa015c25684231f360cb402790bd018a3fe40da812707fa15941f990c6818b0cb41a880c52135088e0bb800d03aa06ac02b84ad084601fc196804f0256088c015855f048e0ff40da8f98844712b40278057065a075411e822306aa3fdc7b98ff1065205ea111c42304460f440bd90a106523e7a111cf992132088c860423d895a013c1cd87f90f9a0fe20bbc177219210d485e82491ff208f47cd826521360d6402740c5818a4752132c249001a0b647fc802b217a432486385650fb6013a11ec2491ff200ac85e84bd2192003404d91971d5a013c11e83af1e4622b48c786550871092685e84bd21920034217824903a63e6c159909b05520b0c863870d015624a40ce8c0904ca0fca161c92903410ace01390bd097a432410e90c70f66013c494819d0fb6329c2a982c309f1092685e84bd001a026c8cb84df1d5a3c8c010823da17a013c49483e908a105de0068181047a10d40bb8413049209de25e83d1009d0926094855f2186426419d89c30782240211ec43502ee003411e8619084624a42df423d82ee10d400680db082604a449483d482ef05dc0c0800c82ef0cac21a800d04920acc8f381770e66115421180cb047a430486790a11f3e3ca404385c10552040c1e68536847b108c2ae823d14ae09dc44f90c321463cac79d8087066d1156006919d056701fc04d804f08d204ac15942778aba16ac13b432b886a003419582d98cfa0b62195c249007a0044217807f0136025c027892902560f541958033037107b629a88788247004c79040cb8966245c14481ed0246032a228c08700261fea21fc263001903de04080f6886b0ab40064423897a130c7cc4413a19e16e4860432b865615740e488491f310fe67fe88491fed0f5e25e817487ab0f5c11e432b9f3e0c6c86042b38566433c8608f9f097a0c0643c82f58a6a0c8a159c55d047a043c8618277887e4262124cff91ffa3ffc2d58ff6847b08f47cc42478b8646920b8c7b30b8e05c2103c02b0aca13da0e7c2771065072601384c30c19065604783f882ef3ab42288eb281ab154c01b835109f219640e4816f00c208ac17a82b3044e0dec33283b501e502d634e87e480ab19cc3f2400d8b3600348628301217e02d402a90c4816b00348558301217e3abc82580b51ff6157c06a8f2502c23e744848889213905862e1871c81ab157c01080130a16127c103849701a902d62e18093016a432c386821d015642741c280af1e4a137c7ce84bf022902be2e1812b0042024c00984e70bd2142c37b886f015d02d62e180210aba11bc25c80131f3a137c79240598abe04a42e086d5016901560c5904a80a3004c107400d801a01540288301001a429c25e804f012204ac0bd85c307a222b445a90ad231e18447f9821d015642541c2802d14b248fc02c91a4815b02442314051801a014402ac59b215101460068301214e12f40b0800d0602429c7538021015a425425e8489009e05ec2e183d102ea22b48d2918f0aa610e40e7805100aa108c7ca40ad897a02b40b0cff30c22227c457817b208502b625e821d215a0f44821400d8b36003418080ad02c2013c073909b005a0652019c351006609540bb824907aa104c1954161897a039c027817b0256170c45688b1231e1bdc30882470e1a05847f8809306aa02ac1c281990366165a123c4bd07a2170c850816108b61c441f7423d8b563e82056c00d060202b47568021047a426c02781958542024c25e875b21921c440ca423d847a3fe40278247218e1c341a98255061a00e41c286bb1f35091e25e8247065f19cc262423d897a0874863823d048f013c86489290f6605c61c68170847b19cc11e40ad801a024c25e8301015a1ccc197804f02f6170c0ba88ad234a463c8be855f08723a0c1238ff0865f1ccc04984bd009e05ec2e183d102ea22b48d2918f22fa154c21c81cf065e1c340558161070a16247c9432fa1423ac4123c0550c6d073e01b84df03720d54055816d070a06cc91f41b98a623ac2056c00d012612f418080ad087a013c2e183d1234a154c2af8ffd0e1a0d4c48a830d076a06e44c641538b821622087c55d086902b618084bd043a02b4027817b0256170c1e888b11f3e47844598322815b087425e84df009e04ac2e183d11d623ca40108454801b)) (q (ReplayFast.packedGroup 6 0x19ac029855d0ce61054065838b1eae0f548aa415d8ce61cdc217843c808301042d0801501ce05741bb40478ac21fb2020c0410b42011c33c81638cd60d6c7e24147813e09ba023c0470e1a0d4c05a866b028e1dc47e240b58e1a0aca023cfc31f823f1c19780471f6202d47bb866b03c63f1205acfc90f66158432f8f88808f19ac0b18fc4808302d402080470cf20d6c1204047816a011c38689e0808f010405a832f008d03a604485c50891011e0738047007a078c16c866b06063b6489a801b087d011e07386790cd60cec023800f04de0bb415e80e906b64082074c129093a231c1ad91350cc24522023c6790cd60cec07380e90606011c15e433b86b6452a181c6a3028210ca074c679049e03a41fa83ed009e008c1074297920a0a5c20783d8857b0cec888426f8cf20af435282510b1e09c41cb8303056a0fda023c08b009e201c09584d5071a09bc744801b008d0cee8879107201e3b14046833a8803006c10742f78cf20bb61ad810a85b300f41a885f084df44dc2f7901a808302d402082d90e1a012c1a988e504de1b7436f916f0d1a233a16cc0b501df010433c845f10c6056c200844d05da078c36d828e816b0cbc2d080b505b203bc8a0913b2262442417b82a507031d6c02740ef8b420cbc16c80b507021c3410e835301de095400c8437226610fe107804e886f00641868385086e17040888589201d10de883901b025217821c0c5a1065e0b6405a83810cd610dc8a29133228602342e081e30bde407a21bc4370b82044429b88ad090210fc0f1910d13ca452221fd02303b6403a21bc36722690e0607781e304910b662d0867305b219ac1c5913c85b302d42d0832f05b219cc33583810716450a1c0c673023a093c33983ed0b8204441fa803d06a2078c114838122910fd61c5902087db44d442087e4823b0e2c8a540b587ce19cc2d0811d0cd602d489e411d8b420cbc21f86730cd610dc08e80b522850476339845101ce0fd422a803d06a2078c323822912ba452476c8f4f09ae0b4408e82970f6609d408183ed1305115605a902087eb1144152802302520fd42a480b51e9d114623888410fca443221bc43703c6452a21fc6730b420cbc21ec09f0d561f9408540efa222451c89c902501de41e221bd111228e4094152802302520fd42a48f50886b17042f740fd84d603f2219c9e10863129c1cc4423a15e0eac85343998d320e6406c4413853203621e7c027079d0ff625f830083db12fc0f640d98cf2036217ac4bf004e0bd216ad0cf1ffa157c16a42f58aba0bd4343406d885a114c29a806c87f3022c046911281d3027c23f406d804e185c03688c701d10ce60458338857f005400b80050006000415f8e67021e39aa1e3c4b3022d0cd6452890306690ebe45288c7075d0ef637d8699077a1b0c4b38605078e1d420cfc129033d0fde2d480f287d316c414e43d58102072219ac0270aba144419a8638879f023425f8364879b130c25f9154878315241ab43bb8a920afa1d7c5270c710eb62039158875712fc3f743a1898603da06cc0d904510b8646388b505c10c4e3518140808f02241b480470e290b8610a82e108f10a0608583f7013e19cc33483130742248c277828108ce0eac392868e8217042c1d0892307561bec277431181120c421d3c0930f6d0e6637d84988683032c169421787f6085a091c1231d550ce60408f3e85ef1c6c7e042e5897a156a169c017002a398a163c017002a3982057c32f015d0afe00b80151cc90aee00690a4832b3ba40ca9036856719f48f84219810a19020cac015053905c6015845882c719cc1c54121802a008410741058966245c169842c81a7021406a40b385ca0bdc0ab40af807202bc05991b3079e034c08283a7009e052c33f8255073204840ce819502c619ac0cc817106ce457a0ccc36722c906561b387a2820b02bc069804f033a02cc1e7867f0072432486290bd04aa036c0488399218e05c485440d3857e02ce06d80af08e6013c069803904aa02cc082814b8cd60d9c88f4105820a00e48ca838d04aa052c89d8f4b100e0d0489f414b871a09540b18195029608620cacf5d04ca3d820a5c86f235a0ebc09ec3670545041648483bb0f45034e0578473009e067401c90b321920cdc494833913ce42a41c6825506a2431c2c18ff90aca034c63640b3858e0eb44f340af878211cc057804f0166279c163803904aa0eb206ac02b00e902ce06d803904aa0d9c008890900fe0654059864f081619ac88b85ab224902ce01c825501aa02cc3359148816702cc1c685c50256005c10c886f10da1d9c8f2879910ea066403287f70366052c2a984f9203d035601c825505760acc09e8f6701aa0414735413d8566099409e42bb871a18b42e2812b10460c3a0cac195049319ac8a5419585860654335916c832b15741e8818b0f7612f477591e11ed2008427340af88e6067401c825512520f340ca89e706a2160c4f38351009e00e412a80db0022242403f80af214a429c02c8ff2815f279c1a88679071a02bc85c87eb18da0c0c22140af93ce0d4412480e7015d092679080591e0102be21e838d049202bc02c8e8284934304755801308dd065602780db0072095400690b5214a42e44848195071a09243eb82bb1fe90f3686190cf2176413c1e8862101890d0610c83410fed0f0601c841e8243) (q (ReplayFast.packedGroup 6 0x160c02b804f1252067404481b50a4a2dac45f88c103a249648c788af008231b43b7836b0845015e0948023008e19e43a580e700aa000c0a3831300ae0104031840680eb3fd47ff86951fed010682290a5008242ea031c5a5068a01043188e9080ab03bc023c003008e03142d08f96809722b49038642808f000c02385a1011603148599045217242d415287dd217608f485885c309821f9c1238588808f011c00180c50b422434852404781ce1c1c3888003018a011c02789290112168485990b9216a42ec85b90b1025614dc26087b310f222c438f88750f05011e3888667000603140258863028242cc82290b9214a42ec7548f1f00ae17140238881002608347fa404b8006031407f90a5008e160a001c59b0005011e355803d06a2011c33281f90af601d402583790441012e1a8803d013e247c03a81a70441011e1a8803d0452089c0528375013e247c07e4041871a011a001c0410096039c00a80030002015473d80631db612fc35987a480c70eec02ac0150006000402a83c11cf2018c73e867906b61942031c4bd0d66194202ac42f00aa038c02a821d0e1a19f400a80050006018c05a8231015207d419983fd0fea3bac3418ed0815300541698edd1d16077429a85ca80c70f9c02ac015002e001400180550cf2018c400835b01523b847778e6b03da0772054c2f502a9018e02a842f00b7051c06a4055802a00140018001065e016c031805501523b841fe8eee8153157417a8edd05723b8a031c0cb057e0d0202dc015002e057402d854908ea028c733405b802a005c2a48e5e80ab3b2c767810f1d8d012e07380410096015421780e280ab010402d804b100219e41ad830900aa10bc06a867906b602a40fb867906b627843359033229e0f1c01e84bf1ebe03641cc82750532018a054c42f00aa035433c835b01520d6c2b2866b229e11041d14055900214b41be404b80b60104076804b00aa0d9c1844055865e10bc02a8353021604f40eb82a2827b0d4c10e870d09860a9409e9027070240d209ec2a50986009c18683850291042e1a9842f0cd6075c88f405587f20cbc0a5813d09860a9402a91690702454202ac055054a19ac08581e3204e40d40b582e482170a9426191670702453a02ac2a500aa19ac0cc40558986009c10391530d66067a025c0ed00b6010411e804b1f6a01547bc866b03c63f4a02ac5491dfa02141268e7b00423f5c21d8f8c8097016c0768041047a012c02a90310cd6078c8af40558d3a10bc0a980a300aa042a0a9d01303c607da025c5490672009c11e804b223a458c7ae82750876420a025c69d0096095c2a48411098610bc09f858322463b248908f3f0f66159408189bf08ae26ca0a4c5e10ea6052420140ed80b60104217869f04a605640768fd11cf6054c01085691fae3f2c7e884bd1faa10bc0e9804f033a24b43ed8ca70aa6159431984f91ef1067e335916722be45941e6820681db10bc34f825302b20cbc02780ed0cd6067c01e83510ce61f94446916722be45948a782990b8e0e720cfc0552065056634f809f095a0a020a9cfcb097a0e6c35487cd009e094c7bc87b50da63f52076c3b3114a22d4076914d0e724542076c4bf075603b48b4407586a200f4135837b0149016e0738041085e01d402d80e38e1a0d4c1f9823f056a264c18683b5090603cc2d183e3122a45bc3468689071e0ea202dc04104de01d4071867900b602c41ad8395081a19e41ad89e10e2208dc3358fe10522170425a829d08fa0edc7be827d0c5613e2058c66b06b63ee202dc04104de01d4071867902a627841ad871100b60f1c31684bf033e19ac7b5916d207a09d42e0803d0826056202dc9e10e2219e41ad83c70cd60cd43b5849d0162110402d40b181163b7c7ab8275020602c48158497007a0e620a9c0e30cf227841ad871101cb102c33581c281c710bc06ac6a30cf247b41898b2705ee003c218407584de010421780e3043a0d4c1f380d501ca095400c832f03ae0e5433580751ef903967db8e7505da3eca06ac70d07ce0d4c10e842f061a0e14072808b065e075c33580d5207e40ac0a9903681cb1c341a9830d085e0fcc10e80e503ae07243359017225a16e488b41c9a22a40540e4912881cb1e4402789150256022418d855301c9072609483ce81c709bc020822501c607247dd8fdb1f9e12f404984dd1efe19ac0f18fde8393072415e808b22ae130c26e902d03c618b20e4d1272232130c04684dd0cd640640f1912a81c7038c0e4832f0cd6086c04982b31fb23f740f185c1053a3dea159c4bd0b5613747f081e31f01086e1b38fcc83933edc7d985ab065e3ef2071c55d03920cbc335821b025604a415984bf0d2a1dbc44f8f3b0dde038c81d81e322d50ace15982b922aa078c81442b9804e1232159d15b03c640ba10dc08b004e101a0e4c32f0cd60d9c0e1d1170d2a44b2072c1c92229038e0458027054a086c07180e50dae14ec30f83db0c76070a036c4a70d3a01b4214422584de010421786730e761a7425387e50216003c214842d05721a2c37f8227044a0d2c1684099813201fc203426f808210bc130826f10020df2137c04102ba09bc1598e811fb63f3c176c021097a05d60ba804e856719cc33582b3057b0c6c02742b387164562137c04102ba19cc39b826f0cd60e2c7e68fe10b563f62137c04102ba) (ReplayFast.packedGroup 6 0xcf453c86fb059a119c236846b01ea194c27281cb089605b410881be81d300cc2fc90c9215e42ec86180c514f21c3401985f92176433c2ae8889209d034e00980d281cf113c18540e3810e3d9205dc2830642080413f81ff0e9a0abc0798397060a0f94185866704e2026c007841f0175037e016836e818f00cc04d919d0a85030e2fc803281770a0c03e805d06420bbc3a68043051624cc00880bb1e8a10a205cc0b90e9a0a141218133018d01f63ff8539018601f206cc029022502d61df83a4815f022c1d3407b8b922242032c0c52169018e020909a80bb091418b400383d6000a020c0af001900ce01980410b363e6a020c03300ba3e5c03d804080bb0714020c06300663e8402e8041018a1a9400680331f2620ac0b984531f3e157445d88a123c201947c1406380663e5c2c2805d8066010402e82ad1f310176019805d1f2e010402d800d08d2031402080330a5a0b342368357041e3e0a02ec0331f420104031805b00b9018e01985730c1204a47b940418066018c020807b1f2d018e0318033104a02d42538f98816b018c4158453104a125c0198fa1001a01047cb84691f2a17048dc88ad231e18e40c98f9e80c700cc0208f97018a018c01e8f9880c700cc7d080411f2e0314006833d0d323e7c1e386fb052212d4023c361067e0b2c0838386808307140198f95008203247cc404180663e8402085731ee5010604980cc8067166c0198047216607142cd8047006642cc02080c9217901061b380470b3600cc006909b00c6431485984712192013c4948359034205440204063808e166c01980632165011e0238033001a425c0e2800d008e00cc84b80b501b205fc84c40d9801a011c019909721460a9c06ac12b208102d6023800d0066425c05a80c9213102d6019800d008e425c85190950116182409485731fe1011e1b38033008e02d406c80d5216a01dc8588711073641141868101065a0ca206cc033008e01dc05a90b1214a1c4406a90b5098204542e1904481ab268c02340b5838a011a02fc5c10921014e30b80a0808f011c02f8053016a42bc14f845f00c60ac448b90cd1d663cac260857301ee04a47ff40a58962153c216404b80961e2a029c05f008e11c405a80a5219a0aa4260805305623acc07b805b1e5502d602380b500bd0336094860880b71a7c02d40b588e2014c15340a580be14b41a1405f808e00cc85d85c1016a429402f90b50982076c111405f867a0f1c85d85c11b6236d404680251e3e0294002812b02520b34229846d1d52017c45a844108f1017e081829f004a1da40de920d0fea017c32180df1062205416e822f07a6073c2cf40b58066011c85d85c1016a42d40d08181217102d601980472176023401286a500b614b4052812b2089029678f80a10c2e004c754846d059902862e082e080eb04ac18840478066011c05090b1031a429c14f8075004a3c8403190bf056215cc0378eab02463fdc29a810309fe04a443292070e42053406f40a18192011c01990a5053e022c85d803d216a0f9c82287dd2171011e01982ad2162014c0238097002200d40654047855a430c01990b1049e028485f82a9108619c42b98047246a3fdc42e885f2181028615680332162018e19e8342808f4794031825f0aa6019402740338b36011c01980c503c2028485e4033808e003401980a5016a42842ae84b90b86410205ac4710ae20d5402781611fe102960198047018a003484c80a18d4619b43f24033808e166c0508033014a11c402984bf08e2009c05a89290bc9029605280d5011a12fc06680c481ab0bec85740cd8b8211ec4568771231e05f430540b5811a12fc18090ce815302341fe40a594e60312019c7030065028602380a1014a0bec85340a5818a19b402386a30fc9028602380c50e0e0942023c04700f7268c06240758116023485340639e42048c365405b812e12cc2048289085a0334363860307721082018c03100f5011e062833d008d015e25084a500ab0aac24380f4808f031401e859b008e42f4860855d2186031401382cd078e11b409180e9009d011e0628323059a1094367403d894e045a019c8d30189003600680030b3600cc11a8f9701c60312006c0030b3600cc11a8047001a098415d400d8b3600cc3868353046a000c023800d061a0e142978ea9043a3fd4011803d025242d404582a50a361784434804d240e037c0da9044808f166c019823501c501067fc85c91fe900f63868727216500ce0238679000600cc7cd8f9f00ae3e644008fa100aa3e5c2ae8291096a01047ca809300b23dcc01e835105d6199c2eb804e8083000c16c8f731f06024402c4033808e19e40018055006642cc8638057217a12fc40090c900b642a40208ff9007a0d4411482990701010600190b3217a2004020405ba17a0b647fc80419252159425c40338006015402090b9008e19e48268089025600cc86084bf1002433c16a803d06a20b64114837f215900ce0208003209a04ac04480552172009c02386791002433c0a390ad07de0a6c7fe803d06a2191c1148299006606e4105404180aa011c33c80030e96010402b804f125201d4044812b007a0d4416c82c5031e0764008888d01e6028414c831d035a0c1409d83850a6a148c460918d115e096421190a480af011c02a805a8083011c33c874b00aa000c09f86e70252)))) (q (q (ReplayFast.packedGroup 6 0x7c1f5405b8052002c01984df03ba0fc47fa40578a962932029c0a500a500c602a8029001600c202ac02d005100c60628031008f029428b80550f86139423e404386461fcc29a88b123c20ffa018c029001600cc016c71101cd00a62cd80470052080c05d402980520ab4023402986ce010c018802d0052011c0ef805702120c3c08d866b1f9a111415885350b9644d202bc30f0236015c04d91a9058619ac76f91350d3e08b42af82530946456202bc1290cd63b7c7e6805b05b602047ab4043808600c40168029008e015c084866b22be40cc7e9869f016e0aa4129819e80af010c0188029008e19ac77390330d3e016c116801504a63d7c8b2808701b24212021c461006200b401480470086026c8d48011003219ac035805700de16e416f8181229101be33590210d3e16ac129903c80af19ac02b805b01c501ae8b5903f2296016c0948459010e3db2021c031005a00a4023866b008601ac7ec8f7d0d3e0b7c1298fde80d71704335808d00ae14dc45a920d04ce08b40f981111d1d015e2e09037032a03348a14043a2d63f84776903f00b60aa4260812901ee3db2018c043008e00b4014803104c619ac8aa8edf1f9a15cc02d822d226a1ddc7ab4043805a010c0238263005200c43d2822d0cd6457c7e9805b0ae602347af87732279010e023869f008e00a401682630062010c2b9807104a6016c15f843e808715cc13182490d3e1704129866b22863f140d09148805b011c12887070052015c0ef807900de01ac016842f00ae011c10180ef078e03cc1de811700860f24229849700221b8c12e888480df011c131806b00ae00a40798453022e125c1e5830880d7015c02380290a5a0d0c1204057808e015c014404980de152c2a783fb009215d43a481f100d501c601280de80af14b402b8075005a01c43359159205603bc1e381291f9a3d5c1d78017046501c603a802d0cd60f1c038807988da03ca038c071087d01d602b852d0cda093c335807506860fb203ac66b0a5a19b407783c701e60d0c7e2846d058e04741fa9149011a10d202bc03104c614b402b802d0cd60f1c0278165025601c410783ac80e3005c00a8e688063098c23687ff0062143c12d405784c615cc336824f0cd6058c1f683c7004a3d3c0278017041d011e02380fd00ad011e1b380a1008e129c20e8371019200f421687ff0a6a01c422e807900ea447479f8fb51d9208b43bb40758cd644b47a18fb920d2005c03a40799f6241848889109058e01d2038c047094e0d9c3ff803d019210741b88475014201c4080802d00f2028c1ab866b09b23e4203cc66b015e3ba2038c7ff01d9011e1b38047014207dc050804700f201fc1b380710a2e029402a82fd064a12f4335912d1e8617042d585b9010e44ac80b847b0cde02ac2bc86b711620e143d8833080ff0d9c336833d00fe07dc07280b080f30d9c02380a103ee028417e8071014219ac896910d1e8615cc04380cd202d01c6050891708be193c01681f7078e2754192866b222e3b3425e801502e9011e03880a100f2011c1b380950cd6453c7af915f04ea15f420d822d092e1ffc7734095805a19ac04a804f0256062c7ab876322a90256335802d0226025476f8e691dd212f42e082750bb502560168095009d02be7ec84191ec901c648b845313aa028403c8047005a0d9c038866b229e3b9c8af822d035d01c60ee8535122e114c4ea802d06ce1b3433580af09be3a3c81b903f205608b403892550c6d02be4ea802d009e0e5409580951dda3b7c1fe8e7e812b0054179820f22a9011e0168517014a01541b38203078e01fc07980af08a6011c25a862f087206a444f88a505324634906818505d1011e37d8699008d01e60508079012a0d9c05080ff01da0d9c2fc81018cd63b9c7e984191ebd03fe48b845f048101e61b380a1021e01e423687ff0562125c079866b226a452c7a7914302320402079c33d059901e6050810f00f203b61b3866b1db23d3c00f822d0afe136c8a18fc500ff03b407940798a2e029402a864906ce107c2b980ff00fe0064335811300f23b7c0668e8e80f308b400a8115019a04a403c9154822b40dc2bf8f0a822745ac77682cf1ed9043e1b3891708be0f1c4ea804f0cd63b64179914280ff01fc8d480ae82170fec024405780ae225c02e8295014a0c84100828b052606c202bc51700ae225c02e8295014a0c845aa8201024a067414981e912660d340bc830501ea0f7c146898d0352042c01b80fb025a05b2085c3c503a600440af863480e317048b9405780ba00bc34e84a7083a289c02b842d00e21334232856d03d21a2c0e681ff0262059a02bc057085210b423382aa820f024c02c40e78642039a080c5c1237103fe33883430df60fec3e283b081fb117c41588870ade0c8414780c78d7a0802029c03f0cee0b9c10b8a21149900a6019841d018603f401980a104c6031c02d80ef018a42c47fa8f1f00520cdc043812900a6017c0098ea881fb00cc05080c321760314077c2c101d302941b081a909ca06ec0a28136814300cc20e836701d200cc2fc80ef01e60194062833705760a848588ff5012604a405087f50eaa013a079c0a5078e0cf4166846708da11ac1de829701ea0adc272836081df00cc2fc919d00fe013c0768065018a0cdc15d8563216204ac3fa80a081db00dc05286990cda) (ReplayFast.packedGroup 6 0x15cc001900d063e14dc26081b5009a0382056c06521ce028487c808300d202cc761905f09c601fc056406581663b0c0108083014243e482f806900ca43fc056c0ad0692083a056c72906be083a032c0b31d86008405090f9010601a4032905e814302cc76185c921ce0084041806920be02b487f861d016d020e0418097882e43e2041c6ab013e14640508083012d02868f584a90ab20282041c0b31d86008482f812b013e3ce41a48083024e139a059c0d7088a02cc2a290f88167062c82f409781ba439a04ac18b00d1007e00f80e8811f0a54799408b80823fc203cc07920a643440e3832121c208042e2812b04e6065c059819b0a6a111a025c6fb009501ce00e909680df006c0c3866b212d019e03185c9212d017e005806880af002c134806880a719ac02d404986ce0072023c5c921aa15cc2fc82b108be173c2148269009240040018eb5092e01a486b81290026025200ec66b0037006c84f80c7003a439400d909f00de43ec01082951e6a004c023803d00d2014c87a820f20b5014e037837321f5011e00d802d213d0076023806f21f6007486c81a300d2024c10485c921ea18243889102808f172487a806f21f604a4029900a8037006c2cd80ba803701bc87d837300de43ec33690f500ae3afc00a801d21b2110c00d80030a0201a402f90e5004201cc023910280bf01bc27190fa8037015c75f801500de43ec00e90d90116006c02f8069034601b4872405f80de43ec37d801d21b225f4452807322061c24880828f00cd015e02b801713aa3cd202bc05f00d2105c03790fb00be01a40d190e521ea10741b8800300ae3cd202fc05f21ea01bc87d86991472029202fc01d21b2024c03790fb00be036c052406f811e439406f806900de05dc79a406f811e439406f806901b23afc82d809721ea04ac00e90d900de427c1f080bd0005037e037909f01b23afc00a808f21ca416c04b90f5063e000c01d80f0811f01bc84f808f002a037a047c08f0042037e75f80d9812e43d482d818b01af03643ff408fa0b6025c87a812b003a436404783d706d217cc03491e1231e035c036809d0005025e2e490e501be00ac010900b1d7e047c04b910281bf1724872841700d202b482d40db825e440a06cc4a700d1031e44b8ebe80df00b4881806f21ea025e00e90d9082e01a42e490e520b609943a3910080df025c034910300de000c2b791010b5617e4872409780de1074001406f80de025c05dd0f50256416a04bd103082e01a404b85c921ca007486c8589034a1d4c2d8814f2201025e1c2821e80df440c00e90d9112e3afc00d806f0bc20e3482d406f80260a5479a40678ede439200ed05b00ce0074872406780f2427c04b8ebf002a166c87a82ad00d20244010806f07ae440429690fa803b02ec79a801d007e019a00ec079213e025c75f80150b3643d41568069201600740db40978b3643d405d8f35012e0ab4034823b201600448cb80350006058487240bb8b3602ec75f8079213e005c1568069012243d42e180c721ca00841eb846f21f60cf488040c7a1ea02ec75f8079213e005c15680690426100400140bb80f2427c00b82ad00d20424001859b21ea0c6c07c90e4817319ac0314079912e00a2034c0690b3643a2034c07921de1464034836721da0a3c443866b21320c84063407986ce43b42b7807880d30d9c876806901723ae2034d0e921be0d9c87680210cd64264016829521e23cc4009810d00d102e63358897213102de077800280f319ac84c407580ea437c26090e280eb130c25f90ea80b7031484b404b850e1a7c3bd400386ce000c02d80b70095016e1b380030ae63dd40c4805b1f5a032405c8fa480b70d9c05b800280973eb42cd8fa71f4601d4739804b0cd600cc14a8ef500263e1403c805a817301d473982ff017101d603e80748173166c7d38561025200744328015002600cc14a8ef4816f15bc03a4003800602dc01940038006002c7d540b7801607947d540498cee110c024845f059902c6094812b1fc902be01084068097008402540ab8cda03aa006c0db00190296222846d0c16169c1254039807208e2040c0412129015e040806c8097006c7d140278b9e009c1349004804f012c013860f2019009e01390010bf23dd4045845f0b92401c2148057092e0cac46040578b92401c2e0804b08be10ac21485350bfe14742a980570215012e15885f90e563dd401390011d0a117c2e490072012130415281c5201a17040258103122e3c0a013c2130ce2009c35282530fca0d0a013c2b10b9e117c052817f004e4012052ce85002a0d3c21580b91fe1009e80482b11eea3a142e49007063e3f92011c0270046400a050c5b3092502560468023238e050a03fc7851f5d01e603c8f8501023c3a03cc083072501de22f86710fca07ec21385770d5e0b5c07a40758cd600ca039c09306ca185c3f884b5116a21bc0e08497073d01c625a84970e9d01be2e1846e80d71c141284065897a05ec45688b1231e478421c881d07fd016e095840680ab003c0d540318d3200c2027c27d04f603ea014c3210e9a0a0c02782ef005224ca027c327055e07fa018c6fb0ef500a6438828a803f017416482b703d20c62005c0290b3200a40058055006601dc01885f9216642c438889a303aa0aec03282a10d3601cc85c805b1e3e013c0c5812b1d52)) (q (ReplayFast.packedGroup 6 0xf482c4013804a002c016804d20ba1a542d58003003e4162003c59b004a001c00580d500c5001e000800b0b36031401988e70156009404a8062800300342cd80250016001c0008033018a018c7528037002601a478d84df0116041c01440018b36002c0128035001a002c0128001002e0ebc3fa8295064200b4100804d04e6055c1a340178016009476080130031001e006800b004a00e400b8041000e3b0487e8021052a3cdc00e8003083a01a41eb905c800f009401d801b00be001c04c40418b3600340128ebb0d7243cc14a8f33003a000c20e847700d1005e00b859b001a009435c866d0e96002c0178699007a1bec02e80c100d20cfc25a8190802f0094005866d0e96013401780431d82008402282050c2e22bc46380170081011600680250126021402f81691e6d010e012866d0e9600bc01d8041807a017a00dc00b085e0094057840700360db4001403b801a002c217802501260bd4057801b000500e6006859b00160094062873300c642842ae803700d2024c18a85c1005100de0628501006500d675d8013011d006614a8f36801b00542cd8035001a42a400581e521a9003e0108050801b009401a800f01a202b403e800b1d6a006403482951e5a003400980230636414200cc00f006a02b40688037003203240114019801600648284037801601f475a80131e5a050433380e6803304ac044806c801f166c00c80370016000c2fc8023005a15bc01590db001e16ac008809d00bd00de2cd8035006d00662cd8035003200de00580808033166c005800321ae138c4d180230056003c008809d0031003e005800f006e400414a8269016a016403440358b3607ac020800b00910036006804680470d9c2cd80230082002c03940238b36002c0f2802d00f200aa00dc01b112e166c00d841d0016010403484610045006e2cd80230016107401a80411d823adc2cd804100d23a94335801b0e0e29e413b8ebc806b166c011800b001a107401c8ec100d23adc75a809300ba00d401b8e8500ea041c0148ebc806b15748ca8e9310920f4446e80711d79008e2cd800b006a008c75d4035912e166c020804900c5005e00b82148063166c0068f1b00660204752805b212e1754053808500260fa47f84029934600aa00cc019004b166c011c1e50081006600c805f0b36009409580910046002c8688367003619ac040802d009d00962cd800b21a9008e2cd812b1346002c02683670152006c001866b003e020200ec2a5074100660059050802b002c006c00d03ce003411c8014801b003400a40178a6a228c1cf401586ce006c00b804b017200640258017055a005487981871e6601a425e842f0d3e09b428b889701360bc475d800303a600b4081877d033a26d200bc023002a10bc00e805b0706008c1568015085e0094001806900860054011842f003a016c00b80450051008e00e8019006641040fe80330136465c75280150e660ab4034828900a23c6a00cc287005a00c200bc8971d2500560118061007600d402980b301960054030801900aa014c156843f00d1005600a80171cb9015602a8497110e008a02ac2ad00d2014c011804b00c6018401f803500f601548038ebb009a005482b86c9076622d2030c41f0045014e1838022809f1824026402386ce012c8709053055a01a40278023092e083c00c80110136000c3ff836c809f01bc7978023092e005c2fd9096804701bc797804f055a01a402590e100de3cbc04380530a6a414c2e1812b0a1623742c580190aa622c400886f70136000c1b6802307221f2c0d986d880a70ab4034804b21c21ad4829404f8026005c75b8a11212d012e38980e706ba006c02585190cd6019a025c065008a014c3528a3900d60184332804b03fa0b0403b82890896013c378407780d6014c3528a3905c60b0427289fd035101ae350805280cb014c3528a39009601ac0fe801b0cd60a1c0528ea48097014c030870f0e0a006c335804b00650186128805380a60d7400d40538b92014c1568069070618740014057840207fc115806102de04d41e19243126501362cd802b80ae01a487c802b2146225c02690e720be01941a482f8809b00ac851805700d2225c76190f901060084001808d0692083c82f402ba1f20134873805700d2417c01581211d8500ae02690e721f200ac80681390039013687c804d025215cc806404d80fe3ce403b8003009a4374050809680ff43e4046807e812f0ac47614057812e11c402b84050176000c05b809f21ba028c01e90fe817702dc01585d5201902de06490e680ef00ec0ad84d109c201dc00e4075825205c2012c07512b5008e012802281672274056c0d1006502860f780be80ff417c2e490f90256000c1588ec3009a117c443807f21ba125c03480bf144a3ce203fcec3002a43e4050800300fe020c28581ef21cd028687c85f90242439a046d1b309be439c015900c81071874238877d21f2023425f847b115a463c28891050326006c25f808d08f622b48c78511220a19ac2b790a2805700ac0828f388057020c761802b112e428a015c0831d86157c094802b002e0134222821921b9020e069804d21b901960328295214501968d980f91d8601fc0c1404da0be020c03480a121f20194873804d003203c2026c0ad21fe0194873808301421df487c905f00d202440598ec30426) (q (ReplayFast.packedGroup 3 0xcc012800b0bf2018c02d800311ce09e401840038b360034000800b004a00cc2fc805b0712428c01180630cde01a423081071d4a3fc407584df001e3c6a000c0010046030c0008023019200bc0008023110e000401180050b36004401f800b004a46a424b8027051e000c0e2802a8007166c00a800d00160094001839500be033487b86fb21e6121426080ce800b00042e780228003001c002889700010016009800d0b36002c0128009000a415c0738321005a1994100804d04e6055c43486e5112e017475d81e900ae0f7422983630d1d004e006800b004a00bc09580b120ba00b42ae804d0026017c2ea80030572) (ReplayFast.packedGroup 0 0x2c0128049000615bc00040038b36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36313 : (runProg 6 (evenMask 217) (s36313,get4 s36313 0) p36313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h74 h77 h89 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,Z7320,(R u1 Z3 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4940,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1639 32),Z5541,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2386 112),Z6488,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,(R Z7466 u77 77),(R u1 Z195 1)⟩,⟨(R u118 Z1125 118),Z5044,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1901,Z5785,Z1901,Z1901⟩,⟨(R u116 Z2660 116),Z6746,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z353,Z3856,Z7630,Z353⟩,⟨(R u89 Z1287 89),Z5192,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2047 48),Z6022,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z6918,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z621,Z4807,Z621,Z621⟩,⟨(R u96 Z1457 96),Z5319,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2238,Z6292,Z2238,Z2238⟩,⟨Z3121,Z7067,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,Z7367,(R u1 Z92 1)⟩,⟨(R Z983 u81 81),Z4966,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1657 96),Z5581,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z6614,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z244 u77 77),Z3647,Z7499,(R Z244 u77 77)⟩,⟨Z1161,Z5069,Z1161,Z1161⟩,⟨(R u98 Z1951 98),Z5828,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2718 113),(R Z6791 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z403,Z3874,Z7671,Z403⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5217,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6068,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u50 Z2964 50),Z6951,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z681,Z4853,Z681,Z681⟩,⟨(R u32 Z1520 32),Z5358,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),(R Z6340 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3179 u54 54),Z7094,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R Z7398 u77 77),(R u65 Z130 65)⟩,⟨(R u116 Z1025 116),Z4991,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1797,Z5680,Z1797,Z1797⟩,⟨(R u48 Z2463 48),Z6690,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z288,Z3701,Z7544,Z288⟩,⟨Z1190,Z5106,Z1190,Z1190⟩,⟨Z1993,Z5861,Z1993,Z1993⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6816,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z517,Z4746,Z7781,Z517⟩,⟨(R u89 Z1388 89),Z5259,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u98 Z2167 98),Z6120,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨Z744,Z4896,Z744,Z744⟩,⟨(R u96 Z1558 96),Z5394,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,Z6386,Z2312,Z2312⟩,⟨Z3248,Z7138,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z165,Z3509,(R Z7425 u77 77),Z165⟩,⟨Z1077,Z5014,Z1077,Z1077⟩,⟨(R u98 Z1848 98),Z5720,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2487 112),Z6722,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z322,Z3764,Z7598,Z322⟩,⟨(R u32 Z1216 32),Z5147,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z5956,Z2021,Z2021⟩,⟨Z2831,Z6861,Z2831,Z2831⟩⟩,⟨⟨Z548,Z4775,Z7828,Z548⟩,⟨(R u32 Z1414 32),Z5287,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z6164,Z2205,Z2205⟩,⟨Z3051,Z7020,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4924,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5484,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,⟨Z3317,Z7171,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7328,(R u1 Z9 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4944,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5561,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6574,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3589,(R Z7473 u77 77),(R u1 Z205 1)⟩,⟨(R u118 Z1131 118),Z5053,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1912,Z5795,Z1912,Z1912⟩,⟨(R u116 Z2672 116),Z6770,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z359,Z3861,Z7653,Z359⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5196,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6032,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z6928,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z628,Z4818,Z628,Z628⟩,⟨Z1476,Z5330,Z1476,Z1476⟩,⟨Z2242,(R Z6300 u77 77),Z2242,Z2242⟩,⟨Z3135,(R Z7073 u77 77),Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,Z7373,(R u1 Z102 1)⟩,⟨(R Z988 u81 81),Z4970,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5586,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2432 112),Z6622,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z261,Z3653,Z7505,Z261⟩,⟨Z1167,Z5073,Z1167,Z1167⟩,⟨(R u98 Z1957 98),Z5833,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2725 113),Z6797,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3878,Z7684,(R u1 Z421 1)⟩,⟨(R u74 Z1350 74),Z5227,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2121,Z6076,Z2121,Z2121⟩,⟨Z2985,Z6957,Z2985,Z2985⟩⟩,⟨⟨Z695,Z4859,Z695,Z695⟩,⟨(R u32 Z1530 32),Z5364,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),(R Z6348 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u54 54),Z7103,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z150,Z3462,(R Z7404 u77 77),Z150⟩,⟨(R u116 Z1034 116),Z4995,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1810,Z5692,Z1810,Z1810⟩,⟨(R u112 Z2473 112),Z6696,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3708,Z7551,(R Z295 u66 66)⟩,⟨Z1194,Z5111,Z1194,Z1194⟩,⟨Z2004,Z5866,Z2004,Z2004⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6822,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z525,Z4757,Z7794,Z525⟩,⟨Z1395,Z5265,Z1395,Z1395⟩,⟨(R u98 Z2176 98),Z6136,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3028,Z7001,Z3028,Z3028⟩⟩,⟨⟨Z767,Z4903,Z767,Z767⟩,⟨Z1572,Z5405,Z1572,Z1572⟩,⟨Z2316,Z6400,Z2316,Z2316⟩,⟨Z3260,Z7144,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z176,Z3519,(R Z7431 u77 77),Z176⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨(R u98 Z1857 98),Z5731,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6728,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z330,Z3824,Z7605,Z330⟩,⟨(R u96 Z1229 96),Z5167,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z5974,Z2025,Z2025⟩,⟨Z2835,Z6878,Z2835,Z2835⟩⟩,⟨⟨(R Z561 u73 73),Z4781,Z7832,(R Z561 u73 73)⟩,⟨(R u32 Z1426 32),Z5297,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R Z6236 u77 77),Z2223,Z2223⟩,⟨(R Z3074 u52 52),Z7033,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4928,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5505,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z6448,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,(R Z7298 u77 77),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3380,Z7335,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z967,Z4948,Z967,Z967⟩,⟨(R u96 Z1649 96),Z5571,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6590,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u1 Z212 1),Z3616,(R Z7487 u77 77),(R u1 Z212 1)⟩,⟨Z1138,Z5058,Z1138,Z1138⟩,⟨(R Z1920 u97 97),Z5813,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6779 u77 77),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z377,Z3866,Z7659,Z377⟩,⟨(R (R Z1328 u10 10) u25 25),Z5200,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2073 112),(R Z6044 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6934 u77 77),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z637,Z4823,Z637,Z637⟩,⟨(R Z1489 u25 25),Z5340,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2253 48),(R Z6316 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3146,(R Z7079 u77 77),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,Z7379,(R u65 Z116 65)⟩,⟨Z1010,Z4974,Z1010,Z1010⟩,⟨Z1770,Z5631,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z6638,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z270,Z3666,Z7531,Z270⟩,⟨Z1177,Z5083,Z1177,Z1177⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5842,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 Z2764 118),Z6804,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3884,Z7769,(R u74 Z501 74)⟩,⟨Z1369,Z5232,Z1369,Z1369⟩,⟨(R (R Z2134 u73 73) u97 97),Z6092,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2994 u114 114),Z6963,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z721 u77 77),Z4875,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1534 32),Z5374,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6365,Z2295,Z2295⟩,⟨Z3211,Z7109,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z154,Z3488,(R Z7411 u77 77),Z154⟩,⟨Z1044,Z5000,Z1044,Z1044⟩,⟨(R Z1817 u97 97),Z5696,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2477 112),Z6706,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z300,Z3733,Z7569,Z300⟩,⟨Z1198,Z5137,Z1198,Z1198⟩,⟨Z2010,Z5871,Z2010,Z2010⟩,⟨Z2797,Z6828,Z2797,Z2797⟩⟩,⟨⟨Z534,Z4763,Z7801,Z534⟩,⟨(R u89 Z1400 89),Z5270,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6140,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3038,Z7008,Z3038,Z3038⟩⟩,⟨⟨(R Z772 u77 77),Z4910,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1577 32),Z5422,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,Z6416,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7154,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3525,(R Z7454 u77 77),Z186⟩,⟨(R Z1094 u81 81),Z5030,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6734,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z342,Z3828,Z7611,Z342⟩,⟨(R u96 Z1241 96),Z5178,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨Z2839,(R Z6886 u77 77),Z2839,Z2839⟩⟩,⟨⟨(R Z588 u10 10),Z4785,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1440 96),Z5304,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,Z6264,Z2230,Z2230⟩,⟨(R u116 Z3080 116),(R Z7053 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u50 Z896 50),Z4932,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1624,Z5520,Z1624,Z1624⟩,⟨(R u48 Z2362 48),Z6464,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7307,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3390,Z7341,Z88⟩,⟨Z979,Z4952,Z979,Z979⟩,⟨(R u96 Z1653 96),Z5576,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6598,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7493,(R u65 Z227 65)⟩,⟨Z1148,Z5064,Z1148,Z1148⟩,⟨(R (R Z1945 u34 34) u54 54),Z5824,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6785 u77 77),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z385,Z3870,Z7665,Z385⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5205,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨Z2958,(R Z6943 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z644,Z4843,Z644,Z644⟩,⟨(R u89 Z1505 89),Z5353,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2260 48),(R Z6324 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3153,Z7087,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,Z7393,(R u65 Z126 65)⟩,⟨Z1018,Z4979,Z1018,Z1018⟩,⟨(R (R Z1788 u33 33) u51 51),Z5649,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6646,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z281,Z3675,Z7537,Z281⟩,⟨Z1185,Z5097,Z1185,Z1185⟩,⟨Z1984,Z5852,Z1984,Z1984⟩,⟨(R u118 Z2774 118),Z6810,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4735,Z7775,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1379,Z5242,Z1379,Z1379⟩,⟨(R Z2159 u10 10),(R Z6112 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2999,Z6970,Z2999,Z2999⟩⟩,⟨⟨Z737,Z4882,Z737,Z737⟩,⟨(R u96 Z1548 96),Z5379,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,Z6370,Z2305,Z2305⟩,⟨Z3226,Z7115,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z159,Z3501,(R Z7419 u77 77),Z159⟩,⟨(R (R Z1068 u17 17) u53 53),Z5006,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5704,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2482 112),Z6713,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z314,Z3760,Z7575,Z314⟩,⟨(R u32 Z1209 32),Z5143,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,Z5922,Z2017,Z2017⟩,⟨Z2820,Z6853,Z2820,Z2820⟩⟩,⟨⟨Z544,Z4770,Z7815,Z544⟩,⟨Z1404,Z5277,Z1404,Z1404⟩,⟨Z2198,Z6156,Z2198,Z2198⟩,⟨Z3047,Z7014,Z3047,Z3047⟩⟩,⟨⟨Z777,Z4916,Z777,Z777⟩,⟨(R u32 Z1581 32),Z5430,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2344 u77 77),Z6424,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7167,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3531,(R Z7460 u77 77),(R Z190 u66 66)⟩,⟨Z1116,Z5035,Z1116,Z1116⟩,⟨(R (R Z1896 u33 33) u53 53),Z5749,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2614 113),Z6740,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z349,Z3832,Z7617,Z349⟩,⟨(R u96 Z1247 96),Z5185,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z6000,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6892,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u74 Z595 74),Z4798,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1450 96),Z5311,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2234,Z6280,Z2234,Z2234⟩,⟨Z3105,Z7061,Z3105,Z3105⟩⟩,⟨⟨Z920,Z4936,Z920,Z920⟩,⟨(R u32 Z1632 32),Z5534,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),Z6480,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7313,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,Z7323,(R u1 Z4 1)⟩,⟨Z936,Z4941,Z936,Z936⟩,⟨(R u32 Z1642 32),Z5550,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6492,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3566,(R Z7470 u77 77),(R u1 Z199 1)⟩,⟨Z1126,Z5046,Z1126,Z1126⟩,⟨Z1905,Z5787,Z1905,Z1905⟩,⟨(R u116 Z2662 116),Z6765,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z354,Z3857,Z7631,Z354⟩,⟨(R u89 Z1293 89),Z5193,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2048 48),Z6024,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z6919,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z622,Z4812,Z622,Z622⟩,⟨(R u96 Z1458 96),Z5322,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2239,(R Z6294 u77 77),Z2239,Z2239⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7068 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,Z7368,(R u1 Z99 1)⟩,⟨(R Z984 u81 81),Z4967,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1658 96),Z5583,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z6616,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z247,Z3649,Z7500,Z247⟩,⟨Z1162,Z5070,Z1162,Z1162⟩,⟨(R u118 Z1953 118),Z5829,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2719 113),(R Z6792 u77 77),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z404,Z3875,Z7672,Z404⟩,⟨(R u89 Z1342 89),Z5224,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6070,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2965,Z6952,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u10 10),Z4854,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1521 32),Z5360,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z6342 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3180 u54 54),Z7098,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z139,Z3455,(R Z7399 u77 77),Z139⟩,⟨(R u116 Z1028 116),Z4992,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1798,Z5681,Z1798,Z1798⟩,⟨(R u48 Z2465 48),Z6691,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z289,Z3703,Z7545,Z289⟩,⟨Z1191,Z5107,Z1191,Z1191⟩,⟨Z1996,Z5862,Z1996,Z1996⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6817,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z518,Z4751,Z7791,Z518⟩,⟨(R u89 Z1389 89),Z5261,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u98 Z2170 98),Z6122,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6979,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4897,Z747,Z747⟩,⟨(R u96 Z1559 96),Z5396,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,Z6388,Z2313,Z2313⟩,⟨Z3251,Z7141,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z173,Z3510,(R Z7426 u77 77),Z173⟩,⟨Z1082,Z5015,Z1082,Z1082⟩,⟨(R u116 Z1852 116),Z5724,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2511 113),Z6723,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3820,Z7601,Z323⟩,⟨(R u32 Z1218 32),Z5148,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,Z5958,Z2022,Z2022⟩,⟨Z2832,Z6862,Z2832,Z2832⟩⟩,⟨⟨Z558,Z4778,Z7829,Z558⟩,⟨(R u32 Z1419 32),Z5288,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2208,Z6166,Z2208,Z2208⟩,⟨Z3052,Z7021,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4925,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5487,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),Z6442,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3319,(R Z7293 u77 77),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7329,(R u1 Z12 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4945,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5563,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6576,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R Z7483 u77 77),(R u1 Z206 1)⟩,⟨Z1133,Z5055,Z1133,Z1133⟩,⟨Z1917,Z5801,Z1917,Z1917⟩,⟨(R u116 Z2673 116),Z6771,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z360,Z3862,Z7656,Z360⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5197,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6038,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z6929,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z630,Z4820,Z630,Z630⟩,⟨Z1481,Z5332,Z1481,Z1481⟩,⟨(R u48 Z2243 48),(R Z6302 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3138,(R Z7074 u77 77),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3430,Z7374,(R u1 Z103 1)⟩,⟨Z989,Z4971,Z989,Z989⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5597,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2433 112),Z6624,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z262,Z3658,Z7508,Z262⟩,⟨Z1170,Z5074,Z1170,Z1170⟩,⟨(R u118 Z1958 118),Z5834,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2726 113),Z6798,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,Z7685,(R u1 Z424 1)⟩,⟨(R u74 Z1353 74),Z5229,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2130 u97 97),Z6086,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2988,Z6958,Z2988,Z2988⟩⟩,⟨⟨(R Z697 u10 10),Z4863,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1531 32),Z5365,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6350,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3189 118),Z7104,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z151,Z3463,(R Z7407 u77 77),Z151⟩,⟨(R u116 Z1035 116),Z4996,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1812 u97 97),Z5693,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2474 112),Z6700,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3710,Z7562,(R Z296 u66 66)⟩,⟨Z1195,Z5114,Z1195,Z1195⟩,⟨Z2006,Z5867,Z2006,Z2006⟩,⟨Z2787,Z6825,Z2787,Z2787⟩⟩,⟨⟨Z530,Z4758,Z7795,Z530⟩,⟨(R u89 Z1397 89),Z5266,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6137,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3030,Z7002,Z3030,Z3030⟩⟩,⟨⟨Z768,Z4904,Z768,Z768⟩,⟨(R u32 Z1573 32),Z5414,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6402,Z2327,Z2327⟩,⟨Z3261,Z7145,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z177,Z3521,(R Z7432 u77 77),Z177⟩,⟨(R Z1090 u81 81),Z5020,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5733,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6729,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z333,Z3825,Z7608,Z333⟩,⟨(R u96 Z1232 96),Z5171,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,Z5976,Z2026,Z2026⟩,⟨Z2836,Z6880,Z2836,Z2836⟩⟩,⟨⟨(R Z562 u73 73),Z4782,Z7850,(R Z562 u73 73)⟩,⟨(R u32 Z1430 32),Z5298,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z6238,Z2226,Z2226⟩,⟨Z3075,Z7034,Z3075,Z3075⟩⟩,⟨⟨Z883,Z4929,Z883,Z883⟩,⟨(R u96 Z1606 96),Z5507,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z6458,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3323,(R Z7299 u77 77),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3384,Z7336,(R u1 Z36 1)⟩,⟨Z968,Z4949,Z968,Z968⟩,⟨(R u96 Z1650 96),Z5573,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6592,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R Z7488 u77 77),(R u1 Z213 1)⟩,⟨(R u118 Z1139 118),Z5059,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1922 u97 97),Z5815,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6780 u77 77),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z378,Z3867,Z7660,Z378⟩,⟨(R (R Z1330 u10 10) u25 25),Z5201,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2074 112),Z6046,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6937 u77 77),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z639,Z4824,Z639,Z639⟩,⟨(R u89 Z1497 89),Z5342,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2254 48),(R Z6318 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,Z7082,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,Z7380,(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),Z4976,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1783,Z5637,Z1783,Z1783⟩,⟨(R u112 Z2437 112),Z6640,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z272,Z3668,Z7532,Z272⟩,⟨Z1180,Z5088,Z1180,Z1180⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5846,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2768 118),Z6805,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3885,Z7772,(R u74 Z504 74)⟩,⟨Z1370,Z5233,Z1370,Z1370⟩,⟨(R (R Z2135 u73 73) u97 97),Z6094,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2996 u114 114),Z6964,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z724,Z4877,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5375,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,Z6366,Z2301,Z2301⟩,⟨Z3222,Z7110,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z156,Z3495,(R Z7414 u77 77),Z156⟩,⟨(R Z1063 u17 17),Z5001,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z6708,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3756,Z7570,Z308⟩,⟨Z1199,Z5139,Z1199,Z1199⟩,⟨Z2014,Z5872,Z2014,Z2014⟩,⟨Z2807,Z6848,Z2807,Z2807⟩⟩,⟨⟨Z536,Z4767,Z7802,Z536⟩,⟨(R u89 Z1401 89),Z5271,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨Z3041,Z7009,Z3041,Z3041⟩⟩,⟨⟨(R Z773 u77 77),Z4911,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1578 32),Z5423,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z6418,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7155,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3527,(R Z7457 u77 77),Z187⟩,⟨Z1095,Z5031,Z1095,Z1095⟩,⟨Z1873,Z5745,Z1873,Z1873⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6735,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z345,Z3829,Z7614,Z345⟩,⟨(R u96 Z1242 96),Z5182,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5994,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z6887,Z2840,Z2840⟩⟩,⟨⟨Z590,Z4788,Z590,Z590⟩,⟨(R u96 Z1444 96),Z5305,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,Z6266,Z2231,Z2231⟩,⟨(R u116 Z3087 116),Z7054,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u50 Z899 50),Z4933,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1627 32),Z5524,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z6466,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,Z7308,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3392,Z7362,(R u1 Z89 1)⟩,⟨Z980,Z4956,Z980,Z980⟩,⟨(R u96 Z1654 96),Z5577,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6600,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,Z7494,(R u65 Z232 65)⟩,⟨Z1154,Z5065,Z1154,Z1154⟩,⟨(R Z1946 u34 34),Z5825,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6786 u77 77),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z391,Z3871,Z7666,Z391⟩,⟨(R u89 Z1337 89),Z5208,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2084,Z6054,Z2084,Z2084⟩,⟨Z2959,Z6946,Z2959,Z2959⟩⟩,⟨⟨Z671,Z4846,Z671,Z671⟩,⟨(R u89 Z1510 89),Z5355,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2261 48),(R Z6334 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3156,Z7088,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3447,Z7394,(R u65 Z127 65)⟩,⟨(R u116 Z1019 116),Z4981,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5652,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6648,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z282,Z3677,Z7538,Z282⟩,⟨Z1186,Z5100,Z1186,Z1186⟩,⟨Z1988,Z5853,Z1988,Z1988⟩,⟨(R u118 Z2775 118),Z6811,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4736,Z7778,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1380,Z5250,Z1380,Z1380⟩,⟨(R (R Z2161 u10 10) u34 34),Z6114,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3005,Z6973,Z3005,Z3005⟩⟩,⟨⟨Z740,Z4888,Z740,Z740⟩,⟨(R u96 Z1549 96),Z5380,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2308,Z6371,Z2308,Z2308⟩,⟨Z3234,Z7116,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z160,Z3503,(R Z7420 u77 77),Z160⟩,⟨Z1070,Z5007,Z1070,Z1070⟩,⟨(R u98 Z1845 98),Z5706,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2483 112),(R Z6716 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z315,Z3761,Z7576,Z315⟩,⟨(R u32 Z1210 32),Z5144,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z5938,Z2018,Z2018⟩,⟨Z2823,Z6856,Z2823,Z2823⟩⟩,⟨⟨Z545,Z4771,Z7816,Z545⟩,⟨Z1406,Z5279,Z1406,Z1406⟩,⟨Z2202,Z6158,Z2202,Z2202⟩,⟨Z3048,Z7015,Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4921,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5459,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u77 77),Z6434,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7168,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3533,(R Z7461 u77 77),(R Z191 u66 66)⟩,⟨(R Z1119 u54 54),Z5036,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5750,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),Z6741,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z350,Z3852,Z7627,Z350⟩,⟨Z1250,Z5186,Z1250,Z1250⟩,⟨(R u48 Z2041 48),Z6002,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6893,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z616,Z4799,Z616,Z616⟩,⟨(R u96 Z1451 96),Z5312,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2235,Z6282,Z2235,Z2235⟩,⟨Z3108,Z7064,Z3108,Z3108⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4937,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1633 32),Z5537,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2377 112),Z6482,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,Z7316,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,Z7324,(R u1 Z5 1)⟩,⟨Z941,Z4942,Z941,Z941⟩,⟨(R u96 Z1643 96),Z5558,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z6570,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R Z7471 u77 77),(R u1 Z200 1)⟩,⟨Z1127,Z5049,Z1127,Z1127⟩,⟨Z1906,Z5788,Z1906,Z1906⟩,⟨(R u116 Z2664 116),Z6766,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z356,Z3859,Z7632,Z356⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5194,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2050 48),Z6026,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z6920,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z625,Z4816,Z625,Z625⟩,⟨Z1466,Z5327,Z1466,Z1466⟩,⟨Z2240,(R Z6296 u77 77),Z2240,Z2240⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7069 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3424,Z7369,(R u1 Z100 1)⟩,⟨(R Z985 u81 81),Z4968,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1749 98),Z5584,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2430 112),Z6618,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z249,Z3651,Z7503,Z249⟩,⟨Z1164,Z5071,Z1164,Z1164⟩,⟨(R u98 Z1955 98),Z5830,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2720 113),Z6793,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z405,Z3876,Z7682,Z405⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5225,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6072,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2975,Z6955,Z2975,Z2975⟩⟩,⟨⟨(R Z693 u10 10),Z4857,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1522 32),Z5362,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z6344 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,Z7099,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3456,(R Z7402 u77 77),Z141⟩,⟨(R u116 Z1030 116),Z4993,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1800,Z5684,Z1800,Z1800⟩,⟨(R u48 Z2471 48),Z6692,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z293,Z3704,Z7548,Z293⟩,⟨Z1192,Z5109,Z1192,Z1192⟩,⟨Z1999,Z5864,Z1999,Z1999⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6820,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z519,Z4752,Z7792,Z519⟩,⟨(R u89 Z1390 89),Z5263,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6124,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6980,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z748,Z4900,Z748,Z748⟩,⟨(R u96 Z1560 96),Z5397,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,Z6394,Z2314,Z2314⟩,⟨Z3254,Z7142,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z174,Z3512,(R Z7427 u77 77),Z174⟩,⟨Z1083,Z5016,Z1083,Z1083⟩,⟨(R u116 Z1854 116),Z5727,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2512 113),Z6724,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z326,Z3821,Z7602,Z326⟩,⟨(R u32 Z1219 32),Z5160,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,Z5960,Z2023,Z2023⟩,⟨Z2833,Z6865,Z2833,Z2833⟩⟩,⟨⟨(R Z559 u73 73),Z4779,Z7830,(R Z559 u73 73)⟩,⟨(R u32 Z1420 32),Z5289,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z6168,Z2209,Z2209⟩,⟨Z3056,Z7031,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4926,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5499,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z6444,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,(R Z7294 u77 77),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3375,Z7331,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z960 u17 17) u51 51),Z4946,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5564,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6586,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u1 Z207 1),Z3614,(R Z7484 u77 77),(R u1 Z207 1)⟩,⟨(R u118 Z1134 118),Z5056,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1918 u97 97),Z5807,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2674 116),Z6775,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z366,Z3863,Z7657,Z366⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5198,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6040,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6932 u77 77),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z631,Z4821,Z631,Z631⟩,⟨Z1486,Z5334,Z1486,Z1486⟩,⟨(R u48 Z2247 48),(R Z6304 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3141,(R Z7075 u77 77),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,Z7375,(R u1 Z104 1)⟩,⟨Z992,Z4972,Z992,Z992⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5603,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2434 112),Z6626,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z263,Z3663,Z7510,Z263⟩,⟨Z1172,Z5077,Z1172,Z1172⟩,⟨(R u118 Z1960 118),Z5836,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2762 118),Z6799,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3881,Z7686,(R u74 Z497 74)⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨(R (R Z2131 u73 73) u97 97),Z6088,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2991,Z6959,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z714 74),Z4868,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1532 32),Z5368,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6354,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3193 118),Z7105,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z152,Z3464,(R Z7409 u77 77),Z152⟩,⟨Z1036,Z4997,Z1036,Z1036⟩,⟨(R Z1814 u97 97),Z5694,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2475 112),Z6702,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3712,Z7563,(R Z298 u66 66)⟩,⟨Z1196,Z5122,Z1196,Z1196⟩,⟨Z2007,Z5868,Z2007,Z2007⟩,⟨Z2795,Z6826,Z2795,Z2795⟩⟩,⟨⟨Z531,Z4760,Z7799,Z531⟩,⟨(R u89 Z1398 89),Z5267,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u98 Z2179 98),Z6138,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3032,Z7005,Z3032,Z3032⟩⟩,⟨⟨Z769,Z4905,Z769,Z769⟩,⟨(R u32 Z1575 32),Z5417,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6404,Z2329,Z2329⟩,⟨Z3262,Z7149,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z184,Z3522,(R Z7433 u77 77),Z184⟩,⟨(R Z1091 u81 81),Z5021,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5738,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6732,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z340,Z3826,Z7609,Z340⟩,⟨(R u96 Z1235 96),Z5173,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,Z5978,Z2027,Z2027⟩,⟨Z2837,Z6882,Z2837,Z2837⟩⟩,⟨⟨(R Z564 u73 73),Z4783,Z7852,(R Z564 u73 73)⟩,⟨(R u32 Z1431 32),Z5302,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,Z6244,Z2228,Z2228⟩,⟨(R Z3077 u52 52),Z7035,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z894,Z4930,Z894,Z894⟩,⟨(R u96 Z1607 96),Z5508,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z6460,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R Z7300 u77 77),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3385,Z7339,(R u1 Z38 1)⟩,⟨Z970,Z4950,Z970,Z970⟩,⟨(R u96 Z1651 96),Z5574,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6594,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7489,(R u65 Z221 65)⟩,⟨(R u118 Z1140 118),Z5062,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1923 u97 97),Z5816,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6781 u77 77),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z379,Z3868,Z7663,Z379⟩,⟨(R Z1333 u10 10),Z5202,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),Z6048,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R Z6938 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z640,Z4825,Z640,Z640⟩,⟨(R u89 Z1499 89),Z5344,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2255 48),(R Z6320 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3151,Z7083,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3443,Z7382,(R u65 Z118 65)⟩,⟨(R Z1015 u52 52),Z4977,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5642,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2453,Z6642,Z2453,Z2453⟩⟩,⟨⟨Z276,Z3670,Z7535,Z276⟩,⟨Z1181,Z5091,Z1181,Z1181⟩,⟨Z1977,Z5849,Z1977,Z1977⟩,⟨(R u118 Z2769 118),Z6806,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4733,Z7773,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1377,Z5234,Z1377,Z1377⟩,⟨Z2136,Z6098,Z2136,Z2136⟩,⟨(R Z2997 u114 114),Z6968,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z735,Z4878,Z735,Z735⟩,⟨(R u96 Z1546 96),Z5376,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,Z6367,Z2302,Z2302⟩,⟨Z3223,Z7111,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z157,Z3498,(R Z7415 u77 77),Z157⟩,⟨(R (R Z1065 u17 17) u53 53),Z5002,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5700,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2480 112),Z6710,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3758,Z7571,Z309⟩,⟨Z1200,Z5140,Z1200,Z1200⟩,⟨Z2015,(R Z5895 u77 77),Z2015,Z2015⟩,⟨(R (R Z2810 u51 51) u53 53),Z6849,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z538,Z4768,Z7812,Z538⟩,⟨(R u89 Z1402 89),Z5274,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2191,Z6144,Z2191,Z2191⟩,⟨Z3044,Z7012,Z3044,Z3044⟩⟩,⟨⟨(R Z774 u77 77),Z4913,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1579 32),Z5425,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,Z6420,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7156,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3528,(R Z7458 u77 77),(R Z188 u66 66)⟩,⟨Z1101,Z5033,Z1101,Z1101⟩,⟨(R (R Z1892 u33 33) u53 53),Z5746,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6736,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z3830,Z7615,Z347⟩,⟨(R u96 Z1244 96),Z5183,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z5996,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2861 u52 52) u54 54),Z6888,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R Z591 u10 10),Z4794,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1445 96),Z5306,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z6267,Z2232,Z2232⟩,⟨(R u116 Z3092 116),Z7055,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u50 Z902 50),Z4934,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1628 32),Z5526,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z6468,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z7311,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3393,Z7363,(R u1 Z90 1)⟩,⟨Z981,Z4958,Z981,Z981⟩,⟨(R u96 Z1655 96),Z5579,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z6602,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,Z7497,(R u65 Z233 65)⟩,⟨Z1159,Z5067,Z1159,Z1159⟩,⟨(R Z1948 u54 54),Z5826,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6789 u77 77),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z400,Z3872,Z7669,Z400⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5211,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6056,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2962,Z6947,Z2962,Z2962⟩⟩,⟨⟨Z679,Z4848,Z679,Z679⟩,⟨(R Z1516 u77 77),Z5356,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2269 112),(R Z6336 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3157,Z7091,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,Z7395,(R u65 Z128 65)⟩,⟨(R u116 Z1022 116),Z4983,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5658,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6650,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z283,Z3680,Z7539,Z283⟩,⟨Z1187,Z5101,Z1187,Z1187⟩,⟨Z1989,Z5856,Z1989,Z1989⟩,⟨(R u118 Z2776 118),Z6814,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4737,Z7779,(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1382 u25 25),Z5252,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6116,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3006,Z6974,Z3006,Z3006⟩⟩,⟨⟨Z741,Z4889,Z741,Z741⟩,⟨(R u96 Z1556 96),Z5390,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,Z6372,Z2310,Z2310⟩,⟨Z3235,Z7117,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z161,Z3505,(R Z7421 u77 77),Z161⟩,⟨Z1071,Z5010,Z1071,Z1071⟩,⟨(R u98 Z1846 98),Z5707,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2484 112),Z6718,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3762,Z7577,Z320⟩,⟨(R u32 Z1212 32),Z5145,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,Z5943,Z2019,Z2019⟩,⟨Z2828,Z6859,Z2828,Z2828⟩⟩,⟨⟨Z546,Z4772,Z7817,Z546⟩,⟨Z1411,Z5280,Z1411,Z1411⟩,⟨Z2203,Z6160,Z2203,Z2203⟩,⟨Z3049,Z7018,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4922,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5464,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u77 77),Z6436,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7169,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3536,(R Z7464 u77 77),(R Z193 u66 66)⟩,⟨(R Z1121 u54 54),Z5041,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1899,Z5751,Z1899,Z1899⟩,⟨(R u113 Z2616 113),Z6744,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z351,Z3854,Z7628,Z351⟩,⟨(R u89 Z1281 89),Z5189,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2044 48),Z6014,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6894,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z619,Z4803,Z619,Z619⟩,⟨(R u96 Z1452 96),Z5313,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,Z6284,Z2236,Z2236⟩,⟨Z3109,Z7065,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4938,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1635 32),Z5538,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2378 112),Z6484,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7325,(R u1 Z8 1)⟩,⟨(R Z957 u17 17),Z4943,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1644 96),Z5560,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6572,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3579,(R Z7472 u77 77),(R u1 Z201 1)⟩,⟨(R u118 Z1128 118),Z5050,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1911,Z5791,Z1911,Z1911⟩,⟨(R u116 Z2671 116),Z6767,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z357,Z3860,Z7652,Z357⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5195,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2058 112),Z6030,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6924,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z627,Z4817,Z627,Z627⟩,⟨Z1475,Z5328,Z1475,Z1475⟩,⟨Z2241,(R Z6298 u77 77),Z2241,Z2241⟩,⟨Z3132,(R Z7070 u77 77),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3425,Z7370,(R u1 Z101 1)⟩,⟨(R Z986 u81 81),Z4969,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5585,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2431 112),Z6620,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z258,Z3652,Z7504,Z258⟩,⟨Z1165,Z5072,Z1165,Z1165⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5831,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u113 Z2724 113),Z6794,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3877,Z7683,(R u1 Z417 1)⟩,⟨(R u74 Z1347 74),Z5226,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,Z6074,Z2110,Z2110⟩,⟨Z2984,Z6956,Z2984,Z2984⟩⟩,⟨⟨(R Z694 u10 10),Z4858,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1523 32),Z5363,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R Z6346 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3182 u54 54),Z7100,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z148,Z3460,(R Z7403 u77 77),Z148⟩,⟨(R u116 Z1031 116),Z4994,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1809,Z5685,Z1809,Z1809⟩,⟨(R u112 Z2472 112),Z6694,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3706,Z7550,(R Z294 u66 66)⟩,⟨Z1193,Z5110,Z1193,Z1193⟩,⟨Z2001,Z5865,Z2001,Z2001⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6821,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z522,Z4754,Z7793,Z522⟩,⟨Z1394,Z5264,Z1394,Z1394⟩,⟨(R u74 Z2172 74),Z6134,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3026,Z6981,Z3026,Z3026⟩⟩,⟨⟨Z749,Z4902,Z749,Z749⟩,⟨(R u96 Z1561 96),Z5403,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,Z6398,Z2315,Z2315⟩,⟨Z3258,Z7143,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z175,Z3517,(R Z7430 u77 77),Z175⟩,⟨Z1084,Z5018,Z1084,Z1084⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5730,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u113 Z2515 113),Z6727,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z3823,Z7604,Z329⟩,⟨(R u32 Z1221 32),Z5164,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,(R Z5970 u77 77),Z2024,Z2024⟩,⟨Z2834,Z6866,Z2834,Z2834⟩⟩,⟨⟨(R Z560 u73 73),Z4780,Z7831,(R Z560 u73 73)⟩,⟨(R u32 Z1425 32),Z5291,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,(R Z6234 u77 77),Z2212,Z2212⟩,⟨Z3068,Z7032,Z3068,Z3068⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4927,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5501,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z6446,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,(R Z7295 u77 77),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z7334,(R u65 Z24 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4947,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5565,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6588,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u1 Z211 1),Z3615,(R Z7486 u77 77),(R u1 Z211 1)⟩,⟨(R u118 Z1137 118),Z5057,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1919 u97 97),Z5810,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6776,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z372,Z3864,Z7658,Z372⟩,⟨Z1307,Z5199,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R Z6042 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2936 113),(R Z6933 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z634,Z4822,Z634,Z634⟩,⟨(R Z1488 u25 25),Z5337,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2248 48),(R Z6314 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3143,(R Z7078 u77 77),Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,Z7376,(R u65 Z115 65)⟩,⟨Z997,Z4973,Z997,Z997⟩,⟨Z1765,Z5624,Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z6628,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z267,Z3665,Z7511,Z267⟩,⟨Z1175,Z5078,Z1175,Z1175⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5837,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 Z2763 118),Z6802,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3882,Z7687,(R u74 Z498 74)⟩,⟨Z1368,Z5231,Z1368,Z1368⟩,⟨(R (R Z2133 u73 73) u97 97),Z6090,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2993 u114 114),Z6962,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z715 74),Z4870,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1533 32),Z5373,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z6356,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,Z7106,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z153,Z3465,(R Z7410 u77 77),Z153⟩,⟨Z1042,Z4999,Z1042,Z1042⟩,⟨(R Z1815 u97 97),Z5695,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2476 112),Z6704,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3719,Z7566,(R Z299 u66 66)⟩,⟨Z1197,Z5132,Z1197,Z1197⟩,⟨Z2009,Z5870,Z2009,Z2009⟩,⟨Z2796,Z6827,Z2796,Z2796⟩⟩,⟨⟨Z533,Z4762,Z7800,Z533⟩,⟨(R u89 Z1399 89),Z5268,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z6139,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3037,Z7006,Z3037,Z3037⟩⟩,⟨⟨(R Z771 u77 77),Z4907,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1576 32),Z5420,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,Z6414,Z2333,Z2333⟩,⟨Z3264,Z7150,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z185,Z3524,(R Z7453 u77 77),Z185⟩,⟨(R Z1093 u81 81),Z5029,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u116 Z1864 116),Z5743,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6733 u77 77),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z341,Z3827,Z7610,Z341⟩,⟨(R u96 Z1238 96),Z5177,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,Z5980,Z2028,Z2028⟩,⟨Z2838,Z6883,Z2838,Z2838⟩⟩,⟨⟨Z565,Z4784,Z565,Z565⟩,⟨(R u32 Z1432 32),Z5303,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z6260,Z2229,Z2229⟩,⟨(R Z3078 u52 52),Z7036,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z895,Z4931,Z895,Z895⟩,⟨(R u96 Z1608 96),Z5513,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z6462,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R Z7304 u77 77),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3388,Z7340,(R u1 Z41 1)⟩,⟨Z972,Z4951,Z972,Z972⟩,⟨(R u96 Z1652 96),Z5575,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6596,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,Z7492,(R u65 Z226 65)⟩,⟨Z1142,Z5063,Z1142,Z1142⟩,⟨Z1924,Z5823,Z1924,Z1924⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6784 u77 77),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z380,Z3869,Z7664,Z380⟩,⟨(R u89 Z1335 89),Z5203,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2079,Z6050,Z2079,Z2079⟩,⟨(R u50 Z2957 50),(R Z6939 u77 77),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z643,Z4837,Z643,Z643⟩,⟨(R u89 Z1503 89),Z5346,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2259 48),(R Z6322 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3152,Z7086,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,Z7392,(R u65 Z125 65)⟩,⟨Z1017,Z4978,Z1017,Z1017⟩,⟨(R Z1787 u33 33),Z5646,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2456 48),Z6644,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z277,Z3672,Z7536,Z277⟩,⟨Z1184,Z5092,Z1184,Z1184⟩,⟨Z1978,Z5851,Z1978,Z1978⟩,⟨(R u118 Z2770 118),Z6809,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4734,Z7774,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1378,Z5237,Z1378,Z1378⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6110 u77 77),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R Z2998 u114 114),Z6969,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z736,Z4880,Z736,Z736⟩,⟨(R u96 Z1547 96),Z5377,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2304,Z6368,Z2304,Z2304⟩,⟨Z3225,Z7114,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z158,Z3500,(R Z7416 u77 77),Z158⟩,⟨(R (R Z1067 u17 17) u53 53),Z5004,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1843 u52 52),Z5701,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2481 112),Z6712,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3759,Z7574,Z310⟩,⟨(R u32 Z1206 32),Z5142,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,Z5918,Z2016,Z2016⟩,⟨(R (R Z2813 u51 51) u53 53),Z6852,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z543,Z4769,Z7813,Z543⟩,⟨Z1403,Z5275,Z1403,Z1403⟩,⟨Z2193,Z6154,Z2193,Z2193⟩,⟨Z3046,Z7013,Z3046,Z3046⟩⟩,⟨⟨Z775,Z4915,Z775,Z775⟩,⟨(R u32 Z1580 32),Z5427,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u77 77),Z6422,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7157,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3530,(R Z7459 u77 77),(R Z189 u66 66)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R (R Z1894 u33 33) u53 53),Z5748,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6739,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z348,Z3831,Z7616,Z348⟩,⟨(R u96 Z1245 96),Z5184,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z5998,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2865 u52 52),Z6889,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z593 74),Z4796,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1446 96),Z5309,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨Z3101,Z7059,Z3101,Z3101⟩⟩,⟨⟨(R Z904 u17 17),Z4935,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1629 32),Z5529,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z6478,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z7312,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3394,Z7366,(R u1 Z91 1)⟩,⟨Z982,Z4960,Z982,Z982⟩,⟨(R u96 Z1656 96),Z5580,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z6604,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3645,Z7498,(R u65 Z239 65)⟩,⟨Z1160,Z5068,Z1160,Z1160⟩,⟨(R (R Z1950 u34 34) u54 54),Z5827,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6790 u77 77),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z401,Z3873,Z7670,Z401⟩,⟨(R u89 Z1340 89),Z5212,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2105 u33 33),Z6066,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u50 Z2963 50),Z6950,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z680,Z4851,Z680,Z680⟩,⟨Z1519,Z5357,Z1519,Z1519⟩,⟨(R u112 Z2273 112),(R Z6338 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7093,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,Z7396,(R u65 Z129 65)⟩,⟨(R u116 Z1024 116),Z4985,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1796,Z5671,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z6652,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z287,Z3699,Z7542,Z287⟩,⟨Z1188,Z5104,Z1188,Z1188⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R u118 Z2780 118),Z6815,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z512,Z4740,Z7780,Z512⟩,⟨(R Z1383 u25 25),Z5255,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u98 Z2164 98),Z6118,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3009,Z6975,Z3009,Z3009⟩⟩,⟨⟨Z742,Z4893,Z742,Z742⟩,⟨(R u96 Z1557 96),Z5391,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,Z6374,Z2311,Z2311⟩,⟨Z3236,Z7137,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z164,Z3506,(R Z7422 u77 77),Z164⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5712,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2485 112),Z6719,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z321,Z3763,Z7597,Z321⟩,⟨(R u32 Z1215 32),Z5146,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z5954,Z2020,Z2020⟩,⟨Z2829,Z6860,Z2829,Z2829⟩⟩,⟨⟨Z547,Z4773,Z7827,Z547⟩,⟨Z1413,Z5286,Z1413,Z1413⟩,⟨Z2204,Z6162,Z2204,Z2204⟩,⟨Z3050,Z7019,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4923,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5483,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2347 u77 77),Z6438,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7170,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z194,Z3540,(R Z7465 u77 77),Z194⟩,⟨Z1122,Z5042,Z1122,Z1122⟩,⟨Z1900,Z5752,Z1900,Z1900⟩,⟨(R u113 Z2617 113),Z6745,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z352,Z3855,Z7629,Z352⟩,⟨(R u89 Z1284 89),Z5191,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2045 48),Z6020,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6897,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z620,Z4805,Z620,Z620⟩,⟨(R u96 Z1456 96),Z5317,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2237,Z6288,Z2237,Z2237⟩,⟨Z3115,Z7066,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4939,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5540,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),Z6486,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z7319,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36313 ok36313)
