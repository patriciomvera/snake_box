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
private def s24991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420241635954756255760) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 9224443968341068857352) (lf 50033081294923) (lf 50033081294923)) (lf 131407411798191)) (node (node (lf 5033287691) (lf 9371702677753190219800) (lf 5033287691) (lf 5033287691)) (node (lf 131404458746023) (lf 9372081014206750490710) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 9076536752677232869390) (lf 14027432081) (lf 14027432081)) (lf 9445854497302812229816)) (node (node (lf 82209907429036952849072140) (lf 7526983236581629083676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 909815645481811990) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 9002956946363166375958) (lf 14564368537) (lf 14564368537)) (lf 3195149)) (node (node (lf 14698143883) (lf 7379508369780556333096) (lf 14698143883) (lf 14698143883)) (node (lf 17114325175) (lf 1157560358258262098) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 9224263843047671382058) (lf 1826977) (lf 1826977)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 9371783738148436525072) (lf 4764803079) (lf 4764803079)) (node (lf 1342104577880981547) (lf 9150512902146787754038) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1495245659191222346) (lf 7305649320498383061004) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 16443662547)) (node (node (lf 42334217707533) (lf 9297942723055982067736) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 1157516372826439688) (lf 11879702673) (lf 11879702673)) (node (lf 133055538430163) (lf 9002902898769591320590) (lf 133055538430163) (lf 133055538430163)) (lf 2072701)) (node (node (lf 14295670941) (lf 7600842270470639566876) (lf 14295670941) (lf 14295670941)) (node (lf 67624059232299) (lf 945846090358997028) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675210) (lf 7453250307880231714852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473689)) (node (node (lf 1810589) (lf 7822257249148155150376) (lf 1810589) (lf 1810589)) (node (lf 1548473) (lf 5534662808028219293704) (lf 1548473) (lf 1548473)) (node (lf 2023655) (lf 9002920943954426413126) (lf 2023655) (lf 2023655)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 7600761203478323494936) (lf 13356032135) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 9371909862027747311674) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139655) (lf 8781415867995595816972) (lf 44535523139655) (lf 44535523139655)) (lf 139104933028021)) (node (node (lf 918828892453732493) (lf 7379535382582227583000) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 1157518572118163468) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1761367) (lf 6125057705276382412822) (lf 1761367) (lf 1761367)) (lf 9445881518900173848766)) (node (node (lf 84023517438318590189256710) (lf 6862945487022662680606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389107771) (lf 1157533967294447658) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 9224317882944665042980) (lf 16980353237) (lf 16980353237)) (lf 3195179)) (node (node (lf 270365) (lf 9372026945722454507560) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 6272631650169745866760) (lf 1630279) (lf 1630279)) (node (lf 136355549855912) (lf 9076897073632771997770) (lf 136355549855912) (lf 136355549855912)) (lf 3309943))) (node (node (node (lf 110511187370119) (lf 9297870665461944008728) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349415) (lf 8855419053356566134862) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781587041621250719886) (lf 6051207674188580175886) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204310421687)) (node (node (lf 96217938911367) (lf 8043708241229526974488) (lf 96217938911367) (lf 96217938911367)) (node (lf 65425170161687) (lf 891801246435426318) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076770979996205891734) (lf 7305676347593705472022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293443)) (node (node (lf 963870386419851398) (lf 7600977379558972555294) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 1157559257941311558) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 7748542329347709157414) (lf 17114587355) (lf 17114587355)) (lf 3473729)) (node (node (lf 12081004709) (lf 7896026214343152943150) (lf 12081004709) (lf 12081004709)) (node (lf 1035941177416278150) (lf 7453250292487068925960) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15772262573) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 8043555114444149587984) (lf 155655) (lf 155655)) (node (lf 101716168335525) (lf 9371765743541136310324) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486237360290619402) (lf 6051171644292049518604) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 8855513644349823500462)) (node (node (lf 11476770955) (lf 7600833261072361553944) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 9372081028500401651824) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855378520966094717072) (lf 7453232281387094294542) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727731871803)) (node (node (lf 97316511015053) (lf 6420223628153316507676) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 1157559254720086038) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9224443976037650251798) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 119857371906186) (lf 8043591156435308150824) (lf 119857371906186) (lf 119857371906186)) (node (lf 516157) (lf 1157562559160598638) (lf 516157) (lf 516157)) (node (lf 1777873) (lf 9076707904856236048426) (lf 1777873) (lf 1777873)) (lf 3227987))) (node (node (node (lf 2617434119) (lf 7896134284241535614992) (lf 2617434119) (lf 2617434119)) (node (lf 102816082665643) (lf 8855401025763917086774) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679563) (lf 9002749775282748817420) (lf 1679563) (lf 1679563)) (lf 2023667)) (node (node (lf 95117487743115) (lf 7600869289869380583448) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 909815644542287880) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230546) (lf 9002920913168100835342) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16980599005)) (node (node (lf 14228553884) (lf 7896044218846057807900) (lf 14228553884) (lf 14228553884)) (node (lf 12685107371) (lf 765703206922960934) (lf 12685107371) (lf 12685107371)) (node (lf 6241869853) (lf 9224137738959569895460) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 52228882882575) (lf 7600959370658021179432) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 7305550239107557474312) (lf 1515697) (lf 1515697)) (node (lf 16040911047) (lf 9076743949046417866822) (lf 16040911047) (lf 16040911047)) (lf 3244399))) (node (node (node (lf 22541129293829) (lf 6420178589958019465240) (lf 22541129293829) (lf 22541129293829)) (node (lf 103915460059301) (lf 9372062992111659581512) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197523471) (lf 7748524300655548481548) (lf 61028197523471) (lf 61028197523471)) (lf 1135043461982863540)) (node (node (lf 43433863553039) (lf 7822320290746845429784) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548469) (lf 1157536164304470028) (lf 1548469) (lf 1548469)) (node (lf 52232641470487) (lf 7748371183765775745046) (lf 52232641470487) (lf 52232641470487)) (lf 1056889)) (node (node (lf 100615985504407) (lf 7895963155152276619294) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 1157540564364312618) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 7305676356389798494246) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 1319069) (lf 7600842279266732589100) (lf 1319069) (lf 1319069)) (node (lf 1468216364308684806) (lf 8781388844198808289288) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1958123) (lf 9224471030620763357266) (lf 1958123) (lf 1958123)) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 6641584554839210524696) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049810447) (lf 9372026966613175435342) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465229) (lf 7453160223793056235534) (lf 5436465229) (lf 5436465229)) (lf 9372063017957968232630)) (node (node (lf 7600770206283894702214) (lf 7896161310237346398232) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577405111) (lf 945844441963970574) (lf 16577405111) (lf 16577405111)) (node (lf 5973401685) (lf 9002776802378071228438) (lf 5973401685) (lf 5973401685)) (lf 3416479)) (node (node (lf 10330573028833030774792) (lf 9372026940224896368670) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309039) (lf 945866983227408458) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 9076743931454231822374) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 1324087980348203014) (lf 9371783754641110941742) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1477229061658452038) (lf 9224137723566407106568) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 131957100478636) (lf 5756068777307456864272)))) (node (node (node (node (lf 1130630) (lf 7895990169053459496976) (lf 1130630) (lf 1130630)) (node (lf 11342766217) (lf 9371909858729212428340) (lf 11342766217) (lf 11342766217)) (node (lf 120410282221707) (lf 7748272099076415275020) (lf 120410282221707) (lf 120410282221707)) (lf 1974385)) (node (node (lf 13624270987) (lf 6862972505321892069400) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 141303216980001) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846528083) (lf 7305676343195658960910) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204713140467)) (node (node (lf 7674566190327676371080) (lf 7600815248872875294748) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 891802890870751265) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 7305658340891777351716) (lf 67626072694859) (lf 67626072694859)) (lf 3408145)) (node (node (lf 1286173) (lf 7600878305864728363048) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 5239505895649074839560) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 9224317886243199926314) (lf 1712289) (lf 1712289)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 9372062961325334003728) (lf 10134560903) (lf 10134560903)) (node (lf 837765199746654346) (lf 9372062982216054931510) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712333) (lf 7305658327697637818380) (lf 1712333) (lf 1712333)) (lf 2007157)) (node (node (lf 112711552835723) (lf 7527091320773662916632) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308986037) (lf 1157560353292206088) (lf 16308986037) (lf 16308986037)) (node (lf 16443416787) (lf 9076743918260092289038) (lf 16443416787) (lf 16443416787)) (lf 69827243728991)) (node (node (lf 47830433718291) (lf 9371909845535072895004) (lf 47830433718291) (lf 47830433718291)) (node (lf 1532075) (lf 1157536166049300518) (lf 1532075) (lf 1532075)) (node (lf 8389369933) (lf 9076689887159191650340) (lf 8389369933) (lf 8389369933)) (lf 3408159)) (node (node (lf 86441664369572614550765582) (lf 9150485872852442087464) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 9002650693891923230728) (lf 2105521) (lf 2105521)) (node (lf 15503777959) (lf 9224444002425929318470) (lf 15503777959) (lf 15503777959)) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 7379409281792660979736) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234445) (lf 9372026965513663807564) (lf 11611234445) (lf 11611234445)) (node (lf 113813078204559) (lf 9224263826554996965388) (lf 113813078204559) (lf 113813078204559)) (lf 69827109511255)) (node (node (lf 81605370723237347941498886) (lf 9150485864056349065240) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2007221) (lf 1157560353560641548) (lf 2007221) (lf 2007221)) (node (lf 65427317907479) (lf 6272640665065582018582) (lf 65427317907479) (lf 65427317907479)) (lf 2105593)) (node (node (lf 118209782161559) (lf 6715398556030482104350) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 1157560355573907498) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 9002776811174164250662) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 29140078370853) (lf 9371765739143089799212) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 7305658325498614562824) (lf 127007486189767) (lf 127007486189767)) (lf 16846282987) (lf 3195259))) (node (node (node (lf 900812294115631238) (lf 7527028270378879615000) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318524477583) (lf 9371927890719907987540) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 9076473702282449567758) (lf 7583965257) (lf 7583965257)) (lf 2039929)) (node (node (lf 7600842271574514024582) (lf 9371909843336049639448) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292311) (lf 1157560353694859278) (lf 12819292311) (lf 12819292311)) (node (lf 8120901705) (lf 9002902903167637831702) (lf 8120901705) (lf 8120901705)) (lf 3547567)) (node (node (lf 7969822190145161576584) (lf 7600833269868454576168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 1107996569813041226) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 9224443984833743274022) (lf 778329) (lf 778329)) (lf 3342663)) (node (node (lf 127004935774343) (lf 8043708253324154880046) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646791) (lf 7748542312855034740744) (lf 1646791) (lf 1646791)) (lf 69826572574799) (lf 7895891089861657165840)))) (node (node (node (node (lf 1105927) (lf 7896026197850478526480) (lf 1105927) (lf 1105927)) (node (lf 12416524425) (lf 9372080995515052818484) (lf 12416524425) (lf 12416524425)) (node (lf 1053955576194228362) (lf 6124994649384040972300) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1974481)) (node (node (lf 1155085) (lf 7822203197156533583896) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1157503178686709768) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846519826) (lf 9076563774274997141518) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 9372081034555501134010)) (node (node (lf 5570224147) (lf 9371702679952213475356) (lf 5570224147) (lf 5570224147)) (node (lf 12416524441) (lf 909817295487451172) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 9002758795676143108132) (lf 16846151899) (lf 16846151899)) (lf 3277079)) (node (node (lf 10478164998020239958028) (lf 9150404808059149271080) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564857) (lf 7748263089678137262088) (lf 1564857) (lf 1564857)) (node (lf 1990891) (lf 9076897056040585953322) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 6346382606463792283672) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9298086856935755857978) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 9076545758776975998988) (lf 14832738445) (lf 14832738445)) (lf 66528305913909)) (node (node (lf 774704907479523466) (lf 8043600154838469885976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16241868980) (lf 1157515273583230988) (lf 16241868980) (lf 16241868980)) (node (lf 1777877) (lf 9224443971639603740686) (lf 1777877) (lf 1777877)) (lf 140204578824415)) (node (node (lf 30238650327059) (lf 6346436652957855711262) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 1157559255793827878) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 9076707901557701165092) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 14966841503) (lf 9150512894450206359592) (lf 14966841503) (lf 14966841503)) (node (lf 14228750536) (lf 7305586267904576503816) (lf 14228750536) (lf 14228750536)) (node (lf 16712081577) (lf 9002956974950468698186) (lf 16712081577) (lf 16712081577)) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 7895918115857467949080) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611185293) (lf 8855401038958056620110) (lf 11611185293) (lf 11611185293)) (node (lf 131405532684431) (lf 9076743917160580661260) (lf 131405532684431) (lf 131405532684431)) (lf 1684415537923154006)) (node (node (lf 87420906365063) (lf 7896125281440327368728) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 747686058359308302) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 8781397859094644441110) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 819742003801809030) (lf 8855220868584682405918) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16980091061) (lf 1157536168196784198) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 7748524314949199642662) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9372026947921477763116) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151111) (lf 9002758780282980319240) (lf 118211393151111) (lf 118211393151111)) (lf 16846250155) (lf 3416479))) (node (node (node (lf 1006739467) (lf 8043537104443686584344) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 9298140915524447191126) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448521) (lf 7305649321597894688782) (lf 14027448521) (lf 14027448521)) (lf 13872528070710125068344)) (node (node (lf 44531361898509) (lf 9372062965723380514840) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 1157516373765963798) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 8781559988681230073878) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 12550643851) (lf 7600842277067709333544) (lf 12550643851) (lf 12550643851)) (node (lf 12819325087) (lf 1157555960211685458) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 7748524317148222898218) (lf 1827037) (lf 1827037)) (lf 3244363)) (node (node (lf 1035927981531660455) (lf 8855401021365870575662) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1712329) (lf 9224281838754483224584) (lf 1712329) (lf 1712329)) (lf 1648379043718479918) (lf 7895909104260166680592))))) (node (node (node (node (node (lf 90117) (lf 6715389541134645952528) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 9372026949020989390894) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 9076897037348888281096) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140203773255855)) (node (node (lf 5033517067) (lf 6420241640352802766872) (lf 5033517067) (lf 5033517067)) (node (lf 131404458745999) (lf 9372026973210245202010) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 9224110705267177717774) (lf 16174948553) (lf 16174948553)) (lf 2056315)) (node (node (lf 82209907429036952849072136) (lf 7600770212876601507868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 1157540563022135318) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 9076743922658138800150) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 14698373279) (lf 7600869298665473605672) (lf 14698373279) (lf 14698373279)) (node (lf 12819226783) (lf 1157562557281550418) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 7748542331546732412970) (lf 1810649) (lf 1810649)) (lf 3457357))) (node (node (node (lf 1543626759) (lf 7600977371862391160848) (lf 1543626759) (lf 1543626759)) (node (lf 1342097980676988938) (lf 9371873831031705026614) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1495245659191222284) (lf 7453223273088327909388) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 2007283)) (node (node (lf 42334217805837) (lf 9371729699350954491928) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 765700456466169864) (lf 11879686313) (lf 11879686313)) (node (lf 133055538446547) (lf 9076689875064563744782) (lf 133055538446547) (lf 133055538446547)) (lf 14020102025499227422780)) (node (node (lf 12080873624) (lf 7895990175650529263644) (lf 12080873624) (lf 12080873624)) (node (lf 1414197357364871227) (lf 1157555957124677668) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1810525) (lf 7748398213060121411620) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 14832345229) (lf 7896044225443127574568) (lf 14832345229) (lf 14832345229)) (node (lf 1548465) (lf 6051171642093026263048) (lf 1548465) (lf 1548465)) (node (lf 1892551) (lf 9224281872839343685702) (lf 1892551) (lf 1892551)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 7895909108658213191704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068316686594672459788) (lf 9372026955618059157562) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028197556295) (lf 9002776796880513089548) (lf 61028197556295) (lf 61028197556295)) (lf 136905641074869)) (node (node (lf 1171471) (lf 7600896311467144855576) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 891801246301208588) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 6272631657866327261206) (lf 48934106587207) (lf 48934106587207)) (lf 2105473)) (node (node (lf 84023517546404981246148614) (lf 7379454321087469649950) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 909820594022334506) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 9076870031144286797860) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 270361) (lf 9372062974519473537064) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 7305649318299359805448) (lf 47834058006599) (lf 47834058006599)) (node (lf 131956832010408) (lf 9224471026222716846154) (lf 131956832010408) (lf 131956832010408)) (lf 3342711))) (node (node (node (lf 110512261111943) (lf 9371657641756916432920) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637770743847) (lf 9298140911126400680014) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297806) (lf 6124994650483552600078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204310323383)) (node (node (lf 113810124955783) (lf 9150512885654113337368) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424633159703) (lf 1157533965415399438) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 7453250300183650320406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3318163)) (node (node (lf 1253401) (lf 7896125284738862252062) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 1157560357452955718) (lf 4228341815) (lf 4228341815)) (node (lf 14967070879) (lf 9002920926362240368678) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 1368103) (lf 9150404811357684154414) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 8781415865796572561416) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16174915757) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 9371720687753653223440) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 9371864822732938641460) (lf 11342766245) (lf 11342766245)) (node (lf 120410416455883) (lf 6124958620587021942796) (lf 120410416455883) (lf 120410416455883)) (lf 9372026984762365821102)) (node (node (lf 13624254603) (lf 7895981166252251250712) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 9372081032898448162936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 7748380186566983991310) (lf 1728595) (lf 1728595)) (lf 69827243499579)) (node (node (lf 114908697059469) (lf 6641584557038233780252) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 1157560354231730198) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 9076897045045469675542) (lf 67626206978123) (lf 67626206978123)) (lf 3244303)) (node (node (lf 119859250970780) (lf 9150395800859894513704) (lf 119859250970780) (lf 119859250970780)) (node (lf 516153) (lf 1157560360539963508) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 8781596028473365381162) (lf 2105561) (lf 2105561)) (lf 3277139))) (node (node (node (lf 4764917767) (lf 9371873810140984098832) (lf 4764917767) (lf 4764917767)) (node (lf 96218878664843) (lf 9298122883533751631926) (lf 96218878664843) (lf 96218878664843)) (node (lf 13758980237) (lf 9076536751577721241612) (lf 13758980237) (lf 13758980237)) (lf 16846315731)) (node (node (lf 112709673787531) (lf 7896017195049270280216) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686353) (lf 1157536164036034568) (lf 16174686353) (lf 16174686353)) (node (lf 1531287651155116117) (lf 9076707889463073259534) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 9445872513900345000124)) (node (node (lf 1237015) (lf 7600977378459460927516) (lf 1237015) (lf 1237015)) (node (lf 12819325099) (lf 1157518573862993958) (lf 12819325099) (lf 12819325099)) (node (lf 6241820749) (lf 7453376408669798318116) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 52231030431759) (lf 7822320299542938452008) (lf 52231030431759) (lf 52231030431759)) (node (lf 1515681) (lf 7453124191697502322696) (lf 1515681) (lf 1515681)) (node (lf 16040911015) (lf 9224317901636362715206) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 6641539518842936737816) (lf 40133315338245) (lf 40133315338245)) (node (lf 95119232770189) (lf 9372081006510169096264) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 8781541968785162420236) (lf 131405666967751) (lf 131405666967751)) (lf 1117027414004367540)) (node (node (lf 43433863667727) (lf 7896107267041817853976) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220149) (lf 945844441829752844) (lf 16443220149) (lf 16443220149)) (node (lf 65426781003847) (lf 8781388851895389683734) (lf 65426781003847) (lf 65426781003847)) (lf 1056881)) (node (node (lf 118208171548823) (lf 8043537107742221467678) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107757) (lf 1157555957527330858) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 7453250308979743342630) (lf 6376087639) (lf 6376087639)) (lf 3457325)) (node (node (lf 1319065) (lf 7895990184446622285868) (lf 1319065) (lf 1319065)) (node (lf 1468220762355195910) (lf 9076536749378697986056) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2056427) (lf 9224471046013926146158) (lf 2056427) (lf 2056427)) (lf 3473785))) (node (node (node (lf 110512261243017) (lf 6715371531134182948888) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049777679) (lf 9372062995410194464846) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965263) (lf 7748308128972945932302) (lf 7583965263) (lf 7583965263)) (lf 9150697582724241866934)) (node (node (lf 7600842263877932630150) (lf 9371900836136794882072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 1157540562485264398) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 9076563778673043652630) (lf 8120901719) (lf 8120901719)) (lf 3449251)) (node (node (lf 10268893321) (lf 9372062969021915398174) (lf 10268893321) (lf 10268893321)) (node (lf 4228309023) (lf 1157540566511796298) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 9224317884044176670758) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 100617059377319) (lf 9371846805035894243374) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 7453376393276635529224) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 138554170245292) (lf 5829855753602429288464)))) (node (node (node (node (lf 872488965) (lf 8855220860888101011472) (lf 872488965) (lf 872488965)) (node (lf 11879653541) (lf 9371927873127721943092) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 8781289767206029213708) (lf 129207314800843) (lf 129207314800843)) (lf 13577380161132323012656)) (node (node (lf 1400971) (lf 7379481339386699038744) (lf 1400971) (lf 1400971)) (node (lf 3288703017) (lf 725156514947497992) (lf 3288703017) (lf 3288703017)) (node (lf 12470404365078758055954) (lf 7453250295785603809294) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 140204578857179)) (node (node (lf 7674638256168252850316) (lf 7895963154052764991516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 891802896977936420) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844770185298) (lf 7453232293481722200100) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3490065)) (node (node (lf 1279055281669775372) (lf 7822239234749645635624) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 401441) (lf 6272523563778688778248) (lf 401441) (lf 401441)) (node (lf 9445732885817342951584) (lf 9003083058147849257002) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424597))) (node (node (node (lf 11208302727) (lf 9372080975723843518480) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981860438154) (lf 9372080996614564446262) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027432077) (lf 7453232280287582666764) (lf 14027432077) (lf 14027432077)) (lf 8389599349)) (node (node (lf 95118293082253) (lf 7600878297068635340824) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308986039) (lf 725157614727577612) (lf 16308986039) (lf 16308986039)) (node (lf 1745107) (lf 9224317870850037137422) (lf 1745107) (lf 1745107)) (lf 115457138711704186634616894)) (node (node (lf 30238650343447) (lf 9372026939125384740892) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845856939) (lf 945847192018108454) (lf 16845856939) (lf 16845856939)) (node (lf 6241755165) (lf 9224263839749136498724) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 10671546511) (lf 9298059825442386935848) (lf 10671546511) (lf 10671546511)) (node (lf 2105505) (lf 6051207670890045292552) (lf 2105505) (lf 2105505)) (node (lf 16711999689) (lf 9076897071433748742214) (lf 16711999689) (lf 16711999689)) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 7526983234382605828120) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 9372062994310682837068) (lf 11879686309) (lf 11879686309)) (node (lf 131405532717199) (lf 8781559983183671934988) (lf 131405532717199) (lf 131405532717199)) (lf 69827109511223)) (node (node (lf 81605370723245044522893318) (lf 9298059816646293913624) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443187381) (lf 1125988426924900364) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 7305658333195195957270) (lf 65426780905495) (lf 65426780905495)) (lf 2105585)) (node (node (lf 100615985488007) (lf 7379481342685233922078) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685107357) (lf 1125993376136511530) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 9076563787469136674854) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 3020234789) (lf 7600977387255553949740) (lf 3020234789) (lf 3020234789)) (node (lf 113812943986823) (lf 7453232278088559411208) (lf 113812943986823) (lf 113812943986823)) (lf 16040943819) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 7600815246673852039192) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221927) (lf 9372026969911710318676) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 9224047654872394416142) (lf 5436416017) (lf 5436416017)) (lf 66528305946681)) (node (node (lf 1187857) (lf 9298140881439586730008) (lf 1187857) (lf 1187857)) (node (lf 12282290327) (lf 1125988427059118094) (lf 12282290327) (lf 12282290327)) (node (lf 8120901657) (lf 9076689879462610255894) (lf 8120901657) (lf 8120901657)) (lf 3383707)) (node (node (lf 10671595659) (lf 6641611585233067819048) (lf 10671595659) (lf 10671595659)) (node (lf 8523341855) (lf 1157560357721391178) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 9076897053841562697766) (lf 761945) (lf 761945)) (lf 3408201)) (node (node (lf 100617059360903) (lf 9150512897748741242926) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512009) (lf 8781559980984648679432) (lf 13490512009) (lf 13490512009)) (lf 69826572574767) (lf 5829873768000938803216)))) (node (node (node (node (lf 1006706695) (lf 9371765723749927010320) (lf 1006706695) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 9371846809433940754486) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053962173263995018) (lf 9002686724887965515788) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1974449)) (node (node (lf 15944059559941) (lf 7895990173451506008088) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583703057) (lf 738678858701897736) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 9224137726864941989902) (lf 133605361361107) (lf 133605361361107)) (lf 9372081034554964132026)) (node (node (lf 12147990681) (lf 7600833263271384809500) (lf 12147990681) (lf 12147990681)) (node (lf 16711622825) (lf 1157536165915082788) (lf 16711622825) (lf 16711622825)) (node (lf 14698569931) (lf 9076545771971115532324) (lf 14698569931) (lf 14698569931)) (lf 3326231)) (node (node (lf 10478164998020239958028) (lf 9371765736944066543656) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 8781280757807751200776) (lf 1564849) (lf 1564849)) (node (lf 16242262246) (lf 9224471008630530801706) (lf 16242262246) (lf 16242262246)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 6420169582758764707864) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898341) (lf 9371873833230728282170) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679501) (lf 9224119711366920847372) (lf 1679501) (lf 1679501)) (lf 68727329169461)) (node (node (lf 918820095555379338) (lf 9150404799263056248856) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16241868982) (lf 747686058225090572) (lf 16241868982) (lf 16241868982)) (node (lf 16443482325) (lf 9076897040647423164430) (lf 16443482325) (lf 16443482325)) (lf 140204310388959)) (node (node (lf 47830836371475) (lf 6420223629252828135454) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094124085) (lf 1157560355305472038) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 9224281854147646013476) (lf 16980353243) (lf 16980353243)) (lf 3309863)) (node (node (lf 122606218043535) (lf 7896161319033439420456) (lf 122606218043535) (lf 122606218043535)) (node (lf 1671368) (lf 7453160220494521352200) (lf 1671368) (lf 1671368)) (node (lf 16174882985) (lf 9224317903835385970762) (lf 16174882985) (lf 16174882985)) (lf 3506545))) (node (node (node (lf 92918464454791) (lf 8043492068447412797464) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992653) (lf 9150548944137946316878) (lf 12684992653) (lf 12684992653)) (node (lf 131406606491791) (lf 9003083041655174840332) (lf 131406606491791) (lf 131406606491791)) (lf 1684415537855774774)) (node (node (lf 113809185431687) (lf 9371864807339775852568) (lf 113809185431687) (lf 113809185431687)) (node (lf 65424767508519) (lf 1157516373229092878) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 9002758787979561713686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3252619)) (node (node (lf 963857191877664902) (lf 9371729702649489375262) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12684992669) (lf 945864784204152902) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 9002902911963730853926) (lf 8523603999) (lf 8523603999)) (lf 3375425)) (node (node (lf 98967590600869) (lf 7600869301964008489006) (lf 98967590600869) (lf 98967590600869)) (node (lf 127007486173319) (lf 9076545756577952743432) (lf 127007486173319) (lf 127007486173319)) (lf 15772246187) (lf 3441021))) (node (node (node (lf 2885787659) (lf 8855193843688383250456) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 9371927891819419615318) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948559) (lf 7453223274187839537166) (lf 16174948559) (lf 16174948559)) (lf 16712130805)) (node (node (lf 26939175854089) (lf 9372080980121890029592) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968320663) (lf 765700457405693974) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 9002920917566147346454) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 14698127499) (lf 7895990182247599030312) (lf 14698127499) (lf 14698127499)) (node (lf 17114325179) (lf 1098993768604794962) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 8781541985277836836906) (lf 1827033) (lf 1827033)) (lf 3260747)) (node (node (lf 1035923583082487942) (lf 9150548926545760272430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1777865) (lf 9002956938666584981512) (lf 1777865) (lf 1777865)) (lf 1648386740299874350) (lf 6346391609265000529936))))) (node (node (node (node (node (lf 155653) (lf 7600833256674315042832) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 9372062977818008420398) (lf 31338833174537) (lf 31338833174537)) (node (lf 1486230763086635018) (lf 9224470989938833129480) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 9372026984762366017742)) (node (node (lf 9597722763) (lf 7379472332187444281368) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 9372063002007264231514) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399313) (lf 6272640660667535507470) (lf 14027399313) (lf 14027399313)) (lf 69827377979483)) (node (node (lf 82209907429036952849055752) (lf 7895918118056491204636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 1157555956185153558) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 9224317875248083648534) (lf 14564270233) (lf 14564270233)) (lf 3326221)) (node (node (lf 14698373259) (lf 7822230227550390878248) (lf 14698373259) (lf 14698373259)) (node (lf 17114325167) (lf 1157559260625666158) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 8781559999676346351658) (lf 2105565) (lf 2105565)) (lf 3490125))) (node (node (node (lf 2617368583) (lf 7896125277042280857616) (lf 2617368583) (lf 2617368583)) (node (lf 1342104577746755594) (lf 9371900852629469298742) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027432139) (lf 7748371178268217606156) (lf 14027432139) (lf 14027432139)) (lf 16846348531)) (node (node (lf 80999653353768227677749252) (lf 6715425574329711493144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 891801246032773128) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 9224263827654508593166) (lf 1744981) (lf 1744981)) (lf 14020102025498824769596)) (node (node (lf 14228357272) (lf 7896026204447548293148) (lf 14228357272) (lf 14228357272)) (node (lf 12685107371) (lf 1157559255659610148) (lf 12685107371) (lf 12685107371)) (node (lf 6241869909) (lf 8781415881189735350308) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 1302559) (lf 8043618178033072422952) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 6124958618387998687240) (lf 1548449) (lf 1548449)) (node (lf 1892519) (lf 8781596043866528170054) (lf 1892519) (lf 1892519)) (lf 3539297))) (node (node (node (lf 1122313) (lf 6198817661073102192664) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9372062984415078187066) (lf 97318390292621) (lf 97318390292621)) (node (lf 43435743043599) (lf 9076563773175485513740) (lf 43435743043599) (lf 43435743043599)) (lf 139104664330421)) (node (node (lf 25840603766799) (lf 7896044216647034552344) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515701) (lf 1157533965281181708) (lf 1515701) (lf 1515701)) (node (lf 48934106587159) (lf 7305649325995941199894) (lf 48934106587159) (lf 48934106587159)) (lf 1056895)) (node (node (lf 84023517546408279781031942) (lf 7600815249972386922526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074909) (lf 1157536166317735978) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 9224443983734231646244) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 270353) (lf 9372080988917983051816) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 7453223270889304653832) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136354878521512) (lf 9003083080138081812562) (lf 136354878521512) (lf 136354878521512)) (lf 3408249))) (node (node (node (lf 92919001391241) (lf 6346436649659320827928) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841409253391) (lf 9371927887421373104206) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 6272568603073497448462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372063017957968363734)) (node (node (lf 113811198697607) (lf 9298086838244058185752) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639143) (lf 909815644944941070) (lf 12416639143) (lf 12416639143)) (node (lf 9076798001593970114710) (lf 7748398205363540017174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 10330573028833030774806) (lf 9371900839435329765406) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341791) (lf 1126008769299300422) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 8781596026274342125606) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 1324083581899038726) (lf 9371765740242601426990) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1035945575865442438) (lf 9002776794681489833992) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 138554573144268) (lf 3441023)))) (node (node (node (node (lf 1161938600137375748) (lf 7527055287578597376016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11879653543) (lf 9371873829932193398836) (lf 11879653543) (lf 11879653543)) (node (lf 113813212455051) (lf 6272532573176966791180) (lf 113813212455051) (lf 113813212455051)) (lf 9372026984762097385646)) (node (node (lf 1171595) (lf 6641611576436974796824) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715618958) (lf 141300532297761) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 50033618231379) (lf 9002758783581515202574) (lf 50033618231379) (lf 50033618231379)) (lf 1702428837122097210)) (node (node (lf 97316510998665) (lf 6715371533333206204444) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639145) (lf 765702107411333156) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195859) (lf 9224470997635414523926) (lf 67626341195859) (lf 67626341195859)) (lf 3293455)) (node (node (lf 119859250954378) (lf 9371756729744811786280) (lf 119859250954378) (lf 119859250954378)) (node (lf 516145) (lf 1157562559563251828) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 9002956957358282653738) (lf 1777825) (lf 1777825)) (lf 3293523))) (node (node (node (lf 4765048839) (lf 9371900831738748370960) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 9371909859828724056118) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832738507) (lf 9224110704167666089996) (lf 14832738507) (lf 14832738507)) (lf 2056435)) (node (node (lf 95118293049483) (lf 6863008534118911098904) (lf 95118293049483) (lf 95118293049483)) (node (lf 12550856885) (lf 945844441561317384) (lf 12550856885) (lf 12550856885)) (node (lf 14564368595) (lf 8781596013080202592270) (lf 14564368595) (lf 14564368595)) (lf 2089087)) (node (node (lf 17044108140563) (lf 9371864809538799108124) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564859) (lf 1157533967026012198) (lf 1564859) (lf 1564859)) (node (lf 8389369941) (lf 7748524313849688014884) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 10551960982613844549654) (lf 7896107275837910876200) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105529) (lf 7748272096877392019464) (lf 2105529) (lf 2105529)) (node (lf 16577781959) (lf 9003083073541012045894) (lf 16577781959) (lf 16577781959)) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 6715326495137909162008) (lf 22541666164741) (lf 22541666164741)) (node (lf 11611234469) (lf 9371873843126332932172) (lf 11611234469) (lf 11611234469)) (node (lf 114912858267791) (lf 9002902897670079692812) (lf 114912858267791) (lf 114912858267791)) (lf 1135043461982617780)) (node (node (lf 81604190059559036492267526) (lf 8043681219631762702360) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482917) (lf 1157540562351046668) (lf 1482917) (lf 1482917)) (node (lf 47834326425623) (lf 9076536757075279380502) (lf 47834326425623) (lf 47834326425623)) (lf 2105599)) (node (node (lf 100615582834823) (lf 9150341752166807830558) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107741) (lf 1157559256062263338) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 7748398214159633039398) (lf 6376087631) (lf 6376087631)) (lf 3506477)) (node (node (lf 1319057) (lf 8855220876281263800364) (lf 1319057) (lf 1319057)) (node (lf 1468220762757849094) (lf 9224110701968642834440) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925323) (lf 9224480056511715786868) (lf 1925323) (lf 1925323)) (lf 3506553))) (node (node (node (lf 756688309946753158) (lf 6862945483724127797272) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318524510375) (lf 9372081009808703979598) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965261) (lf 8781325797102559870990) (lf 7583965261) (lf 7583965261)) (lf 9372063017957162926262)) (node (node (lf 7600842271574581174410) (lf 8043744270026546003992) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135802102669479) (lf 1157555955648282638) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 7453376400973216923670) (lf 8120901717) (lf 8120901717)) (lf 3482023)) (node (node (lf 14563877015) (lf 9372080983420424912926) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 1157555959674814538) (lf 8523341879) (lf 8523341879)) (node (lf 14966972575) (lf 9003083055948826001446) (lf 14966972575) (lf 14966972575)) (lf 3260743)) (node (node (lf 96218610196615) (lf 9371864819434403758126) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399367) (lf 7748524298456525225992) (lf 14027399367) (lf 14027399367)) (lf 138554572898476) (lf 6346364587667236257808)))) (node (node (node (node (lf 2483101701) (lf 9371729694952907980816) (lf 2483101701) (lf 2483101701)) (node (lf 12416524453) (lf 9372026952319524274228) (lf 12416524453) (lf 12416524453)) (node (lf 120410416439435) (lf 9002650696090946486284) (lf 120410416439435) (lf 120410416439435)) (lf 1657395039200477232)) (node (node (lf 1663115) (lf 7527055291976643887128) (lf 1663115) (lf 1663115)) (node (lf 3288702993) (lf 1157502079175065608) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046546) (lf 8781415869095107444750) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 138005018534075)) (node (node (lf 7674638256168252850312) (lf 9150341751067296202780) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 891802894830452772) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 7748380198661611896868) (lf 14832853203) (lf 14832853203)) (lf 3211543)) (node (node (lf 1279072873855819788) (lf 7896026211044618059816) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 96718788214909369626001440) (lf 7305541231908302716936) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925351) (lf 9076870034442821681194) (lf 1925351) (lf 1925351)) (lf 3473749))) (node (node (node (lf 13355786375) (lf 5829873772398985314328) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578930204810) (lf 7896134307331279798330) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027432077) (lf 7748380185467472363532) (lf 14027432077) (lf 14027432077)) (lf 68727597867093)) (node (node (lf 112711552868493) (lf 7822239225953552613400) (lf 112711552868493) (lf 112711552868493)) (node (lf 12483739828) (lf 1157507577001721868) (lf 12483739828) (lf 12483739828)) (node (lf 16443416787) (lf 9003083042754686468110) (lf 16443416787) (lf 16443416787)) (lf 115457138711704186097745982)) (node (node (lf 47830836387863) (lf 9372062967922403770396) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056379) (lf 1157540564095877158) (lf 2056379) (lf 2056379)) (node (lf 8389369885) (lf 7748542328248197529636) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 14966579351) (lf 9371864816135868874792) (lf 14966579351) (lf 14966579351)) (node (lf 9445588753034933305504) (lf 6124994647185017716744) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503794345) (lf 9224471024023693590598) (lf 15503794345) (lf 15503794345)) (lf 3441009))) (node (node (node (lf 79791760533807327459983364) (lf 7600770210677578252312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686285) (lf 9372081008709192351820) (lf 11879686285) (lf 11879686285)) (node (lf 131406606491847) (lf 9002920912068589207564) (lf 131406606491847) (lf 131406606491847)) (lf 66528440148023)) (node (node (lf 96216999387275) (lf 9371846792941266337816) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058213) (lf 1157507577135939598) (lf 12685058213) (lf 12685058213)) (node (lf 122609976533143) (lf 7453232285785140805654) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 118209782210711) (lf 7600842271570151194654) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 1157562554597195818) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 9224137740059081523238) (lf 6376054815) (lf 6376054815)) (lf 3391803)) (node (node (lf 2751766533) (lf 8855364991469339918380) (lf 2751766533) (lf 2751766533)) (node (lf 118210990497927) (lf 7748380183268449107976) (lf 118210990497927) (lf 118210990497927)) (lf 16040943787) (lf 3277179))) (node (node (node (lf 900812294652559497) (lf 7822176175558769311768) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403519221903) (lf 9372062998708729348180) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 6125057700878335901710) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445950812216)) (node (node (lf 9346855575561) (lf 9371927857734559154200) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388711) (lf 1157562552718147598) (lf 16577388711) (lf 16577388711)) (node (lf 14564384981) (lf 9224263832052555104278) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 12550660253) (lf 6715398561528040243240) (lf 12550660253) (lf 12550660253)) (node (lf 12819325111) (lf 1157562556744679498) (lf 12819325111) (lf 12819325111)) (node (lf 729169) (lf 9224471006431507546150) (lf 729169) (lf 729169)) (lf 3490121)) (node (node (lf 127005875364007) (lf 9298086850338686091310) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 9002920909869565952008) (lf 14564270279) (lf 14564270279)) (lf 62129856700463) (lf 6420169578360718196752)))) (node (node (node (node (lf 1543577607) (lf 7896044212248988041232) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 9371864823832450269238) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 6125057699778824273932) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577896691)) (node (node (lf 24740957921293) (lf 8043564126041450856472) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 1157515273314795528) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461395) (lf 7453376396575170412558) (lf 119861130461395) (lf 119861130461395)) (lf 9298289549712696230074)) (node (node (lf 14295474329) (lf 7895981168451274506268) (lf 14295474329) (lf 14295474329)) (node (lf 16711622809) (lf 945846087204503585) (lf 16711622809) (lf 16711622809)) (node (lf 16846119123) (lf 9224119724561060380708) (lf 16846119123) (lf 16846119123)) (lf 3408153)) (node (node (lf 1286285) (lf 7379535391378320605224) (lf 1286285) (lf 1286285)) (node (lf 1564833) (lf 9002641686692668473352) (lf 1564833) (lf 1564833)) (node (lf 958501) (lf 7748542346939895201862) (lf 958501) (lf 958501)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 7379400274593406222360) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 8043744288718243676218) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 7305676342096147333132) (lf 14832738445) (lf 14832738445)) (lf 136905641320661)) (node (node (lf 918828891648401546) (lf 9297978751853001097240) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1387141674337476644) (lf 1157516373094875148) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1810645) (lf 9224470993237368012814) (lf 1810645) (lf 1810645)) (lf 9445881521099733975230)) (node (node (lf 47832446984211) (lf 6641584558137745408030) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124077) (lf 1157562554328760358) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 8781596025174830497828) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 8191210140627843072142) (lf 8043744278822639026216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1736904) (lf 9002686722688942260232) (lf 1736904) (lf 1736904)) (node (lf 16711753897) (lf 9003083075740035301450) (lf 16711753897) (lf 16711753897)) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 8855148807692109463576) (lf 110510650499207) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 9298122896727891165262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 9076897039547911536652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204444672243)) (node (node (lf 113810124955787) (lf 7822347312344609701912) (lf 113810124955787) (lf 113810124955787)) (node (lf 65424767508503) (lf 765700456868823054) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 9076545764274534137878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260675)) (node (node (lf 963870386419859607) (lf 7896026205547059920926) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 1157540566243360838) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 9076689888258703278118) (lf 14967070935) (lf 14967070935)) (lf 3408193)) (node (node (lf 11544101029) (lf 9371756733043346669614) (lf 11544101029) (lf 11544101029)) (node (lf 1035945575865450695) (lf 9224119709167897591816) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16175161549) (lf 3473789))) (node (node (node (lf 5033271307) (lf 9150341748868272947224) (lf 5033271307) (lf 5033271307)) (node (lf 131404458746027) (lf 9372026971011221946454) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448465) (lf 7748371179367729233934) (lf 14027448465) (lf 14027448465)) (lf 16712130745)) (node (node (lf 44531361898505) (lf 6198817663272125448220) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 1157518572789252118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 9076707893861119770646) (lf 14564368585) (lf 14564368585)) (lf 3326217)) (node (node (lf 14698373277) (lf 9150368779262130241576) (lf 14698373277) (lf 14698373277)) (node (lf 12819292335) (lf 1157559258746617938) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 9002902914162754109482) (lf 1827025) (lf 1827025)) (lf 3293515)) (node (node (lf 1035927981128999046) (lf 9298122879135705120814) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646729) (lf 9076743914961557405704) (lf 1646729) (lf 1646729)) (lf 132507191861423) (lf 7526983229984559317008))))) (node (node (node (node (node (lf 90119) (lf 7895981161854204739600) (lf 90119) (lf 90119)) (node (lf 89462576903014139050622984) (lf 9372080992216517935150) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486237360156401674) (lf 9224479997138087886856) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9372026984762366017710)) (node (node (lf 1155211) (lf 7527046284777389129752) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 9372063014101892137072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948497) (lf 7305658328797149446158) (lf 16174948497) (lf 16174948497)) (lf 69827377979451)) (node (node (lf 79724190736521) (lf 6346436651858344083484) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 1098966829831716886) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 9003083047152732979222) (lf 16711884953) (lf 16711884953)) (lf 3162383)) (node (node (lf 102265185861770) (lf 7896017203845363302440) (lf 102265185861770) (lf 102265185861770)) (node (lf 17114325151) (lf 1157560360137310318) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 9002920928561263624234) (lf 1810593) (lf 1810593)) (lf 3195219))) (node (node (node (lf 4764852231) (lf 9371864802941729341456) (lf 4764852231) (lf 4764852231)) (node (lf 1342104577880973322) (lf 8043744286519220420662) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027432139) (lf 8781388846397831544844) (lf 14027432139) (lf 14027432139)) (lf 16577880275)) (node (node (lf 81000834017446539126980612) (lf 7379508360984463310872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653521) (lf 1157533965012746248) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122770) (lf 7748542316153569624078) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 16980599029)) (node (node (lf 14228553880) (lf 9371765730346996776988) (lf 14228553880) (lf 14228553880)) (node (lf 1548475) (lf 1157560355171254308) (lf 1548475) (lf 1548475)) (node (lf 8389369947) (lf 9076563786369625047076) (lf 8389369947) (lf 8389369947)) (lf 3391773)) (node (node (lf 34636696838159) (lf 7527172394363048755240) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 6272532570977943535624) (lf 2105533) (lf 2105533)) (node (lf 16577847527) (lf 9002956972751445442630) (lf 16577847527) (lf 16577847527)) (lf 3211631))) (node (node (node (lf 13745036271621) (lf 6346391613663047041048) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879686315) (lf 9372026963314640552008) (lf 11879686315) (lf 11879686315)) (node (lf 61028197556239) (lf 7453376395475658784780) (lf 61028197556239) (lf 61028197556239)) (lf 1135043461982863572)) (node (node (lf 43432789811215) (lf 7600959361861928157208) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 909815644810723340) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254343) (lf 7453223278585886048278) (lf 65426915254343) (lf 65426915254343)) (lf 1056893)) (node (node (lf 87421443301511) (lf 7822176178857304195102) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107765) (lf 945849391041364010) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 9224480012531250675748) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 1319071) (lf 7527055302971760164908) (lf 1319071) (lf 1319071)) (node (lf 12027664488512367419398) (lf 7748371176069194350600) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136355549610152) (lf 9076897078030818508882) (lf 136355549610152) (lf 136355549610152)) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 6420223625954293252120) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 9298239990318203011150) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 7305586271203111387150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372063017957968363702)) (node (node (lf 6420178585566483398790) (lf 9371873814539030609944) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639127) (lf 1157536164438687758) (lf 12416639127) (lf 12416639127)) (node (lf 1777753) (lf 8781415873493153955862) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 84628054252200188107210760) (lf 8043744273325080887326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 1157562556476244038) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 9002956955159259398182) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 1324087979945549830) (lf 7600896323561772761134) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1646665) (lf 9076563770976462258184) (lf 1646665) (lf 1646665)) (lf 138554573144236) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 7600842263873569800208) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 9371900851529957670964) (lf 12416524455) (lf 12416524455)) (node (lf 129207314784459) (lf 7453124193896525578252) (lf 129207314784459) (lf 129207314784459)) (lf 9372022478413690945710)) (node (node (lf 11476787339) (lf 6715398552731947221016) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 141300800765985) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 9076545759876487626766) (lf 50033618214931) (lf 50033618214931)) (lf 1702429936633724986)) (node (node (lf 6493974569610265067656) (lf 7379454319987958022172) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 1157518573728776228) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195851) (lf 6272640672762163413028) (lf 67626341195851) (lf 67626341195851)) (lf 3326223)) (node (node (lf 119859250970762) (lf 7379517376979811090472) (lf 119859250970762) (lf 119859250970762)) (node (lf 499769) (lf 1157562559697469558) (lf 499769) (lf 499769)) (node (lf 2105553) (lf 9076743933653255077930) (lf 2105553) (lf 2105553)) (lf 3342675))) (node (node (node (lf 9597689991) (lf 9372026932528314974224) (lf 9597689991) (lf 9597689991)) (node (lf 129204361715851) (lf 9372026953419035902006) (lf 129204361715851) (lf 129204361715851)) (node (lf 13758980237) (lf 6272640659568023879692) (lf 13758980237) (lf 13758980237)) (lf 1990867)) (node (node (lf 112710479093899) (lf 7379517368183718068248) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953269) (lf 1157559253780561928) (lf 16308953269) (lf 16308953269)) (node (lf 14832804051) (lf 9002956941965119864846) (lf 14832804051) (lf 14832804051)) (lf 69827243729007)) (node (node (lf 30238247673875) (lf 9371900838335818137628) (lf 30238247673875) (lf 30238247673875)) (node (lf 16845889723) (lf 909818394999078950) (lf 16845889723) (lf 16845889723)) (node (lf 6241820701) (lf 8781541981979301953572) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 10551960982613844549646) (lf 8043681228427855724584) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 8781289765007005958152) (lf 1450145) (lf 1450145)) (node (lf 16577781927) (lf 9076870049835984470086) (lf 16577781927) (lf 16577781927)) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 6862900447727854010392) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992683) (lf 9371900864724097204300) (lf 12684992683) (lf 12684992683)) (node (lf 131405532717255) (lf 9076689873965052117004) (lf 131405532717255) (lf 131405532717255)) (lf 2023543)) (node (node (lf 81605370651179753903570950) (lf 8855337958876459368472) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16443154597) (lf 1157559254048997388) (lf 16443154597) (lf 16443154597)) (node (lf 65426781003799) (lf 9224110709665224228886) (lf 65426781003799) (lf 65426781003799)) (lf 2105597)) (node (node (lf 118207768879239) (lf 7527046288075924013086) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685107381) (lf 1107978977626996778) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 8781415882289246978086) (lf 8523604059) (lf 8523604059)) (lf 3391797)) (node (node (lf 1351717) (lf 9371729710346070769708) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 6272640657369000624136) (lf 118211393167559) (lf 118211393167559)) (lf 1925291) (lf 3187075))) (node (node (node (lf 900803498022609030) (lf 7379454317788934766616) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403519221931) (lf 9371909876321398472788) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448785) (lf 9002686725987477143566) (lf 5436448785) (lf 5436448785)) (lf 9372058511608756486326)) (node (node (lf 7600842271574581174406) (lf 9150548914451132366872) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819292327) (lf 1157559254183215118) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 8781541974282720559126) (lf 5973385241) (lf 5973385241)) (lf 3514795)) (node (node (lf 12416393353) (lf 7379472340983537303592) (lf 12416393353) (lf 12416393353)) (node (lf 4228243487) (lf 1157559258209747018) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 9076870032243798425638) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 100616656707719) (lf 7896134300734210031662) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564270279) (lf 9002902895471056437256) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 7526956208386795044880)))) (node (node (node (node (lf 2483134469) (lf 9371756716550672252944) (lf 2483134469) (lf 2483134469)) (node (lf 11342749833) (lf 9372062981116543303732) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173398221003) (lf 6051207673089068548108) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1974511)) (node (node (lf 13624500363) (lf 7600842268271616311320) (lf 13624500363) (lf 13624500363)) (node (lf 3288670225) (lf 725157614459142152) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157712302098) (lf 9002776797980024717326) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 9372081034555501134042)) (node (node (lf 7674638256168252833928) (lf 9297915703657241051164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 1157533966891794468) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 8781397866791225835556) (lf 14967070931) (lf 14967070931)) (lf 3227927)) (node (node (lf 1279072875734892573) (lf 8043600163634562908200) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564861) (lf 7453115184498247565320) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 9224443987032766529578) (lf 1990887) (lf 1990887)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 6198808653873847435288) (lf 10134610055) (lf 10134610055)) (node (lf 1053944579064422538) (lf 8043708259921224646714) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1810637) (lf 9002758782482003574796) (lf 1810637) (lf 1810637)) (lf 68727597867061)) (node (node (lf 112711552966797) (lf 7896026202248525037592) (lf 112711552966797) (lf 112711552966797)) (node (lf 16241836212) (lf 738678858970333196) (lf 16241836212) (lf 16241836212)) (node (lf 16443449557) (lf 9076870019049658892302) (lf 16443449557) (lf 16443449557)) (lf 115457138711701987074490430)) (node (node (lf 47832447000599) (lf 9372080982320913285148) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856939) (lf 1157555957258895398) (lf 16845856939) (lf 16845856939)) (node (lf 14832853205) (lf 8781559996377811468324) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 14966579343) (lf 7822347321140702724136) (lf 14966579343) (lf 14966579343)) (node (lf 14295867593) (lf 6272568599774962565128) (lf 14295867593) (lf 14295867593)) (node (lf 16712081609) (lf 8781596046065551425610) (lf 16712081609) (lf 16712081609)) (lf 3457393))) (node (node (node (lf 79791760605864921497911300) (lf 7822131139562495524888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 8043744299713359953998) (lf 12684992677) (lf 12684992677)) (node (lf 122609439662223) (lf 9002956940865608237068) (lf 122609439662223) (lf 122609439662223)) (lf 69826975031351)) (node (node (lf 113809185431691) (lf 7600977376260437671960) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443154597) (lf 738678859104550926) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068439) (lf 7748380190965030502422) (lf 135804653068439) (lf 135804653068439)) (lf 3219847)) (node (node (lf 118209782145159) (lf 7895990176750040891422) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058205) (lf 909835987185123398) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 7453376409769309945894) (lf 8523604047) (lf 8523604047)) (lf 3473723)) (node (node (lf 3020201989) (lf 9371873825534146887724) (lf 3020201989) (lf 3020201989)) (node (lf 127007083520135) (lf 8781397851398063046664) (lf 127007083520135) (lf 127007083520135)) (lf 16846250187) (lf 3391869))) (node (node (node (lf 1138699) (lf 7895963151853741735960) (lf 1138699) (lf 1138699)) (node (lf 105015105904807) (lf 9372081013107238862932) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448525) (lf 6272631653468280750094) (lf 14027448525) (lf 14027448525)) (lf 13872528070710259286072)) (node (node (lf 26939175854093) (lf 9372026936926361485336) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388695) (lf 738678859641421846) (lf 16577388695) (lf 16577388695)) (node (lf 14564384969) (lf 7748542320551616135190) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 14698143901) (lf 7379481348182792060968) (lf 14698143901) (lf 14698143901)) (node (lf 12819325103) (lf 1071972170840522834) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 7453376411968333201450) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195211)) (node (node (lf 819750800968704134) (lf 9371873826633658515502) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13490512009) (lf 9076707886164538376200) (lf 13490512009) (lf 13490512009)) (lf 69826438094895) (lf 7600761199080276983824)))) (node (node (node (node (lf 2617319431) (lf 9297996761853464100880) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 7896134305132256542774) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 6272631652368769122316) (lf 1679437) (lf 1679437)) (lf 16846332147)) (node (node (lf 42333143965709) (lf 9150368770466037219352) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 747686057956655112) (lf 11879702697) (lf 11879702697)) (node (lf 133055269994707) (lf 7748524301755060109326) (lf 133055269994707) (lf 133055269994707)) (lf 9372076526007534436538)) (node (node (lf 14295670937) (lf 7527055294175667142684) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 945846092506480676) (lf 1531963) (lf 1531963)) (node (lf 16846119115) (lf 7305676355290286866468) (lf 16846119115) (lf 16846119115)) (lf 3424537)) (node (node (lf 1548445) (lf 7600896320263237877800) (lf 1548445) (lf 1548445)) (node (lf 2105535) (lf 9076428662987640897544) (lf 2105535) (lf 2105535)) (node (lf 1958119) (lf 8781560015069509140550) (lf 1958119) (lf 1958119)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 7526974227183351070744) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 9298122885732774887482) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 7453250294686092181516) (lf 1695823) (lf 1695823)) (lf 139104933028053)) (node (node (lf 918828892453707914) (lf 9371765728147973521432) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1387172460931514421) (lf 765700456734605324) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 2007253) (lf 9224480000436622770190) (lf 2007253) (lf 2007253)) (lf 9445881521099197104318)) (node (node (lf 47832447049751) (lf 6715371534432717832222) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 891806195512819754) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 9076743930354720194596) (lf 14832804045) (lf 14832804045)) (lf 3408169)) (node (node (lf 270367) (lf 9150548923247225389096) (lf 270367) (lf 270367)) (node (lf 1736908) (lf 6125057697579801018376) (lf 1736908) (lf 1736908)) (node (lf 136355549855944) (lf 9076870052035007725642) (lf 136355549855944) (lf 136355549855944)) (lf 3277175))) (node (node (node (lf 92919001325703) (lf 9150296712871999160344) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 9371909873022863589454) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 9224470992137856385036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204310421719)) (node (node (lf 113811198697611) (lf 7896134288639582126104) (lf 113811198697611) (lf 113811198697611)) (node (lf 65425170161703) (lf 1157518572252381198) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 9224119716864478986262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3285391)) (node (node (lf 963870386017198214) (lf 9371765731446508404766) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091037) (lf 1157555959406379078) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 9224263840848648126502) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 12080971941) (lf 7600878309163263246382) (lf 12080971941) (lf 12080971941)) (node (lf 963883583378350214) (lf 7305676339897124077576) (lf 963883583378350214) (lf 963883583378350214)) (lf 16980467917) (lf 3506557))) (node (node (node (lf 2885804043) (lf 9297915701458217795608) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 9372062999808240975958) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 8781388847497343172622) (lf 14027432137) (lf 14027432137)) (lf 16712114393)) (node (node (lf 44533509398537) (lf 6346391615862070296604) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 1157533965952270358) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 9224281846451064619030) (lf 16711885013) (lf 16711885013)) (lf 3178765)) (node (node (lf 12550660235) (lf 6715425583125804515368) (lf 12550660235) (lf 12550660235)) (node (lf 12819292319) (lf 1108000967859552338) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 9076689890457726533674) (lf 2105567) (lf 2105567)) (lf 3342667)) (node (node (lf 1035927981531652230) (lf 9371909855430677545006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 9003083039456151584776) (lf 1663051) (lf 1663051)) (lf 140203773485231) (lf 7895918111459421437968))))))
set_option maxRecDepth 524288 in
private def p24991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21f4341868b0d0a190c436887f069e1aaa489c12b0186071c0de856f057a012c0238913122f1b143d285bd11a9244e061812b038e06f42bf890b0ada0af402580471226245c7654913802a004c07d8047009604ac15e890b122603cc06181c7037a15fc75489150ada15a42b181c5130a0a7c41d890d0692396c0c94985802600541da818d012a246609282d518460fc42598c21184a133422288de922f0a7c16483b4922b021c05c49138186071c0de856f0ada15a42bf8549038a0d3c1da82a3053e3b2c763883b0b7a24341a481930e4a1c9c39586f30dd21bb43f0875d0e96090448982ad1d89244e1b68ec91cda0e541348303113d243644180c911111e9636286c911f11bc637887a492170af4091490784160a1231fc63f0d551f9636286b7915e229c1b188c0857b071c095804901f603f40e280c3002a011475282ff07320e841d483ad062a0c64187831d037a15242bc85630ad215b42b786b7057a05d408e87e5120e0d8c4cb89951d82264a483c9a3134a3b044d047e5931226147608986857b012435b80c3002600547738729057a0632394c00f01260a1414585ab03f91ade36286c913850af602480fb01fa07140618013002a3b9c35b82bd03262464489890b121a2454275836d05c218dc76b8631122e17bc355833705150af600a87270e521ba4375875d0ea20e5415e898d06da25fa35bc38913162464489890b121a245432984eb0686241c114828b0bde1adc3f28eef8cee1bac3e3498b868a26244c589870a5213ac776c1951dd315dc39387d90f393b9e0e28ee71dd23bae1a281930e521bac3a882bc9dd3244406489089dcf25cc06489829d8314947604ea19d42064a76fc5230a7a150c42d88571d83152c76f436386c63b02772c3a90732030c0088ee31092032442a820f06953b8e11481ed05090b8636482c10e9e1ba43ae87c5072a0b8433a4ee18b76181a76fc4e9091a15dc2538edd8f3a3b6e3ec87908f930ddc427836106fa0e1442688630e931b14760434b87a6010a121c6cf0da2218442f852d069618d427684ab04861e4c3e487489db33ad43c2c0b7077d1d36298824308461d343d187849daf0c0432b8ed5872a39b43adc75b1da71f8c3f04ed189fa049a38ac7d30e293b3e36186cd0d9e1b44431886110be0dc4766c347060a3b0e31b8ec29d97224c06488c69d93194c32b88ee9d830cec18083951d820af2763c8a30192239a762c88f019222ca73bc20b07e239da420c88d019222a241dc83b01922102761c2c1072a3b063a787d90eb9134636484ab0f221ba43ce87c50aee134433a4ebf876e02ea75ec72b0dda1e0c2114e5d86920edc42985331cb93aee19782ef0c5a0aea752c12b1d493ae62de885e9d6f172c2f44eb585460d540ec8eb395722adc1da4eb185460d540ec825c9d5f072c746858b07693ab62ec859a9d4b3a342808ea49d570c4c0914ea986aa0a8c1da4ea78b96166a752c50507793a8e46180c9112125064a08319109d3a8639683950dde1d8a74fc87f1d1e26ca74ecb2916560ed274dc5a50b353a560918e9502513a662e88e8092a7254c74788489d2f0b3415c4e958a023a32749c2cd02453a462d581f89d1f072c28281709d1b072c0b847098e121f4c3bb4e8b8b5e16b473b4e379c6e1cd2744c7790f113a1e73e876a9d0b37743bb4e839c721262740c5a90b3539ae1a68e6a9cff034c39b8e7d8f7a1c2a264c5db0839131626484c50aed39ee2d3859a9cf31da436b8777080939d62ec8e749cef010c0084e75866608da739c5d10b3539c621d80ba9cdf1b142ab86b69cdb1b1435b4e6b8d8e14d41ca819b0eba1f643934e6984b20782733c3f107b93996311862918b9398e314859a9cc30ad415d86290c5a0b346a34e5f9c02382272ec19b1cb71cac376874b0485383e70787409cb31ce438cc7ab0e31299e36986cf0d9a29b42f98a669caf099c1358ade9c8f391c1e4476f8f321dba72ac4091c02089a3a3c07f04ca089a373c6e70e8d394e3a286e3801a1b8637186e09beb37d41e44e518dce1cf2727c73d079a393637387709c971f4c3844e49805a1b4c36885bf0b820f9c10083c903ca391e3b787990e7539162cf85be9c8712941df4e418eee102271fc4991c7b38e41e64e3b8b3e166a71cc7691c6f1f4c3c347798f7a1de271ac3f107c538ce316859a9c4f1b4c3678e269c6316845c584cb0b462d82717c031002138b63cc878c9c5708a42f34e298f561e2a713c24d0bcd38961f885be9c4700b40f34e2184ce088a70fc6d30d9e10a42f24e1d804a09ac0f44e1b970e110c5b14e198b3a2dba37fc7cf0dfd12d636886cf096a191a70bc00d0ef21ef436c4e1580ba0452083c107005e384e04280ea9c230b340f04e0f9bba0792706c2390bcd382e32b8a049c13020c2034e078caa29aa6ebc0831bad38160428dfc9c0737fc2044e018e8a37fe3cc877c9bfb00ec0084dfb888637e62048df7879a37d66f387769be700dc0084df185a219226f7c0851bdb00bc0084deb810a00426f4c745044d379e3e987688e871ef43a14de5805a37824edc6d10d9e276c4f9863713e9298653285f314c1378e33282f709b937860f48ddf8e8237763e987349bb7110c1e64dd98da61b3413d86069baf110c2044dd5805a07a26e9c5af0ccd37465bc82671669373e23882990c25) (ReplayFast.packedGroup 6 0x210439486b5031121064c189b90eb624423f0c8fd1dd624f21b4c1c506d203140d3897312121d6c4be436991fa24f44a6893f12760d1436483691d411e5e0d3875b868a1b2475046418192031c424419583260c64755419382e604ac0258047009203f40e28013008a064c0ca886f1286243c74681a909ce140428389ab136214bc3648eec832b064c023804901fa07140098045032914ce1bb83b486f3187c2cd419582563a3c41b8125076e21c42998ebd03290b7616681de832705cc025804701f6071407980c3002600541bc82dd10a203140d381a9018e224c463883d02461d6c0c98397073e0e141bb837d0c81064e0c98eb511091d6e14f8087122a00440c383771dc519b63b483ca85bb19b41cf839d06f205cc0258047008a049427e875b06ee062c29b82dd08f21d2e2af859285bb0de409281730cda01140098047009604ac16e874b010e1d6c1bb818b06fa024c758839f073a03ec00a81c50fc215743cb88351cba211a3f0c53709fa0fe42c94797818e22cc09f88de8eb713f41cf839d0256190c23c832d0316157c29b85928e97030c0c3818906ee1d2c321c6430a511ad623c855f0c7e144c2c9840b09fa0efa336c2dd06f205cc025804701e6030c0098015008a049435a866d053e1e5c0c581870a6e024c04a82850fc2157c105875a8fc3049429b829f09fa030c3f08ab9156e3acc1fc89190fcb15742c947e1853e241a3cbc045053e0054009812b069e1d4c049828504163aca3a9c29f1cee00440f6821a8cdb04ac06186430a5219b40c58187012a1d4a3adcab9156e144a3a9c55f0eb519b607981250d6a030c3a98095030a19b41d783b10426308c25984bd184a144c2de856b0aca0ab419a866907ae30b461585111d9223d2336c34f08f219b42bf858107691d6e23c866c8ea706243a5c55f08f2263422f84130b6a0ac42cd46b5810e3afa23dc55f08f20e7c1ce8539081611ea321c0c9018e254a31fc5370a720efa2b6c40b08bd153e1c2837706fa1f92294c855018a225a16ec3790245090609f88b283270a7c1a481930e4a1c9c39586f30dd21bb43f0875d0e96090410e8285051607ac2f78603115e23543628e6d05ba0e52289c47908f726842c943d7909a03144474379808a3a9215ec00f012a117c23185a907c507c62d281fe82e704ac0258047009203ec07e81c50186004c00a8045038e0af40f882ff073206f42a485630ad215b42b7837902ea05cc1eb888110f221dc43686c506ce1a2c23d8311061621f4434865106761316359849d8eb60e5223dc8810d8a21dc760887510d60d8c090886887af0ea41cc81c501860c4c186831b0fca1e9423d801103da010c146828507ae17542dd860488f707144208ec506c63a8a1bcc12b0186071c1cc81bd0ade15a42b185790a920eb41d081c51d5620dc440887910ee1b142948ec1032a21d439287270de61ba43cb879d0aee1314275851310fa1a0c342863f10fd07c615e812b0096011c02480c3008a190c1bf83830ea607c44378867019221cc2b6847902e6263400884651d22010a0f8c7530c860e1c1c1837f06f20e7c1cb8361057a071c095804b008e03ec07e81c501860054022849d0ada05cc0bb81f111aa230444988af119a1b1434581a108f6164c2a788d10ca623ca2a7c4ff09f2232476088ca88f7153c362847b119e17cc35a890d8fc21bcc3d8861283e311e44c6845f08ca174c008834b03e23b8224ec6430372011c15e8643070600540e280fb06f23a8c1bf8ec5070e3b1c36283631082012c7658753073e071c009817302ee269427b85031d9219a40ce84fd09ee3a8c61583ef03b21274627890d0462316462284cd043e226a4d2c83b08fe242a4d1c6691d16199c313801107aa1372485c121077d20ee0d085928ea7190c1c3838306fe0de41cf8361057a071c0258047009203ec0e28013107621bc41b888110da21ac43386c5067e03240c988730e4a1c9c2b684790de61ba43a9875d072a0c0c43e83230a061a2c343859310f214ec43f483b8c860e1c1bf8379073e0e5c1b082bd038e012c02380fb038a030c009890b0c8220ec2b689a290770e1c1c1837f06f20d8441d4641907a235446088af0d8a0cfc0c987250e4e1bcc37487530eba0e5418188d106461a0c3458687119a234c320853b0d55268e4d184fd0249268e23c8593134611e404a866c9347063429b8124907707147628ecb1d8e3a8c41d86c5067e064c39386e90eba0e5418185bd11c6032444f47e58fca23524d0c3ef08bd26361e980109317117c23289138ba6181a336c3f108bd190e15e81c70256012c023804901f603f40e280c3002a01140de85790afe158c2b4856d0ade190c0b98175122619b4440887910ee1b14760812110e919b61ab83b50256030c14f8ecb0cda16f41578989041a0bf24c4ce8b0cc919b614f8ea31d8e0d5c76285bd1d9223ca334c6690b2e19b2479c2bb1cc2188c316868b0d0e1aac4794913838a244c434888110e621b400886c501920d8c433886b03e6261617e89178c520ae2489c917038a244c14f88411d460d8c76282b90c5200440f782fc9227067c1da46438256030c0e381bd0ade15a42b1857f0af2152415e8047009203f40e280131216244c41b888110f221dc36285291d82065443a87250e4e1bcc37487970f3a15dc26284eb0a26)) (q (ReplayFast.packedGroup 6 0x4ac0e280c31d1a3a3c08d811d09ce15ec2c4858b0a0e13ec4a18981135626c44d680c5018e18e43648305027e3b044bb89a909a2263c4d7852d0a560df44d989a706be102c1da8463053a180c139817b033a076c17e8c290c4626220a0c19302e604ac025804701f6071400a8045062e050442880c5034e224c120819486af0f64121c1ed0085090609083bc832b0a7c0e488a70a9e06541da86c30d9e1b444698ecd11a106561a9835f11a61b1c0ca86b68283011400a801301fa03ec023804b02e6064c18b81c902560714061814106ae090c0d381a9018e0d84273858b09ee140c27e849d053e09041da838506ee0df438b8549116e23c44628ec90db611ec4764549870a0df43d2853308f711ec485449d818a04ac0e280c30c86226c44f8899027e1b241eb8ec10a9222721b0c0c70352069c09581c501860d842ab86c30d9e1b44090849d0a8e238c47288dd098b13b4262449d8256127436886cd0cd21ca445b88f11d921d3a394c6d10d9a04fc45f875b11751c5e45a813f11d1155e14f8357039204ac1da838506ee0df42de87a50aae151c47388c31166238c32983030242237427686db11c214f42ae859308fe235c29585771dde1e7a2abc35703920a7c1da838506ee0df42de87a5048211e418081210a6622dc47788f1118a23a447684ed1d921b6a299c13f116a3b0445c43618352031409581c50186190c154889b0242226427483610d861b3c36888a1113e131631a852d06db15dc76e84aa86c311e4180889d1d821b242de889e84870714061824306c213dc28184fd10b2217c42b86c90e510d8624e884d06c221542a388590b7a217c32a8533098a21621b0c49d109a0d8436186cd0da21b4c431885f10ba155c1b686530be224347364361893a213414f835703920ed41b0838506ee218c42785570e9216f442f86530242215c27687170db6216c29e87e48db71b14292868b0aee1b6c359474986ae072414f83b5070a218c36288590242215c394cec110b605ec3a947178aae1b1423f848310a6217429585f10aee39b436dced30f35090e0e280c30c86090c2c584f70a0613f442c885f10ae1b2476086db10b515260bd85488db7072435a424388f20aa442c85bd10be1b2409088571d82216c180839f04863b644234549931a00440f780428a671b34334874e898b217c36484790602216c760812110ad0c060e487488283011400a801301fa03ec023804b02e6064c18b812b038a030c0a081a70352031c262854909ce162c27b850309fa1b6c120849d053e072438b88b711de23a418086c90c720d8c17088c5067214ca38bc29f039204fc45d88b50d920c1439486391d820ed426888b90a5611ec45842418256237c24e82408db704ac36d4549853e04ac38b854908f216f42a3849d03921d2c45b88ef0d920d8c462835306ee0ed4366866911e2194c3a7474b827e22ec394874b0d9a22fc334875b8ca21d3e0ce8ad08e9707241da838506ee22fc4568651068a22e43a4c53d0e951ca618286c906720d7c1ca88bd0eba18dc374874f0581152614f81c9093a22cc18087290b7a238c364836311860d4c1da86cf0a922392394c38506ee239c3a488c28e2f04ac45485470db722ac09f88a5093b0df424e454788f215941e784dd09c6119431385a10c02166a262c0c5039204ac0e280c30c86223426284e70af6160c2c584f70a0613f444d889f11321b2418286391d82134444e852b112a144e2058512898b11e406281a9034e04ac0e280c30b7a227c36483050552226c09f83d70a8e131436788a10a930d1c76144c5839213142c945478a7a150c44e8ec11131131627583050d92157c2b5889d114619441a288910a8e0a8c4418343072a3bbc3af4345860a1b2426242a988f215941e784e306d2117c23285a10d9a1b4c4894141808a005400980fd01f6011c025817303260c5c09581c50186212c154825f053e1f2424e884d1d72064c0e48173008e03ec0e28015000a000c00086c9060a0d8c1a2884f01a60d4c38583b50db61b3c38b886102820d1c31b84eb05c1127614f81eb050a0a3417e83718b3e17547314345860a1b240e48363109e0d4c1da86cd0d9e1b4c431886110ba0db432983470be2127473742a982560714061864312a63b440e4884b1d9e16f442f86c908f20da442c834505523b7c2c942a9860a1b242a4855f0ad6216c431865106e20aa42a3884f098b0cec34584c48a8f07241a9837507690aa61b883050d920a8c154884710ba0d0c2f98ed486d311e40e4856510750d262a383be868b212c0e48ecf0b7a217c364884d06c6213c182847902562164275834510ae18e42688ec10a461d2c42d434590be213442c865508f207242a185930ad619a419fc19d02f239dc615431782563a3c08e83bc832b0df40f58984832705cc0258047009203ec0e2801303260bfc0ca831710de250c4878315063a069c4c0875b13610c5e17f831306320c6c4538851107a1e5c468419583260ea41cc82ff02e604ac023804901f607140618013002a01140ca8369108a20dc06281a7018e219c43985b71d420cfc1a2834910da21a4432830b062e08a44358285051604fc2d5860310ee07f427b8565079e138c00789a28b6f1b24365887d0b6e21ea1b4c3ad07560ea41cc82ff038a030c18a830f063a0da43f081a7018e) (q (ReplayFast.packedGroup 6 0x286a23dc0b5022d0f4631a84ed0a5a19e42548edb0f890bfe17f83618c4212d217fc6cd0da228c410086cf057e28cc317859b05760c7c31985a50b42168c59c8b8b16c20bfc0168b8d03ce1cd439c86d70dbe1f443df868f0cb6142426084a2858318bc2cd42bf8d9a1b4451886cf14661b0c15f81cf06c228240f08637068e0c142f082c1143a1d4429886eb0fb61a921b0c2cd057f1b343688a310d9e28cc361836107a2282431b8347060a12742f08a1d0a621a943ed86eb0ea20afa1b0c5990da21b3c6f885cf08f60d821e8c5cd0b92173c2cc86d10d9e162c1d684c50c8e11ec5c283d1010a37bc0ce8011024a00dc74644c58d9a047c09084c5117d11ee2e786cd0da228c43678a330c6a18dc5128a09023e048445f847b098b1b343688a3109e60c240e186cf1466249c29a834d032e1c9c374871d02d201143ce86d3145e1b0c2c783b30762021c008849d0bc2287405d846d022a15dc06d80d9144615644af449d8b9e11ec36786d3087617b223dc6cd0da228c43678a330da60ec41d3825d0bce17b42ca85990b7e0edc3238a250c6a0d821ebc60d0b2a182a1e8c6cd0da628bc2c7857f07620e7c2f7828b08c627942fa8a2286db024c0084369811e00421b0cb4d159e1b341d883a706c22c921b1c1970e5a1bbc3ef86a486c3097411e89d085ff18ac17f43578c5a0cd415d434b810210121a4cb6708862e221a2c08d031d0d0e36986cf0b92179219fc499067700343c587ab0db90ce619a8186862f16a41f243018f9e1bd217fc6cf0d9a147434b42e18e7a39341e542a987620e7c01e80370509090601f83e48413023400841db8a22125a0d4c6d10d9e0b5c32441a78da61b3c2e785e4832b1b342b5859283270a8c0ec821a82e71b24275854b0aed0506774819a809315fc366898a808f012c023804901f603f40e280c3002600540228173032607240a082ff075a06540ed884510de03140d381a9018e219c43985b7041221d418b84e70af6160c27b850310ee21f409f8ec110d621e418588690c721344295851310e1082623c83ad039204ac2a184fd0b260c042b5856510f2220443b813f10d60c44185887d10d219441a2886d0672090a0edc195025607140618313061a0c6c0ed8241034e06a40638209115e231c468813f0d92232c35b8357048705e4008420986360c3418983ad05fe04ac1048243067e0d2438b88b7115623bc276863905c20d0c44582a9067608a446242a987520e841cc82a8869313dc2a3433f86360c3418983a907420e6417f88a91166238c46e86c909da18e41b182e111860d0c19f888884870724260813f0e2e22cc45288bb09da18e426886c90a4614ac29988b10abe144a104c31b061a0c4c1d681c90256150c27e8349048611e42a38593116e22ac477856b0d9219a447883630ca60824462424386360c3418988a91166238c46f86c906c6230c0bc824300210d2627e854306360c3418983ad039204ac260813f1166229445d84790602164c45c856b0cd222fc3288345115a08260ce817918562634008820900850906061831b061a0c4c1d483a107320bfc0e288511096213442f86c906c62504120885709da18e41708343108e0cfe11482a9850a08243c2825c84830c6c42f80c3025609040bc84eb00222164121c3d5048509062a1831b10be0c3442683131096030c1d683a907420e6417f812b038a05e40088ee503da211c1428343066e0b8431886370d5621820edc30d032a04ac061864107ae14a40ed80c5027e224c44d84f70551076e0ca86410a520c341eb831b06260eb409581c510a2212c42f86c906c625040ed8857048213dc42c8ec102fa216a120c47906d20c0442c8ec110b5076e320852908f20c341eb831b075a0724061854309fa164c1b4856b10b2218c3348657067d06561d683a907420bfc0e2831506320c3c18e8195069206a406382411302263c4d886c906c6267408e89ab09da18e4170834303b625ba120c31d061e0c6418a83ad05fe141408e834b08f20c041b08241130e26fc4dd89bd0d9213b431c852506d90d8609f899712fe264c4cc852509da18e4268434b87520e8417f89b9130626444db86c909da18e41b182e1133e0d0c0ed897086930c741878319062a0ea41d082ff127a24fc4a686c906c604744a0894709da18e417083431272076e114819d03be09720cac195128603144bb4195832a0714282811d03b603144ba813f048225ea0edc479060225344a3894b04821b247608948832b065406280c712f1065649d80c9128905060c981730256012c023804901f603f40e280c3002600540228141032a211443780c5034e06a4063886710e6076c1a486c30d9e1b4474f887d0242131443a4349825616dc0908875062e13dc43b813f1d8221ac43c817b00220ce60f9834a83b704ac43481db0d861b3c3688e9f1d9a21f20edc86910de11e40e4812b0b6e076c43a831709ce15ec27b850310ee21f409f8ec1060a18e4435887909a20df4296852b10fe21c41af840b076a117c23183d10c0209cc2cd862905f90c5e43a84790602090443c8ec110ed076e43784fd03b5090623c81c90aca0d242c941db90de11e40e4812b0a86164c2b28877027e21ac1be8241076a0a740ed819d096630941f884cd18410906437833906b60d7c4328e9f0e9a0edc43841958392) (ReplayFast.packedGroup 6 0x2844090893083370d340cd43938b1e15fc22e86d30d9a1b0c1c98a8d151e2a4430a844314d105ce06b847b0da61b44367858f0b0a15fc1d983b109d20edc25980b30bda17941a181a70a6216542e585cd08ba1704290846908421ba43ce87b302e6045c05482590a0a00420b9c4eb0da61b3436181730aa615dc0e283930c2a20ba0b9ca65105607140b9442188d214c436686c30f021f5c1a384ef0846108404c84011d622832234c6d30d9a11b42348a6889df1b4c3668a83142611b47588099084513a626086d30d9e1b34361858f0b0a15fc1d983b114e60efc214843b022e20b40e28475053618543d987b70dd21bb439387a102e629c424f85210b961a640be892f0a6a0d340cb447b8da61b3c36686c30b3217942f38e1f076e11ec539882d038a11d414d86150f6e1bb43d084ef14de18b427444ef8b1615fc317862909b50d1e31b834689d31b342c2857f02e629c4317852082e7149c0b944ab81ae1b4c36886cf0d9a1b0c2c7858b0b0a15fc1d983b10a6612fc214843b14e629d432381170c3a187c310882d09b614840e28475053618545378a710f6e149c37687a102e5123636986d10d9e191c2cc85e687131b4c36785e686831b4c36886cf0b7e16542f341758b1615fc1d983ad073e051c746802f03790376030805f0b8d035e72184a50da21b342c783b3076210ec1de854f01ae070c0e288f91062019c08b40d78da21b342a784a5077a390c21d84290a5a163c2c5857f075a035c2b8857509d213bc53f88f902ea138c26e8e8d0c4e018403384a1002220c406e817b030a02344b58935148a117c1b2834d032e29ac39280c702ef1bcc39781ae82eb1b3436886d3150e1b0c2c783b3076204ac0b581510296045c15f896b10620dac14d8615035a036e3d887e30e5d035e36886cd0a9e1b4c5438e43085214b4361858f0afe0d040ba80db01ae15da06dce430852153c25283bd0da21b34369858f0afe036c54280dd12d61564535845d08be1724046801101ca038e2cf860681bb162c1d6818102ee00440928061028e3a3206dc6d10d9a163c2bf854d0aa229ac4b5845f01c6037400840d788d611d406d8a6b1062117c06b801082eb14b436886cd0d86162c2c2857f0f361e743cf86f30dd21bac39787270f221f5c38f84ab094e1a8c31d848b0d06285c2908a850d1212342868a45032e29fc49a817509ba046c4b5812b11f206b41c5816486831b44366852d0d86162c2bf8389069a0d0449a8a4502fa05d41218a8512d6154406d85771d821e6c3ce8a7f0de61ba43978791035a129c095848b09b9036e36686d10da62a1c2c7857f08d611d4535883101b6117a2a7c52d0d8618d427684ab0f221e4c37486eb0f8a1f6c352838f0cf1152e0b5815e8a4b1b4436785248a931b44367811d023619322a3c6d10d9e1b3454586551501148e1d883ad074e0e7c019803d1d5d12a636986d10d9e12a42df81210a4514ce25f83be8a0b163c1d983b1075a016c282821a8a570ff41dd45298da61b442d282110b8114963118df08a47165c32444e78d861f1433c41d98baa3762034c58f07660ec4034811683331b4c36885a504161702059c4e701661b3c36985ed0da206640ec85e50b2a1702273c0b30d9e1b4c2f686cd0da2294c52a8a0b0a4a18dc0cc824d0686077c1058b85169a1b341d8839f050e2ce413389ec83331b3c36984e70bd902ce04c8199008a148c05945258da61b4436786490b321792291c6d10d9a294c3678a550c6e18d45058a4f0242047c49688db038214d41a6819b09e60c240b482998e4e1f6438e41998da21b3452986cf14aa02cc31b8299141502ce36786d30bda094404c86cd14a21b0c2c7857f07620e7c2f283430b9a066449680b3104e071414d84750c2a1eec37787130202030c145846313da032452641998d9a1b3c52a86c3038214d41a686a50fbe1bbc39681988a271bb43db42998d9e1b4c2f680990d9a1b445298a5514a21b0c2c783b3076218d45278121023e24b446d81c10a6a0d340cd84f306121c9c374871d0f6605a428989b50532013c30a882708d602a408a8a4d01b60042289c6cd0d9e29543688a530c6a293c1d686d30bda04842c783b30762064c04380110176141601c811489cf0ec41d381a704b913462d0866689531b4c36886cf0c8e165c2df449d812a004217fc4ed0cf10afe15f86cd0da228c436986cf0bca0bfc27684f1093a28921f4c29b0c290bfe17f86d30d9e0afc2f286cd0da228c451984a90c6a18dc5128a09023e04841db88bf124e286c0e18535069a0fa425ac6e90e4e065a1f4c6cd0da628bc23886d114620c240e186c30b1615fc38e87730f8a05941f486770256134c32784df145912a636686d114621b4c51786cf14661b0c2c783b3076212a449381c10a6a0d341e886a507220c1c18487d70fbe266c45f86e90dde1ecc3968615033611c423a80991436206c035811689531b4c36782bf0bca179c36686d1146228bc36184a90cf21f143e387cd0dd21bac37787d70f6a1c8c25a88bf038605a4022847b1036131614d84750c2912d636786cd14661b0c08e811b144a28242968347868e1a92254c309060a22fc08d8a0887a30d3429a86790d4a1f143ec87d685ff1b343688a3105fe266c183848b0d9e28cc36183d10966289223dc58f07660ec423d449d876e)))) (q (q (ReplayFast.packedGroup 6 0x3ee36686d10da62a1c07d8a7d09d61e7439886cf151214d40e080ad0d86052c1c58303057e05240b589690aaa15dc0d880fd01f22a520a5c7c50d9a1b4c0358a150da22a1c07d8a7d09d6052c3ae86cf15120d340e086c3072a040433a8655057e05244b48365055a290a0a5c3910d9a1b443698a870d86040433c40fb8d9a1b4c0358a150f8a1b4454386c302a20afc1818101023e0bfc539406b8eba1cc438e86cf0d9a1b4c544834d038202b43688a870d86163c1d983b10c6e0c1414a88f7068615c427584ed09e229f45398a47052e052c0a88969057e0dac1ca81b10186044c417806b01f50a5e25f8b0880d71b4c366858b075a0e3414b80f7138206c4035896902963a3207dc6cd0da61b44543834309e2291c2758a7d0ae21c7414a88f7060a1d7439886cf15120d340e080ad0d862ad40a5815112d20afc1b5839503620a5c07d89c100d62a521a1c6cd0da61b4454383050d9e2a2431b84e6852b0c140e084f302c902b60568291810e0042103c3f700dd07462e4860483571724303405b8da21b4c2c783b30762045402e805b0b8d05d636986cd0b1e01241eb414f8da61b4472241418da61b341d8839f03da0a14146811d8baa1812082c00f0da61b34368857f07660e7c01f803b037a25a42d181750b7e29f44c6813514d2031c56a40af8b3e1702056c6cd0da61b3c54480ad0a6a02ba07fc6cf0d9a1b4c54486d1150e048450a863711ee00bc1db8a470952014455740ad8d9a1b443698a87015a23dc18484f30d860474082803b007203fc33b86790c9e18c40a0814e81ff1b3436980ad11ee070c04c86cf151203fc3e2419b94e6048450a41418da61b342c5857f075a0e7c27182fd14fa04dc15f4105823a1b3436980ad11ee162c2bf83b3073e06f44b48105026a29f40ba84e30c9e1b3436886d3150e02b447b830909e6070c04c86cf15121b0c0b980d7008a050453941058d9a1b443698a87015a23dc18484f3038602643678105151105060b483c30e3a18dc0a041758da61b342c783b307620f6401a83d514d20454523882f00a2031c54c414f8d9a1b443698a87015a23dc18484f3038602643678a891612059431a86370e3a29cc0a0ca150dd20484393819b1265047636686d10da62a1c05688f7061213cc0e180990d9e2a24095810582ca1c7407fc6e90e4e066c057c19d126502b604c86cf0d9a1b4c54486d1150e1b0c2c783b3076202bc0568175006205340a78037016225a415f866914fa045449981bf06060dac27585550caa20bc29a834d1cd6050407f8ab0815b026436986cd0d9e2a243618011015a24cc0e08535069a066c39686ef0fbe1a94080c6cf0d9a1b4c54486d1150e18d431b8a73023e285206ec269166d02c636786cd0da62a243688a87023a15245398635016102be1d883ad074e0e7c0578eae81631b3436886d3150e05340a782bf0cd229f432a8b8a815b1b3c36980ac815f1b4c36880af01ba0042057c3b30d9e1b34369857f073e02140de8969016224cc056c0af015a17b2058c1bf010a022402280990d9e1b343698a890da22a1c36183b1073e14d41a6819b0e4e1ba439f875d0162276408089c1060e0a4c1ca836f06d60d9450182bf14860a140f182ad040e074450a41018d9a1b443698a8700d60194523882f052a0402058c6cf0d9a1b4c5448535037e02640cd87270dd21c440428089008a0ec41cf80a9016220bc059846f020a0a4450183430515040636986cd0d9e2a2429a84730d8613c40e0879d0aee155453e875d0e220d342c583ad020a04040228051035623dc1ca8e8d0606054415f43e996c22c2436986cd0b1615fc5be84dd099a29f21e1c3090cea05a41c9c7cd0f461c8a1c7cb2d1682099c5af417389561b4c36886cd0b1e162c2bf83b1075a0e7c0b983bb077a16fc2e38341085212cc2ca859f0b4a168422e821b0326136c7138287071e0e4c1f48401084217d452383c314f910863668a5f141a18dc7188b7c88031b345c28b79170e18dc2658a1087d327ac4fb83c313fd0e4e1cf83b1050e1b345b08b5f165a2d0431b826713b90e3e36986d10d9a2a1c5248a6b14fe28141e185f516bd05ce06b86d30da21b3c366858f0b0a15fc1d8839f02e62a1c53a83b7096602cc2f28343034e172c2e6845d0a4229ac542840116b22db422485f515ce28140468287068f00e4008417381ae1b4c36686c30b1e162c1d983b1075a11ec0b98393016610ec1db811714e629bc41681c508ea0a6c30a87b30f6a1edc37486eb0dda1f5c38f87c70ec20d1c507838f08420fa4184830311d60afc0a88e8c87d31b34361858b0afe19dc32784e3025605941f488ea88431b34361858b075a13cc33988eb1d1a0fa608d814b02a224bc4b282bf069a0dac1ca438f8d9a1b0c1a38a0f08421a941c7834d0cf224bc27983e888431b3436185730a6a19e4497830907d3046c47543478c6e0c141a385730cf10e4e25586d30da21b3c2c785850afe0ecc1d883a7083e17b41df85e50686069c25985950b96173422e85c10a4211a421086e90f660e4c211811704ba3ac40cc83e90c6e2d845b78b4d170a2ce413384431c910fa636986cd0d86205c1f48a1488471b3c369841f0bda14c436886cd0d86162c2bf83b1075a026412c842304361e0c376872b0fba0d1c0cd846d09ba136c17d866688db) (q (ReplayFast.packedGroup 6 0x1ac00840a985c2079a035c3b3075a012401b858b005e05c401c80630da61b442bf83b1073e01ac17e85a10c5217040cd821b09ba0b34259812680d71b3436783b3075a012401b858b005e05c447d80630da228cc0b986d10d9a162c2bf84dd09c618bc268405b84f208da024c04900b60fc4024406387e2016e36986d10b4616fa024c6d30da201ac05485a5009202bc2df404987620e7c36686cf0b1e0ecc02d8115106615fc2328063051601243698011045608bc2f340af8da61b34367858f07620ecc02d8115106601ac36880a90b4a170407e806708ea0a6c0e28a8b0d86162c2bf85ef02ea076430981eb0f6e28cc3dc830302961f2c3908795076e29dc27686770cf2193c2a3863909c6136c50c812b0916059425388fb0a5e046c49b40a98d9a1b3c2c783b10766016c08a88330da61b441d680a9043602ba035c6cd0d9e163c1d883b300b6045441980490da615fc1cf81990152167c0ba82850baa1814035845e81fb012414840658856022c05d405b87fa1b34367805b11f61b4436985c7042201944198e450153163c2bf83b1073e047202dc04902c6016a02fc51b09b5016e03780110b1e0ec41d9811301520d02024c6cf0d9a15fc1cf83b301fa00c40de896d037e00cc01a804500ce1b440248a4b08e21b4c361858f0762016c2e3883300be0a6c47d81030c2617bc08ec465051a018a081c6cf0d9a1b44545830909e2019c23886c30b1615fc3db87bb0f721e8c3e587210eea19dc0b383eb0c9e134c0e040fd8d9e1b340248a4b0766163c2c5857f07620eb41cf8115106603f4020803f02e206f447d896d00a22a64062814f051a281a07ec6cd0d9e163c1d883b3022a20cc02486d30da215fc1cf85c7029e119403181ed0519018e36786cd14da019c50385f50281012636986cf0d9a163c2bf81f3106603f421f83d308be081c031859f02060122031c0fd040e17bc1e980670d9a1b3c0f9883308ea0a6c0e286d115161b0c1d9858b0afe0e7c022803100c601840de89c511f625b418384f30c261edc3dc87cb0e4219dc0b3864f0385040e12f81f30da61b441d883ad073e17040f6821b050a040c08e824b1c922a8407a8abc84972a9c07a8ac4823b003c125842b0179040e5718e4915b503f636686cf03e620cc36983b1073e29b407e8103007a050414682a90b3e04720a0c6cf0d9a29b43698a0707ae032457641038d9e1b34536810301fa07cc41986d30766162c2bf83ad073e05c40de88fb12da031c54c8aed009e0f5c4e285b50281040e07e806708d61b3436781f310660a6c0e286c3076615fc1cf8045006206f44b680c70c26040c3dd87a30e2507ce1d9858f0762385207ec00f0d9e1b3403386d10b1615fc1d8839f0bde17d4503828d0a4607cc01e8033008223ec51989a301f9081e2c7857f07a611920e1c1350383138c540419b8da21b342d0866481fb138c07e417b87fa0ef20b9c66901f905a630e81378b42166a082c3f3077503f636786cd0a8e03f45404101894a191a07fc1c3061213cc0b283930cf103f609b8b0a81af168c2cd40b38b460fc41f040b18b9a387a056c3f10779019e36986cd0b1e0ecc1d880ad00ce24cc05880b30a92035c01a8011011a044c10340d78d9a1b4c05986cf151212fc06b8a72816702c407e80ad07661b34369858f0afe0ec41cf80b3001e00bc01980350062044c57783e9037a20bc4b480c7018a29a4501828508be0cc428d818e81671b343698067126603f43678a890022090c0bd8a4315061a245c685cb0d3502c607e80ad016602c456740b38d9e1b4405984bf0c9902ce36686d300ce24cc1d380ad0a920ec409082d7016603fc008809304ba123207fc6cd0da623dc2c783b1076602b408b8105105d02ce36986cd0d9e05cc54440b18d9a1b4c2c783b1076602b408b882f01fa2abc07a8aef0d9a1b4c2c783b1076602b408b882f01fa2abc0338933011a02c447b804f138202cc1d68011007203fc10d82cd024d02c636686d300ce24cc2c583ad016102ce36686d30b1e0ec41d980ad022e20bc07e80671266162c1d68533155e2b3c07a8aef016602344e0804f11ee02c674680b1002103f636686d300ce24cc3678a890da22a1c31a8637033502ce36686d30b1e0ec41d980ad022e20bc07e85330d9e2a243688a87032e285431b8aaf159e03d4577808d1bfa05ca033c0ad0d9e1b343698a890da22a1c2c783b307620eb41d3839f00ce04ac08081171d5e20bc47b81690166027c54a804f138214cc5678637142a17b40cbc1a71d6105a636686d10da62a1c1d8839f074e0eb4033812b02023abc47b830909e6163c1d980ad022e20bc3678a89069a14d40cb863514e60edc523805102d1065e36686d10da62a1c1d8839f074e0eb4033812b02023abc47b830909e61b3c54486c307a1040636686d3008a040447b86cf151214d41a686d1150e13cc0cb4169838205a2080c6cf0d9a1b4c544834d0a6a07043618100832f0704184816982d20a640cb41b18b9a10a420d410182020d8a0a5c3a70762097407ec6d30d9e17b2033c6cf0d9a1b4c544834d0a6a070425a806681f700bc1b4406b812e0042033c6cd0da607043688a870e3a019c47b84f306120592033c6cd0da601ac50a806702020b445844067815a1b3436886d30b1e0ecc1d880fb105e045c03280670b8d) (ReplayFast.packedGroup 6 0x2caa235cb2d09962cd2234cb4909962d02220c3cd0847379c3a04421888e11245ac440d965a0b8c57f436f8092030c1b7440189962e0a1ecc57f0b1e030c2328b8916be2db41f5844507b10fae5af84cb16f10f0e2228b6c80931694024438b96f22e1c59b858b0afe0eb41cf82fd09be0f0c582422f86661a62024c0490716168411743e9879a17e41e9876a87b31b3c3668a5d14be1a1452b43d5805a391c6ea424b8d9e1b3412581c314821a1451f434386860f321e9c7bd0f510f0e17184cf144d08be1e185950da61b3c715822e8787059c2ca8360872718cc5b0438d8da61b345c38b731702110c288838c8723385c204438d94c227c2125c6cf0d9a092c51e438b80920dbe0b3859507620e7c2cf8363851a0d861988236869b0034370873a838b00b40e243438ed60a5635787bd0f5217ea131cb8709a62c120d7c1af052a2d8a0d7c263035d070636986cd038227ba170c23d04490a6e50f865314b50a565ae84cf15fd098e26584d31605081e179816082ef1334015830480930124080c5950d9a165c3678067866a1a62024c1770b3e012456f83430b4216945a58b5516a21abc5a086cd07620eb41d3839f050e3a740168263040e0b640808b490996019a103c2bf05c6081c57e42638b1615fc1a640498b4a01220d7cb81099a2c2a033c06713fe196c2fa87c103071dbc1e640498b461684024405f8f0e1262024c3b1073e167c143817702ce0eb402482fd1be6059c2ca86cd0b1e162c2bf8af515da2b6c578846515c6099c357841d0a362bac26d84cb13fd01261d8839f0b3e0a1c0bb85970da61b3c366858b0afe0aec14d805f040e138c0c1804902962d8c59d8b0b005a04045c08119099a27fc4fc89fd0be21a1471f41018b2e146c25140498afe162c27185970da21b3c3668295071e07b413386af15f20124170802b09a60f3452f8a7f0ed2102c3e984a30f0e374431981191672040424a41838afe162c27186d30d9e1b0c5488b5f166e2e1c0168b050296134c1718263057e28a451586b10d0a289c28d818316f2257408c8499035e1e1c39987d30f461da439a87bb0796373c0f3405f82ce16542c7858b0afe2bb456d8af108ca099c0a5805f08390a6e2c5857f15ea0a6c5c7814b069b138c103c037040d0d0e0b38dfc868307a4184c2d905750c1e0ab8010860b0f3417fc00d0ed21f4c36a42e18b2a1b4c36785e485af1f4c336417782ee2b7c2cf85a50b42059c2d18b5107620e7c14383ad074e3a745a58b450b1e162c2bf8b4108ba110c14c8afd09c60bf417184d3143d05de0bb8ae70b4a16842cf8b6d1662099c1d8839f050e059c5b985a30b1e162c2bf83ad073e117414c84e305fa052a0bbc5a102ed0aa604186cf0d9a27dc4fa86870d0a395214dcb8904ce2cf20bbc5a502ed098635785fa840f059c008414b8da21b340a541c194be17cc52c41778b3e07040b386d10d9a163c2c5857f07620eb41cf8287040e168c22e829909c60bf40bb82610297052c14d86530ca2278214dc6cd0da2052c15f865513fd09861d6839f02ce0a6417e857f0b16138c36786cd1c362c2c4ef89f713ea27bc342813f045e27c40c1895482ef0eb41cf816707620a1c14c82fd0afe162c27186cd052a0e3c117817704ce07b43578af909a6297a0bbc6d30d9e1b0c5488b37160a098413182e309a60afc5148a2b143e1ac43428441144e184c0c187b102ee257214cc037036603c214bc7d30f4d0a565c382671675081e36886cd0b1e15fc5c48b3d171e099c2d1845d16ce0d2401689f313ee194c32881c59c9e07a20e0c3b1073e2bd41038aed15e20a2c35781c10d9a07144fb424b94f21a1c53d422f82ce165c1d6839f057637cc17e41c38d161a24024418182e629943438a6282eb07b43668a670d0e29920b9c6cf0d9a28dc51d86851471059e0ba809302e6092c0b3809516da070c1348b750186081c1d883b30b1e021c089839f05161b340c085a116e61abc4fb8815045e031c0bf895a845f1b340248a010d1227a20c0c09516ea030c1d883b30b1e021c08986d30d9e16142bf81850a4206041b08b6f052a08bc4fa868713cd0a5636886cd009218cc502422f8be2204c063895882e327342f889c882cf070c06180930b2a1b4c3678171045e059a125c5950da61b3c2f380930386030c1ff817102e601dc2ca86d30d9e08e42f2841f052a092c1a542958126070c06183ff02e2111c22285a316bd092e3be87990e8a088c13482650b4a2cda117c40d0bc9081e2c7857f02e2118a0e1c08d0386025457341c38b2a1b4c36785e70b3e08e42ca86d30d9e179420f808d038507ce72f822483db17dc2fa8066838701dc57681c3080a071622185a315c5070e049817300ee1df43cc87450446070672b85a515b506a6406882301961ff20b9c5970b2a1b4c367858f0afe0ec41d380870bca179c214825d168a167c5a5808d15be118c223817516aa05cc0d48b4c82e705cc36886cd009218cc53541758b2e165436786cd0d32061434b41738d5e16845a841718b2a163c2bf81670b52117a0b3c6d30d9a0ec41cf83d70c0a16ac1424165854a044a0b1cdff0f59053e2b086c08297278c70589fa8283063c25185690379047623b856c820711fc29c859281fb19142a086aa81cf18a425140af8c4a1684753406b806e039a024c049011a))) (q (ReplayFast.packedGroup 6 0x143616c835684e302340d9822901d209c408b4505887e0f82279c01b01ea004c23983d9014d13c6179835689df10fc20244ed8c5a0cd415c44eb811a37ca274c40509cf0f9c20f83ba85af0b5c0df44b5804e12d2268c087033a0632264c3f3006a01ba262c6ad0cb1130e01f8290896b11141e6446d8bde11b20a8c02b02a10af604682bc871f016c1c744ab86263aa2254c6c50d65129e3d18732801b1d64006447f8eb21c6a23ac7590e09119e3ac86fc88c31e6437d440d8fb21d521ecc7bd0e050f0e3e986f6872b1d8c1ca400d8dca00320dfc6d5001906b60df81ac829f1b340a740fd8d9e03f20b2c1cd02c90ece36584c483270c4c0c94117839a045a088c1cd0221043e0e6810e822b073408a4113839a044a0dec1c703790e3636686c086d31b4434043638d9a1afa1a3c6cd0d790c1e36786aa8607022423a42c1812e132215fc05b16810a66018854a851f0e542bb86f10ec90a360d983448513107c7214229811a0a620b9c4cb0a2205cc0038009035f10240d3ce89093105ce265851102e6002c71f4173899614446fc411d88ce15f4230410185120e6c14740ff8c4e166a075c57f0b1e11945c38aed02960a6a070c03906d1016e2e782c100b502de14d8b8b0b3a2c9a02dc05b0bb203fa054c6331671016e08080b70b1e15fc02d80a9012e176c1a380e080b702dc1d8839f0152025c2ed8363016e016c5b38b5f16c61abc07580a9012e37ca075cb63075a0e7c17e840d057d02a602d80b716ce2d7c5b186af0b1615fc26d8b5d0d9a163c2c2845d16b2148423f851114f62b8c0ba81ae80b7040402d4069805a02a202dc06900b6176c0b9811c80d315fc02d80490da21664366858b011e01a43328667060e1372034c08f0b1e02dc2bf805b0bb6117402486d10da617042df811d04f200e40758deb00d104762bf858500b6176c29085990239016e080805a81c311940c0405b81c215fc2c780b700b611940b98097030310a420c41738afe163c05b84650b16136c1d98585073e14840b9822908da2e3c14d809306620bcc0de818e82e716142bf85210b16136c5c383d915d9038602d80b7073e0ec414680e1012e0d82070c05b016e0e7c1d8828d0afe163c232858b09b603845c4830308da0702070c5850afe148402d80b7073e0ec4146858f08ca162c26d8173071a0f640c0405b9c3e0384198805a81c316142bf85210b1e02dc22e808f0186162c26d818102e60c0c5ba8349066203841e141738b0a15fc290858f016e11742c584db034e0e2c221833102e50e2e5b984cb16d506062c2857f0a4202dc5c48b7916da14440c0838a88ff2d9c5ae86cd0b0a15fc5ac85210296144453243eb811e09e401c80f080b7023c02d410180921b44366858b0afe040214dc3eb0da21b3414d42c180920b02103c03d040d11ee0138df888eb173c128823488e32bc42698ad488db052c2218ae68713009c2248e3e84971b7400642298b1615fc26d81a7035e076601e836c834f16142bf86830a420cc41254181816e2bb40bac08f1be505ce0b981c30d9e1b340c04141838605d208ec093075a0e7c19882bb031e0bf40a9801081c30d140708010816f012436986cd0b1e15fc2ea86050c0e09fc22f80b7028204720bec0f501a1050604b83b3073e189c28d833105760bdc0a0411d816e012436886cd0b1615fc19886291bc60aea05bc58f0d9a012436985d50c0a15fc303827f08be025c21f81d90da211b456d8b2d004e047428d841b0b7e0f9c1e4876b0f7a1c2c1c4825f0452063c0c681a5016e2af403c80d2823b1b3402486d30baa1814303827f03b211b40be858b0afe136c07f8331167a092c08e81a688db012436686d30baa181c302825f087e166c724862316c2389c2ce8b1688d70124724436f8eb21c3a117ce7f03d1059e3cc870c82a3134c1e641018c52378c33340ff8d9e1b34316822e80cf2d445c3826902a101262d285a30092167c1b7857f0b1e030c232806702ce1654238810101fd0fae36886cd07d6381c15f43eb8ca2195c51040ff8afe163c02480c308ca0ec41cf828501ba052c2d080ff02a32dcc5c782a916a103fe2bf858f0092030c23286d113e61b0c1d6839f0c9e11b423583eb05fa11d44f7812b055a05444ed80ff112d11d636786cd13ee27d44f383eb0d0e2cf40e28b6688e71b6400644718a361072237cb170b3a2d82236c9df08d71b4436689f70ca627ca234c7ab0f7d10063d587d480cf168c03343eb8da21b344fb865113e5019e2d2806685370a6c52f43d18192032c3ff43c383820fac5c4430396ce10045c7417d88d62cea033c5a100cd052e21083c316bd019e02480c30b2e165436786cd0b1e162c2bf83b1073e136c0a58b6316762e041b782850b3e11945c384490382130c03386cf00922d4413289f50da227cc36689f70d862e3c343868513ce1d1c4f8817d0e8224843e987351c3a18cc18183d087d71b3c3668a5f14ba1a1c1988a348297162c2bf84db0092030c2ca86d30d9e0ec41cf836f050a167c06e814b05b211b41f5846908d601fc70e87350fa61d04706822288db052c16c857f0b1e0124061846502ce165c2ca86d30da21b3c36689ef13f227fc4fe89fb0be22cdc5af8b79004a07a4222873b16da1e6420e878d0a12124425286350c8e2e1206ec0dd04ca09ac5a540dd81ba) (q (ReplayFast.packedGroup 6 0xaa602081fc8537021c0ce80be84e338a424b41ef80fe03420ccc19d0251037e017820881bb00cc00840b78bde034a058c097046902a604b823680cf0f9c031c445004e37d41a5405b883e070a024c0670da61b3c1d883a7073e018c02d80490bce179421d825d03320a1c14281ef01ca037c00840498a4a02c4031805b00ce0ec41cf85c9050e066406e80670762018c02d839f0b920a1c0cc8525009211bc22180a91645012636880490d9a166436985c100ce0ec4031805b073e172414381eb0cce0664058858f0afe117414585250b7e0ff405b86d100921b3433380390b1e162c2bf84e31bd609c2131c0831ca9070e04181c283df012436986cd03a107b62e4859a8387161420241ab88021a3a0cdc26b004a07920cbc03507c505c601a80108297173c2cd41418b9e09440448232820f380c3a240f381061012033c06300cd03ae03c84f281bb386458d40678356012436986d10b1e15fc058845d0b7e17041f3820100ce2d7c0758b3701ba2bb4079859b0c52041c034822904c5041e59b8b8705c608a458240f381d60ec436886d3009217041d685bf01620ff410d806703562d7c59b80dd15da2db402d8b4b0106163c2bf845d0b3238445af8b37005a016c5a58201047203cc15c831f044a1d0415b8ddd0c9d03ce75881070325037602d814b01b903ae0d5806703322c8c05886d10da601242e085bf00b61b3c1d883a701e6097421d85e50b321a9414880490da21b342c5857f03de00f433384e301d503ce36986cf0bda0edc24680a98b3a2e12033c6d300921b442df83e70162163c0d5857f08ba016c36783b1074e03cc03383fd0152066412e85ed02e2107c1db848d032e110c0a04197857e2c5c11e8ac48283050404184050eee379c1e48021152a08f454e4141961e16745a640a98da6012436885bf0162019c1fe80f30b8208041f3858f035615fc22e805b0d9e070c0cd80a9028200b413383c915821dac3b8807d0ef2394420281e7083e0b642f685e5032e166415b41418da61b3c1d883ad074e0e7c74e8abd1542020c010801307921d9c3b583010e861de402b84050812107c05085090bca08942e58141167902a60cd81ab0da6012436885bf07ce170410080f300ce02c41fe81c300b6163c2bf845d0d9e0ec41d683a7073e27d44f9846b1d3a0aa459e85cb06f202a20cdc1ab0da6012436885bf07ce170410080f300ce02c41fe81c30b1e15fc22e86cf071e066c4fa89f30b960de41c941c38da61b3c0f68443057e2cb45538ac50106007c00981e50e761cdc2308dff0e86015c33c8227047202842f38e090b96070c1a441c18b9638ca06ec0dd08d5066e15f838f05522d9a033c6d10da601242e085bf00ce0ff436986cf07620eb410d843b04b217b2033c0f30da21b4c02485c10b1e06ac2bf80b108ba1b3c21d85e50b32172c3528067057e2b8c5b3842104d20aa2033c58f0afe117402d80490da21b342c58443052207bc01e866709c6070414d806708e103ce36886d30092170410085bf07ce163c0d5857f0162117402d83b1074e2d645a2819b16360e2c12e842303da09a41338ae71662041c01c8e13155603cc010801500ae0f24233877088470e9c02d80b103360ec41c5825d04722d145ac86d10da601242df83e70b1e06ac2bf845d0d462cc42948aab00421a94573846d00fe0f2421182228d4b00e46f546a38da21b4c02485c107620eb40f1846b0436041c236438b8162066c58d805b168a1b4c2c781ab0afe117436785ed02e208f421d8ac882e31b4c36681708337016c5a28b590da21b4c02485c1040216fc1f386cf03322cc4133802d03ca1cec39b876f0e860f2c26086a30bda179c1db85990336127c1c546a38472096433c8ac88d370ab40f045f38a261f9a0b8c5f302e2273a2f9c1ed0da61b344ea85f313ad1a5e2e68687811610bc20c4681806607ea33cc07b044506ae02486d30d9a06aa33bc5cd083119d604880108ce701040ff466d85fe0f22334c3e70b8503c607880e90542045a263c44308090a3e263828e8ccb12cc1df46598ba238ea1aac355053a0ed232bc5a907c119565668acb0769194e72982228ca311a439c46438b4a190a327c2d903cd13a601384e88c9b00a40f34645899615b2321c20b03f519063bc84068c77129424b4639859e0ada31bc48102c918d620f83be8c67010401d8c748b0b16143bf46318dce1eba282c5a307e21412313c5a307c118562218150829f1a7434c8381029d0c4618883688aef112c2bb44e9888a13a41e4461387e20eea257c4af09410c6e18d8368843308641b4460d87ce0eea305c10901710bae2d2820f05d607f2303c4431cf2376a301c33509a117de2048e89092d17d6356865a8be31694139820d03f5068e0c481c90346164a2f7c1670e89171e19d84948b6f01042b845b585c600a40f445858dce088a2bbc3ed07c115d61f883b88ae709a411145718b4638d21e2c4430789129e0ce8186872b129c1ca42df84ca00940f442db9bc2088a147c2df05b60a3a2b6c02d0795155e25f83bc8aab0ef41dd84f50a7e164a2a9c16b00e5153e1f384a5077915363a1822286130c7c184454b8c5a3a622a4c2650445151e01384451bee101229ac01b0dc514c60d9806a887310e41df452f8ba216ac719452d86fe06f2293c02b0795148e26584cf1989) (ReplayFast.packedGroup 6 0xd8a1a8c27b06a1096e12d825507591b5e08c86d68e7b0bd415b473986620ae226cc4d9007e0f8a39ac08304490e7e2e7839e89d3020427444ab802612aa0b2c37502c9139604084e4816f01fc05b447f805611fa0d1c08703450fde00d83f687cb0f9420c45478102151a2e0c59f0b811cb623b872c832710a40c941f3810607ca238c5d108e1128e31784a28dcb009c37246c3849a1b0a235c5c908d511b62e4846c8a4b17542924733805a07921a4c33106911ca63178e9686c3024c1b045778b5215da37bc03d0e511bc604786f686f302441bc40738b4601ca374c3870de1163e1c386e8890f024c2c742ab890e0aaa054c5db01510bae01e82ea8e5f18bc15c45c18c2e1702396c47907751cae224826b038905fe007816b02fe0562394c5af05f607fa393c62905ee0ada29dc53b060d1c9614e82848e4709640ee4721853e0df40f582848c7718ec092471f8116106a38ec3cf07751c6e31281368e2f071c0e4818a8e2718a40a5471180460e42071c5c90c2e038a387c45304e11c36314870b8b9238ea383c6af0cb51a2e2e6808b085e106a344c62305a20ae2342c68b0d121a14410468b903e1a2c4194705842e07720d3c1a7080d1c0e13281c28e0317540b443c588860ef41df83e7083e39e41e246ff8dba0ec237ec32705711bee0f3864d005a007c5dc454980fe152225dc2690bf112de25b84bb07611bde2ea827f046d1bd6016800c8de700841e6464f888e09ac32743f386ba0a7412e40b7816e089a0cbc3f3032d164e00d8447072109261988093059a0ad415c859906c208d40ef829d06fa09242c946f18ade0d1a36dc2b906160aea361c5cf0d851a3e1ba81e10d1e077a35fc3ef07790fde03c801301ea034435f80a484e3174c20e4193891a157c20d400b80ee161c0e481c70b02064c245800b0a4209c41108337030d09c603b81c9039a39c20c0c5a307e2170a005c3f7032614240c0843f0db61294205800b000e0eec1f383c904e21db236dc18108160efa1fbc3f70302102c20986db00ee1bc42c785e08de307340e4807701750fde0c0840b00ee0fdc03b858f0ddf2cfc03d8ac2830317340c046eb839a071c1d7839d01da03a401c82868bc3178455f807f15651a8e0ac815d007e136a2f0c07b00f22b720c0c077030111762d08e6283271bc40c94379839a071c01d845101d1064e0c9807706f201ec22e84e387560e941d7839d0a36195222ec1cd039210bc05d43798326146c5a3419383260de4201c4030106020456e4403968601fc5724379832607342018ae500f20de45634403832601f40408ab3039a0de621d86a28327064c378837887ef07340e480ba86f307340e480770176088637783f68327064c03b80108327071c0e48077030e1bc40c9837916d2020c5a34193863e00dc01d802f007216040e681c70392161c1d7839d00ee1424290862f080603b412f82870442020c1fb80b90bc22a8c1ce83af07560e9474e8b3f15f616342c081cd03962d3c17e84e309a60b8c0c94221839a0724003807716862cbc37780b9047208842f0874116e2377437581e8880718bc2c68581075607340e48591073a072c03b845d08062d0c5548b5716021bbc05c85e116e20bf427186eb09a6064e15b88b71032064c02789948c9319ec32444038b02164422e843f083e07340e480770106100c1fb8afb167e1ddc05c8de702a22d3c2f0c5e101fd1bc603b858e81ff169c07f46ef810601ec56343f7957e01f45a140ef86260c2c0fe40ed81da003c0774165864e0eb2039c3f7006a0f82036c06d00e612140b246ed8ffe04cc3f846eb965e0b8c58044e5804e111418244e189ca15ec27046e98ade06f2372c02500362f42370c42b07751b7e2cc859503fe07f415b82bb06ee0a7c18982cb07591b7627e84f507c5094e12b8253075903f61ac80fc8db7024422884188db3174c229841885f300f417c81fe8daf133424a46d5890a0452369c1fd06fa0c2c02446d18ed60f2223ec47d022d1b3e12681dc8d9b176c1be837501511b2e2b586c987020d1a363c56b0d7b0dec1a343e5877e106c1dd84fd0abe14dc23c83b08583176c35e82c107c20f94358c55d0d6117de28885f68d87003c11a823303ba0784360834f0d851b162ea82328d870ddc14f83ac8d83078418981dc8d7f1bfc38346bd812e106235bc51109311ad6356869e8ce716c433941af8a2206ba1a8c23706a208ca359c00f04651ac627b81028d57111c20446a384a202f2347c30d054505561bf81550ad206f2327c4090e12034a058c5db01610a8e15183510759164e18683ac857f071c0e582be8b1f071c0e48331030d162e0e481cb1d25161603f800c8aff07240e581248aab0ab40c345458bce17a41ac85298a8a0c1a292c27b0b5608dc00781fe88ff05141e6847f0ee113ce01882908957029c02b83c30e011236214867685570aac08b44718c4a39ea237c43b077511b630b859f08d60e14302446b8b3e185c3044461817e02ec1528114884704a409283151d190d5630b85e8809301241aa4421809215520d1c0490345040e0248102881f012435a43b5809212aa1d8c0490b250eb602483b4874f091c119439f809208cc0fd81ff048e0c341da4393804e0f221c7c40f0b350e2e482813310850de628e81888693024c0c742bf85e6056205ec0890179))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac14380e8809f212402781cb038e13040ad800f02ba07240c381a9855a1cfa0abc509067d013e26d81cb0b1a16040e3804f05b21a8c0ab8158809f136c027880102af003c314815707b6104c2cd41578b420e3c33b404f89b607340e48065075e0e9402780698b160972027c1cb0b1a16040e386a3075e0e7415f828509b607340e4804f15b22aec034840b082a00447178157153e03d4064c7f9100e028c4124069857e07340e38051082200447178157153e204407a83d11051013e0e5858d0b02071c35184db009e1272028c1cd038e07243fa81a900a2271c04e891e80a303140648960809f0ebc1ce82bf050a136c0e681c7039200fc0188157009e2b7455f8aa3102203d41e887f9100e20a4051840b1049013e0e6850515c22acc54b8811009e201c10f823d103a1a6c56b404f839620c44458051009e01a2418c1c9043e08f404e8ad70d3624a2408c1cd0392248c408809d139514160e681c70392099449189571022272c063809d038a2b0a26dc2bf001614242c68581038e07242c381cb08a62124290833906ae003c046808705b20bdc0ad84db0982212c2bf84a5109a129428481cd039614145a38add092200943c38ddd0b16079c586820309922a8a282c5090a0a2b2c55984911c6e0b7a282c00b0a1220c4282849090632ba4418823d109f162c58f45058f121de42828408909b0ebc1ce828516662b645948abb09221e243bc8e09081210fc3fa484b96d22d0c5978ae505be1cec7168491094a15fa417c82f0e8d21260e481cb09660492423c429077520ce221878a905702540c344d987e21362037c1cd03960ff40374801838e072c41947f5839a071c41588470fea028c3fd80cb10011fd60e681c703921fd406587f2908f071c0e480a1018e027c47f482b8fee027c41547f7839a072440280a30fed21162908188908302340c4483d888e09a4130483b899a134c5bf48378b5607b2419c2f702b107ce20f81f290631524417cddf05bd17462e8862b1c7520b631686589057071c0e48921018a240a06bc62d0b96035a229c58b08a5209e2c08587066a1482229c1cd03920e941d7825d08a6021c05d45a787fa11ba083c1070445114e1d783a5087609721edc5810b220f6c2d38464850f114c14346958b02071c0e485870a421a540c3482184ce110c0e1481f8006000416d4439903610e435f83b0903712e425e83b0902f18a415b4675805e19d231cc6230c710b0e16181de8a07159426f42a383be0a8c0f043118a060c423a7c5af0e9d20562d782f5102707f414f81fe89f713ec280849e8e7b18a439e4117854e045a3efc03102b1170e30b859f0b851f76045801086b70d6c12e478386fa0dd43ef42cf8c460b3c3ee474b804a1e0a0aac6d70a9e149a090c2ad09461284090818b031a02340aa45d9829a00420f2c26703c90bee18585d90e9639d2174c2e9058a0ada140c28105f101b6018816b00d909f617d803d03f909ce31182b883f309cc10681f884df09f4137480d8a46133469846ff8dfe1192250c62f094119be17b866e8fcf18a417a85af0cdd1f963bb8757852e0982289c5130ead1f8e0c3837f05751f8631782b68fbf173c11b46b38c520aea0fbc1f903ee165435947dd8d1e0ae23edc6170a8317a42f2835d0a820c1a3ecc53709ea15741d846b1877a0efc35884a08faf09941348d648f6701e43d9417d84d605f23eace7d02f91f4e10b82dc8eeb01e460f447b810211ea3b1c0270ee9193e040864e8cff168c33f475d8b561d721a8c5d506a117662ec8762832717340c9441b812a106a127c093049d065e2d1819689b316b426c42bf807a0afa081c3f502051f460698509063e1f3e0d2818e8f9b14240c7426f84de0eb218bc44f062d1f2e2d0814a8f93082c39147c7887e105a3a4c5a504221d223e2c43f08d51efe10b81de88a300ec22845f98bf20e32349c6170b7d0e360168de71bba0f241c68732883b107434986048837175c20d47bd8402388a3ddc5cf0b9a34823dcc5cf0b9a35da3a9c51108861d4a324c61d0c91190e2d286428f6f187433d864689331cec0cd4329899e1262127c5cf049e0ca411a449985c61262334c6230b350e361008668870f0e1c1c645f98c2217e23dac2390bd11ece1a68e1c8f63377470e479584be11aa24cc5110e0e1e5424c45ed8b7617b23d5c07b181d1ea62ce8bfa8f4f16746e447a584d2089a3d1c08308111e8628885938102164a350c54503c11536133854c8cff0fd433f85be8d1b1a84346479f88d21c1a3cec083010232123cdc08100fa302a3ccc62d1ce51e5e2eb8e328da718b475646438c86082c0ef86d303b9147e17181e6887b09ac0694435886a10f220dc51f0835194e01182690ca51e5671687c088a311441bc82c08f27008c2c2447b888a11ea3c8c511199d1e3601582ff0a4d1e2e6fa84048f0b149c71c86d68f0701e43714781805633023bec02d00422f523bac26908920fa23b9ce3d09291da616c81448ecb133474185268797132c1e5475f80561d7a3b1c33304691d860148760879b133401583cc8ec3099c329475f899a38f436b4527899a149a3aec27b03fd1d6e26583cc887b10f41d84759833a04923aac1190ea713340158e3e8ea3083c0fc474f85ea07e23a6c2f706ad1d2e1be80488e9300cc0fe473f839607240914363870a) (q (ReplayFast.packedGroup 6 0x1440378131009e16342c081cd038e07242c880a3012a104c03584dd0a1201a4246843f08ca03140648963120a027c3ff40c587760f9c0e681cb018a032406387f081931044386883a818f07240e58843013e2362062c00b005e10440968135001a1dc41e340a3809e16342c0859108a6117c3f980e5018e027442484dc813b10443f9809d026a07340e480c880a301bc098800b005e10440e381c9078201a4284818b063e01ac0d4822102320a1c02888010a1201ac0e381c9044a062a028c3c100d2142403584530fe600bc098800b08220464006877f0dc61d140e381c90316097c06280cb00a2027409a80a3044b2d0c288833516a5028e0e381c9078201a4284818b063e002c112823d0146162c58c40a3801607340e4840501461c743fc4287838e07241e080690a12062c5638511066a2b4a110c22110922b2a110c1a900de2124110409d839a072c04e8829100d08861e080690a1201ac22987f3038e07240c5831f039607342648131005e16042c88b47155a03d43e583c301ca1f54231825f04ca16a4599804103f60804306805683530f04034850900d601bc0d1828680d7025403541a3838e0724284818b15ca144419a8af2826310440e681cb0056068a037c08d038e07240c4806f082a212441340e5839220743fb80a1013e246a037c08d038e07240c38411011a01ac284806900561b64375843f09b6002c017831f093a00e4072806f099a138c5bb8b33168e04c4133880080df01a4208802b001600bc1828221023219dc37c81a916ee2d1c13383da80d7071c0e4818880d301a4005c00b038e072403b818880d301a4208806f00d604641bc406b80d600bc00682be86f321245ad42bf80d201bc3c781c90396212431d8b5a80df01bc260800f0ae101be26085810b2201bc15f857109be04ca15fc1c7039202b40c4870b09361a52099c5a31ccd01be0e484c1038e06242d183dc80d701a426080190ae201ba034c06900de10440358069102204640e481cd00ca121c377802f067d01a6243806b012a104c0e481cd00ca072c2648379104a17842aa8221057e01a407a8411039a071c0e483a5075e072c19c869b073a2d1c42781230b1608f4156825d100604cc3fd439d805e102c20842bf805e10442058aac8443104c0e481cd00ca00bc1d583a5075e0e743fa833f0ca901a62098379039607342648825039201942f0855501ea07240e6806506f217840e584c9104a00bc208840b082607240e581cd0fd201945a380690fda028c21487ee8347008c41284c915c101ae243806b038e07240d1808d0671068e20881c90396100c42481a315c22d6c0118125094a124a0d1c1cd0396132441284030392072c09284a5097e124c5bd859d109d01ae42481cb039a013c2c0858d057e137426485870a42071c2c8848700d6068c2298221104a15fc252855509262b2c5a38aad109e03d411e8808892700bc20881190676124a2aac02f08222ba4205c119067d0afe2c085870a42072c4768411038e259c0998a2703521c5a037c01900de0afa1eec3f10776102c1ee44df8076118a1e8c4290b9a17921c5c511080d0afe208802b003a2a92060c3e107be16b426f402f805e026e21d80c0805f1044027858d0b0207340e381c90396162c017801700262a6c42484c900de2c7c15f84dd001e20ac266873f0716155404d402f8b161044027858d0b020eac0e681c7074a0ebc1ce81cb156e00545498849099201bc0bd803307fa195415f84dd005e129455d8075099a2acc100875f0dae0f443c38ddd0e65026e0e681c9124a026c40c438b882207340e381c9039604fc1c5809b0dd920c6252878490571044027858d0b020f0426684dd039a071c0e487ff01362412412c825082103ae11e80ea9053028c3f64807839a07240e5809d107202843f440c1839a072406080bb0112114a3fec4cd06091fce3f98806813b07240e5883f039a072c443809d0fdd1fce0e681c703921fcc480809d0ff91fce0e681c70392028c05087f2904b00740118a968fd7133419f46d981221b6233bc411039a071c0e481cb027204bc3f58676826310440e681c70392072c09d813110a61fae3f5809f1069208e267833e900f07340e381c9129e23fc04f87fa8f971044011807b039a07240e580cb018e20043e5812d100e1fb240ec1cd0392208c4e9809d12551f56208802300f607240e58227100202dc3a0812d1c9607bc40e80a10fa920760e481cb1072027c44347558a121d52408c41316b51be6208811908262cca034c21d074a0ebc03443c38822008c03d81cd0392072c37c83c31cfa1d0c0df80cf044a1f2c096880781461fa2400c6e31bd11fd6208811908262b2a3eac09d107d1f2e20881cd038e072c3fe812d0fdd1a8e2e48e808d371c5c2c081c70392161c41585208cef10440e381cb027204bc429451b8faa11ca282c23d044510460278411160e0b4439f4411809e162c2084413838e07242094415838e072420a44db8a3601aa20ac08d030d104e28d8095031110462ce8af687b7071c0e58951111e04d40e2438f8c521f2a15fcac3002e2c4a143c84915d1087e2ea8e3a809f121c02741598b3a2dea074c03f002101ae0e381c91081013e02781c7039201ac007818880d7013c38b81c7039606a40ac404f839a071c1d7839d057e136c02780370122) (ReplayFast.packedGroup 6 0x159c333406988de10ec12c87231cd216ec75b806881ab09b406a406983ba0efc03483ba80a7379c01080530ad916061f3846e890b121408840539bba1c540a180530c9915962b285670c0915fe2ce8bb08aeb167465a45158b3a35f224dc59d1b41041e0418106857f00b415f4489847a1452218c49b0c321cb41fc843109110f6e1ed85751aba13346b44575899e134c6ac45698a1237ea2aac59d1b81154e30f86a70b96191c2cd85b30aad01d61fe817b0f7e085c03a453581260cc41b0842104690b2e01e8208858f0b1c16580c8844b10a42468193044911e608c882288a30abc13487570e8108961df83bb08f20a8a058c451012e031406381b10326123406080b10a6e089203ac11f00e9147601d86568a2b00b4277450784ca15240128e0e8a0712141dd44fd8042004c37144f5833a2452277c1e51bbe02a2271c5a307e216fc27f80ac89bf134c171872a80df112401380770b9a211c21483e700de1b4226dc4cb1c7d135600a853489930dfc06444a986e612a21dac4f7076912de2be858909b912c6224875e895f04643a943e58b3e0f92077c81303fe03bc1bb4123833a048a1d1c2cd07450f8e17a83568143133c05043e187c6140c1f044a3896602b224fc04102f10af631782bc82d705ac3ef449d88760efa24dc48509020eea09ac08b0269115601b8dea876311541d84495807e05e2225c4cb092910be166862907460b3448b440d85a209cc15b831f05b220ba1d3c2cd0e4d0e8e0ca82b683ef08340fb438386ee0e0c0c342d585aa03221cbc0850c15084e10981dc86671dbc108cdff09d101c6108807085cf020435540498c5a01220cbc2e7058a0ad2089c1a509820582082c62905d200cc39e85af05ea205415d837703fd0376206832281ab173c1d340ab823206fa039c19702f6041403984f50a7e159439680ca80e31694340803307fa14ac038848101ba03540558112863b0e5c1d18284855f01fc3d24243888a0e4a024c3330572012415d41798ae202cc1f882fa8253188c3258557024e09cc15b8129063a05e412185d90809055e34586970abe10bc423872d077e13f431f80ca816316a422781568153099c33c4049861602a405886cd00910ab615682af029d0fbe178832b05690aa62d882a8854f0a9c08742338b9e0934367823504660784360829f06ed09062d4844b04820fbc26a80ca892710a436c447787760ef423b82a2890f0b643de44638062154a229c445047a1c0a225c03f07c10cde19b86f08217042c05d44398a2a12ba0bbc11902ed039615d82b50b32039411a443585e619ca210c2b90db601221c0c62d0126096e1ab825b0e71045615086d480bb121402e811482a7054c296432f865e1a7c1c082ba882b0e5c1d1828a82270a840894413888e02043884347870a0d1a1f9c5e507e617a2208c5610a41002e0058638881f03cc0418e1688170fec1de440580c23a3a201c507063a0da21f6cc8b0fae35321bbc34f06ee03221bac5a5007a0bcc31181590b3504c613d85d5046e16ac3ae837502610f9630b81d087bf12340d880fd108d04d62e9842b02690f76221826704c50b6e04182da8713132c1c443db99a633742658cd6878f167465d43c38b3a36621dac4f90d250ec622580ca875f08f400b8e530cf10af625982bc824314741ab812109d90eb6041807b18650eae2b1856909450e9601481e91cb205121cfc33105750e7622387e508110de60b5815a85ff0fe41dd42fb8aca0eec23b8124859f188425882bc8583009413280b6857b0af424f4067877e0ef420f8066857f393c399400b80160b3a15ec00b0d6109be005826e8547002c40d4287801610e212dc00b05f5094e00587d88493002c151422580161bfa081c00b020508860058434839b002c32141cb8016096a0e4c00b096d071e005824882cb002c0b241a98016094a0d1c00b0d850656005868e82b3002c36f415780160b0209ac00b07c904c6005839e8093002c02441258016108207ec00b081d03c6005819481cb002c1da40cb80160ec2064c00b0759031e1f6842507750316214800f091a26341dd40c1885215d2051c511034d028608c85b51c6e125204fc3570c5a0cd416c85f50d3d027617b86b281370244387406f87a61d0c22482690976088c30887b480d303f42f64051811a06dc078404f804e0bfc1c9402f8996151a005c09b001600bc20881c9039601bc0468131013a0494252800d0f1e013c36b804f013e00bc037808d026202740058849001a1dfc0498051083e2ba45a3844501e5013e050804f013e21240e481c700d214240c58b5b0a220cd45b240a1813e00bc037808d02620274005800d0efe014420f84ee809f014403781cb039204941db8849001e013c2c685810181027e017806f011a04c404e800b012a2124006878f039607240928051076e129400784110b0216445b486d7092a2d5c26082bd07bd02764248411023207240e5884f02460b440ac406f80a2071c0e48189030e2124214882680d716bc7314051890e01bc02880a3156621245708131001600bc208804f0b1a160457484dd02321334006877f013a01ac2848554813b2b740e4845315ca068c04e8e090142027c48e40a380a200bc20880a3158621245658119099a03142728ac6818b01445618411099a04640378131001600bc0ab806a8147))) (q (ReplayFast.packedGroup 6 0x172c15686a70d910d9e39082c686471bfc016841b0d0618b41c0835705b212a46c1826505be1cec39b81670e860f4c2e586d104771124157856d097607bc2fd836704760ecc28983228953106c1ab8381066a20b434182d909521a2436744a9805a11241358e1d0e561cec39b84cd0996059c1e9870300fe12ec0f7822f0bf60ecc2f984a88e07338c04e8d888dff106c19a868901ae126a37ec447069511fe26982e308fd1be62ce8d008def16746e346ef8b3a1baa376c3330e751bae03983fd0aae369a370c33306111b7e2ce8bf48db3167467d417f813a05fc71746778cee0c2236bc0d7188e169c5f5424387ce090a36ac7710efe13a2368ce3b1b6d1b3e2ce8dbc8d9b16746c346cb8b3a36e212dc62d04b51b262ce8ca88d8f167465046c5894a02b20c1c025030511de1fd84768d8704643fe41838892060c184441b8852106a27cc07f09f10b060488df282271124220811305811b0600781788683099c1a0880086131cec3a283088d670b8c269851e8d6310fc28484da8d571c6c6e344978e163712225c76f1c5a112a063c0c7092d1a762ce8d8c8a9f080c20b417f85ee05fa225c6450a9e112a058c5a301611a6e04b82248d2f024411246878e8a07940e98e2081fb1b84215868701fa1c7a34ac59d1b5913562ce8cae8933080c26a84988d2716746e246918b3a369a347c08f04fe1b12345c26b073919de6ff87a28aa70f4c3d6876b042115361358260845b099c2218083005a08b229ec4bf0aa509b610184e2845b376c15f876b03a615320fbc62905ea01ac107834f05760cac116826d03ee14f230ec61d0ced1a06292821e8cfb020422280270ce1149613d827d08d6038c36385248cf3097c1ce46778cf60492338c4bf0aae0efc1f3841f0f1519be2218773094a0f12335c04104351636273858c8ccf133c35b4479803a11e21c8c5110721198608c87928827046428884128cbf0b2415a465d804611e232dc23904be1472073c4c101cd131621f83e70989195601587ea88f705ec23d852a8ca7107c328c5b3077d193e221863b0eee1e8a326c03b02f1192e1fe84628c8f099c08346438052046405587611bba074c0f2433b81060cec0ed4341863e0d0231dc267088617e21acc0830b96099c22185f90e821ddc1e88e2101e6102418f8239083e142475b832f0c360d6231cc7770bf30a5c2fc45c38102120a18dc3bd08b2170c25c831a8c6f107c29546278886391c0f244e3847a13ba25bc3f10aad06060c08e2509c60c6a253c44302e508662e1821908b1094e357825287eb11ac36580e286c7188c0a542958c4607b20f4c02d04ce110c0f482950e6d0c4620f831086270094305427d81c60fd4235420d83521a820eec5af04fa1bdc393809d041a0c4a092c5af0cce19ac0ee83630dee12dc25381248c331e7c3b64609886e0ee210dc62904350c4611c8354858f170c18885c084e70b1c13945e9811e08ca2efc4bf02d20efc2ef87b685af171c2a782d68b130e8474a4195859a0652105c20b05b906563f081950e5d131622c83e50ce213122a8c43f0ea9150620f83e7106514ee25285c6883b08f420e451f805a393c71143f58ad60fd227cc2691001120e28883f1077602b423dc41f094a101c74481da889f009c3ad4417847a141a1e8c083044d0f3e241884686bb17341e881b106ba17a21b2c5cd0a810d761ae853a8117022c1ef433d8b2e166430442718d5e0c5a129c26704e1031e28487c6818317340608429018e094c20b83cf108d0376012808104ca0b6c16f882f045e0cf439d83651bfe1e8c2a881ad01ba1cc2216c4cd08f5109e2cb84199ca21b9c18443f58cc21b221a7c2bb069e0ada138c2e304e216d218bc2e30a3e09c6328865a84b3084c0644103889e174c2d1846b07ca185c27c8103068e162434882590bca003c213842d0c4e0fd40654103889e0f9408183170cbe1a8a081c5a3089e0f9430b84f90ba6003c13884190d46040c32e845889f3113c2e985650ac20c5c0078270883b099c6f280a886d30fc420e415f86d2100c27c815e896b1dac3c48154864b132c25a426d84da0c94064460b81021b8a094c2d102510c263a3830905bd171608c81ae8ab30b2437e4441804e112422082ae89ef11140b944dd8966019a077c0ef056d0c4e1898376816b02d431b44818ab206b2186c059061e3a320f5c30d03d504462408110841f16642ca82eb041e19f433581dd0b8a129e27b84dc86ab17241aa41f3810e129a05cc0b9017608e40f94263888e09a4131453d86560ba406443598c5a0aec34e82b906b20c2c06444118dd2061c0c7853d08211816010802d177d17d621586d88bdf17bc0f745ad8bea00a42d645f58bea318c00f8ba08beb0094011801b176916b6011801d17490a7e2d6804104371cf417a80ef81de0aea0f5c29f03d6086a1c1c39b07050ebe03d83ae8bdb00943d9457d80fe194a1cec081073901462be80508bc304ac40645b38b921f6a12cc59704b1164608c878c8b1b04643b2458b8c5219ba2c4c5d71d010cbe316832e8a0b01f42824129897e04a2098c3510261161e19687e28ae7009432743b58b3e0ed228fc0290a3d12a62ad84a88adb01fc2b9437980620de228ec083044511662cf869283f316940fc441d88b21472140c5ab05010e1e2b7838684b3174c20e41dd8cd6) (q (ReplayFast.packedGroup 6 0x89e13484e901ea07ba050c6d71a6a094c050807700fe37b463d40a19a6a089c66384cd00e2344c133817b094a028469c86290306037c63d42279a6a01c4689802d04ce0ff4231820103ca1cec39b876f0e86089c18f809d1a7210ac2758c7a84a71b5c5e28309198e046426684b500ee01fc03d8c7b184637ac01c8d1304ce06741d28d3b04a634e431485590b0e0ba21d2c35706720b640d283a485d31b5c69d82531a720ba4273425584aa0e5a25accc700421d4c6898267083a12d4009873f0e86308c63d8e21044e03666f58239063e13d406c81f28ea7008420e801318461cfc3528c7a8e7f00842248269008e0f3474380d086131b5c5e2873f0ea5012e224826700421064184877102ce0f2402581ee8ea70f0436b8d1304ce13ac63d811d0202112416d8c7b178a0444611473f804200f40ee8d39099600440ee8d39011a13c463d8d3b0e7b112413483428e73020403e8c7708aa307a398c0210a811cbe22184ba8e4f009c0168c748a8312cc1df85410779146e009851a890b0b6c63e8bc7184a044607a880f022212141dd47238a56107c117472180fa307a38fc4cd0cdd1c7613480f501a213a673e8e4b0ed61ddc27444bb810612ea38dc3330e8a0aba25dc4bb081d0f1622183230996129c1e28ccf094a13ac3b9802719051c5e01c8208864713341914711978a129c5e546658852199216bc4cb05ad1c3e21485328e13025471747038c52173409b46ff85923a5236bc09504491b461f3883084a7134c12946c7805a112413583428a9b00840158bb28a0711242a64461805a1e02215c449089d019604a842b033a019428184608d6306c4358848c8d87027417b831f02250d06009807b06811aae04980e88d4f020c173844704d21f4415746958e120342343c51107391a0e040807d18210be6064827705f119b6041807d185d0eb61d68d4a868f11ac1a383e48cd70fcc29485e68cb718bc385465597ba005468e46438c86005400b8b908c872e8c0098c088c632ed40098c188be7184c2f181808bcb2f740098c3a8b6330b40098bcc8ae7185c0c0443d81020094223843c85430a84087413d80fa302202ec25500b904e617385730eee04e43d8412f827204bc09e88588aeb01f4040808318190b5616a81e08ad3185c2e483550bca095c1834535834605e2206c62308190ca608c83288a5b16c4335431b8aae0c6a1aec42906c90bb6214835c841f0bb41074399823219521c1c399070506062d18180884b10941df421b8b5e086a186c14d06190ba631482e88a4f167466d451f873e14d41be83608a27107c309449784d20e72243c44708a1101641e86310ad90f565e3801318490d6616c80dc86470f14252875e85a70b4c20242bf87ce0f5211dc1bf0dc63774343414f870204840a7422d84ce110c15f414f829e106c1918359011a37cc326862d0a7a167411d8db9092e340411685cb09a61aaa1acc53d0d390c8e0a7841b06b2000c00b8015064600540468ded06ae20b429e82d90b3a075c5ff8267103d0c8e0468011003237cc3268ded1726121c5ef8bb70c060c8c266856886b3053c0468011003237cc3268ded08360d64289441d8232133416b435986ae20b429e82d906b2020c2ce841d0406079c39d8ddd1bfe1b8c0558d0719e208b4221848f0f4510765ff864317790d661ab82d90a7a0cd41ac820303ce1cec2ce876f1b4233ec6de8527083a0f9c2378c5486b32fac5dd8bf3083a04642668267172e0d641d2451386ae20b429e82d90d9a16746be8be51b2633a41018443099a147a273c1cb072e0322263c44304ce07121a6c08d0a3206dc0c44341869a0d0225dc4e70cd908be01684c71066181c3bb83e70982377411740a9847a380405444a988d6196c1aa4487987e37bc5f0425b811e096a216c4cd09c90b6e043843b08de0a660ce83f908c108ee0908da6845f118c243829882a710ec309414f845e106c0a78015002e08ec216835705b20cd44168153002e0004609826705b510b619a835702a6303a11dc381174e08ec6064359834a07ca191c82d07022f8c620823b8a5605ec30184330a320a8a0a7c41b045e08ec0a7823b06ae0b64132800105b7075c16d414f8b96048419a8357070218b471d8137029e1a742768381066a0d5c0a780d70b960c2c0f18515097604ac21682fd0a120cba11dc015002e000411d41538c060a440f9851902a508ee1c0832304ca0d5c16c86830dae375439d873702ce1d0c1e9823b105a0d621c6c5190a590d665f985a718a50c8e61f85a717c101b6100806c8623111404086170b3e09941c687410eee088c18880f28627074c111422f8c5a1c2c191822f06ae048419a814f062613541c08357066a053c11784a90a2616841ac85748a270f1c1c084a9099616741168cb48953167464b431386ae0cd40a78323045e035c363422f8c5a1c2c341862d06ae0b64254822f02420cd41c0814f0a261a72117c44501020094132830901ba0714117813b0625144e2e58445010200941ab82d90d061b0c06e871b09770e041ab8335029e111416c84bb09960f0a25dc51f0e5608041018ce70c962f8a0a7c5cb0c5a1a9c0b4814e89530e042768357024220b406b85cb0e36172c16c862d0d060ab435386910a2a0c24189811901ba111c34a43238242106c191862d09da0d5c32c85cb0e36) (ReplayFast.packedGroup 6 0x34f401881851a6e03dc6658119099a014c63f8445010206bc04f40538062096c0478ded1a8a2f24029838f1a85014e26681190d6e1e1c38a802b006205cc21f80f91a2e0b8c02940f9807209e41f581f1034a1da207bcd370062079c63f80f901ee350a07cc03109ee027e1c08d448097012c1c08030809700c402581851a6a027c66480f918fa050468a84df1a7e18a41cf82d90dda38720a0c03101260f0407c811d013e00c41298cc91a6a110c6a083c11a7e138426986af14be0cc420840f9813e332469a8d41088600c40708d1501f20e3c69f40f989a60b8c30c8150813f34d46a0803109d631f40ec8d15013e34fc07bc62905ee0e7a04fc5030d161eb428481670692069421e404b80620e3c04f818500960464015803102fe03dc22184af09b63474284847f034a0d2207bc119099a34ec68982e30e0e112c3e0409f8062094c0258185006203841e0812b09c205fc08c84cd0062050408e8183028634ec28486af06920e1c52f404b80960e3c018404b847e061401880f7012638bc025860503ce060c05e809f1a72351c68d8c81185601f4288826b01ea1a54173409f8306132c04f86f301f21dac69d8d1d185a39f403e817c81f3132c25380f8847f0614018823f04a716bc389423f83b203da0d8c1b10aa2123206ac0d505d6169417c41e9894a17da0a0c02b095e1c7c0408c82822b004c61140bd887611bc1288141022a02f20f3c1750061071603c851a830b1a6c01841838886112463d417f9a8e12bc69c414580e22f1a0a1c389013d044e2fb8111894a019a07cc6c71a2503de6648ccd199e129c663409f813e31ea06ec02b09a60d0a050c7cf01a5017e11f8394809b009c224830480972f1c3888bcc806717343344031857a00c469e8d250dae34dc0258d3d0106037c63f84450066332c26685c51a8a0d5c16c80711a2e09940e2403398fe00cc68b808318fe0994013844509d2034c0d2812b02fe05ac6a182d902e60372019c4f103ba00ca025c0311792349436b8d370106012c6658119099a013468b80a10026309c0518d4506ae180c16c850900a6017a051c4cd023214442c680a28143133408c802101561bd4029878f05b21adc1ab8d44809b332c2668083009a004c613819d0e2e021c63f84450b8a35141ab8603071a0ce2026c4cd02320084041800d0f1e1adc0e08d448097012c22a82da809700c436b8d370096345c5e48d250782309c275811d18fe040422282650221012e16584f103ba31fc019cd4509ee350a018c0310142013436b80311a42110c1e080df023a31dc01380331a1e0404135804b1a4e03dc66184af099a34a4286872a81ef38bc3a6809d030a34a428889f0809b00c402680a1857a348a026c0311782008436b8d21088600cc68780a1198612bc08c84cd079a34a43b687710e3239441ab833505b2079c0a28143034a01340f9872102ed028601886d71a421ce45e080210066343c22184eb18ee09ac0258d270e9a168469485f90a223902025c4430996129c0e2850d1a5100ce2218033198612bc08c84cd079a34a43b6871906ae0cd41f182d91a4e051418484db034a01dc3e6403383ba349c25384f11a5100c615e80a10dae012c08980df18fa00cc68a803119920d6469f86290dc100c606f8c7d04d2009c58e8b210106110c01884f3184a13a417480d101ee03e40c186c31a7d060e134844308a20e7436381e90642142c287828e8067037c63e8269004e020c019821b1a7e060c013844309e213a46a080d3068606942608206822701c4041811308c2037c21582530c520f14199808307490f162308cc102320f12199c6e118c10afe3a187790d4d044e041803109d61c9c08982bf0e46346a15fc083099618dc303411385ee02743a6831f08d20f7408985111905094e666811904a5027e2538c828097028422186d70096027c68a8267066633241ac8d3f0c52168431d87410eee0f44079831f083e0aec1dd82d9057d0d6626982e3098d0cce0508d1504ce110c36b83c109d60474080848485d304ac6a084eb06ae0d6463e409f978e008404f8182838316940e0418387821c5c08e8c7d030618a417a82bb063e1c6a113c3330e89060e1348cc90106110c1e08d3f09c2134c4f7860707d20d0c220841f0c22350418f8eb70c5a3aec210409f807a2f1c14882cb184a0084221822718f9012e05082e90096181404f818309ce0464660848f1999139e0c1808304a60f1438f848f8b42193c0e08790878b1c7c66042538e3e33320c1c0830886132c25383090de637ec08c876d0a120f1204fcbb3177e12bc26684c70a1a2f32025c605088613ac04f82530c5202743a6831f009612ec23483dd0a22123c0c18c8288d331d425a8d1c809711a41ee85111906012c5e6446998ea12d432a4253888618140418d1b1796320413384e901a203d416d8c2a813f181404184cb1bb637ec3b6850908d2027c2658ddb0ed61de43a18e7d094e094c6418463810e1a9a174c0a105d2153404187170856118c31483e305ea0aec18f83a518c2333c25ac51104c5118e0418443199a2f2c640873f02ed10ae04184430996129c6ed8dfb0eda142419183c588d2333c04fc5cb013d0e9608c871e8613132c33742e98596077401e844309e20a441298bcb190230ac010822684a7020c22184a7078a320c5e68c2d0012)))) (q (q (ReplayFast.packedGroup 6 0x1552092cd951b12112404081770b3a33ac1ba8d9881b7036c09281c10b3a04c40418159196a32e41ba8511073231b20acc443094e05dc65e837518e504c60948ca8824b325464984a70382326a06dc4cb024a07042ce81310232056422284f7064a1dac73e83d301b634241ba8dca82b305640af8dbd06ea33e20afc0270e7905666e1837519fd04c603f802705ad04960e0859d0252043e6c384f71b35036e03f802704d21d8c06880d30bf60ecc2ad837301b606b2027c4290b9a013c1dd40e5809a00cc1e085a50f2e1734214866905da003c1dd83bf06ba16ec30d81fd03f60bbc14540d58d6201dc16b404d80660f040fb804d0a5e1a02026c0330b4a1b4c020804d01aa32fc65b8cab095e31c401e82f303e207f4198809301c903562d2859d021e0204222817701260d8c12780d51a15043e1b18dc0809b00cc02085a50da601342ce8363195232f42538cb4809b00cc26580410b4a1b4c013859d009a046404985cf06c6093c1b083cf01aa097c68383431a19013626585a509ca02f41b18c55009a36f2020c5a50da60f0423440338066127c03882f900e20b6a019c041093e00cc2d5859d052a328207ec1190ccd01ae04b8236806700cc31482f507c61674092867b194100ce64f8ca3038201ac648803318ce16741ba8ca0806732940198c9d0106144423c8071175100ce04a85a500660bb2035c59d051e3282020c10f008201ac2d582950d2101ae087806b0c5220da035c041021e07042d5807101fa00f4179837505d601ac0fe80ef02be08042ce8bef08b20f9c148801b1afa01fc6268333047a03d420f84aa81fb01c42d5859d056603f4007823704a608fc098829519e104c608c86610f1e0a546d086671b6503f62d5859d056601c42f8813101fa08fc03f81591b4236cc2308cf085670a546da40fd8ba603f422842a98c7e158c290427b86b609741d086fe847f08fc6c042378b5609ec2ea821f06a208dc19582b303f2108211fcd7f1aee33845ef8081047d0a5e2d58253852a0bb2035c03d05e61d72020c10f0082094c314806b05ea19cc15485ff0c02374c2de865684b70d9c1fa425382c6043a0b3c3270cbd058e02085ab07e216dc05983b507c210d41ba85fd0301043e0e0849f021e094c0b18dab1b4a36746bc807117da006c0b38da905ea18743484167880a20f411e87ad0f5e059c6244163893e0704129810f04b618a40ee82f508c61d2410d8019052e0aec6bd8cef063e046416d816318950a5e00c82bb063e0a5c288841304c6338214bcd7719da046427c425b893e0704129810f04b6167414b8daf1b3e36b4040851106ea1974677429788fe144420982e70eee0a5c24283751afa20f46d9448599e6125c670447f8252368212dc46306ea096a129c49f0b4a094c2ce83631b4d094e087849f0382094c2d2859d08fe0d8c6d6447f8b4a0e1410e85a5075e14442098465007a0bcc1ba81ff0cf236ca232c36319e10ebe6d087b90cd10e161b18db4821f1c0c2d2849f021e16740198da6821f127c0e0847f0b4a1674232810f006636b2087c5a5090a01c41d7848d007a0bcc1ba87dd03fe204c6d98bef189a1054145810f04ba1abc11e80f5070a202a246c03319e10ebe2428269004604641d7808b00663132242c3ff0f7219a46be446588ca0dd46da447f8b4a127c0e08469812e176c33482ec88c736046d88da319ea01fc134802302321984055860b075e1dfc725874508c63142232cd811b6233d4134802302320ebc0458c5082cf059c6ff86e708c51186288865c88a320dc227c4290665112e20f83338b920ccc1c6443d84be0e321eec02707b9044e222811283d311140f4438d8b560e32088c445004e132c0888772809f0efc1f384a5009d0afe73e82be818f01fc0408d82809f009c006804f0f1e031a17bc015002e0014001800105ee2e6c1848b9e885b02541ef43eb88761942098c09302610d7e3b887c307d50d5630b85c906aa179c2a2852906be1622215c1190859109626685c4878b08f41e244218ea203221f9c5090731013603c804c87d7009c265844f098a0f2a1f4c079187d0f76040844507210f3e22484451b790f3604a82ec878b009c22482690bde15b21d2c08b0c850e7604582f6872b11240a0438d84fa07fa1c4c78f0efe064a169c5d301f90a2625f855703320b4c3ac419383b60a24203416985da05a404b85a50b3614940c9848d08ca10941fc83cf0c7a16fa176c2ed032612341e7861708c90d6604187aa8667185c1f94321817a0bfa120c3b10481028600d808108e639f42c984470a12028208ac1151789058e00b816284c3110c13043058366061a17fc017002a2e5a17cc017002a2e5217bc017002a2e62174c0311a3d0b865ff82e11a0d0b9603d853a85c300541cc42cb80561c7a147c5a506c509e621d846f0da20efa13bc07b04e700ac20e425b8b3a36d20b1c07b1ca6058a11fc51108f1079e2f085c4838b00c469641858a221902028c55f00a1060e2ce8d9282cb16746e1416380f60b820acc5a50cd2056417782e502ca09ca079c5950b2e147a072c27701c90316130816301e5030606280c082ff09a4343417d8bae18b474d41438cee18a469841418036071209ec03f018103e62af8520818303042b840f7857a00c204fc43305fd014e040813c809718646ed40318096) (q (ReplayFast.packedGroup 6 0x22e41680f680e301fc0408d2080cf308c08a874a80ab022421d830304a20efc05f85eb0a860d4c183404181ee1c34020404d8c52147a020c00301ee0af402680f700660102023c2a30816032a020c04701ee010469c83111a4d010607b85c9008e0af402a825b0c2e0fac1af80410dce019c690826504461d1c11c831f0a8a0ad2033c0f7062213dc694405581ee34d41888d22808f03dc15e8003008e013668e8d151a3613dc0198d12808f03dc01982bd008e34d469c80f70baa009c18d83eb07ce0ff46118645022a01e46f380ab198e01261988361049e065c137404781ee019c01ec31b076e16ca019c4290ca100c632c80f6800700c400082bd000614b463c804d01ed00c600082bd000614b401e803103ee0ba2018c2bd000618a417a852d000200f401882bb063e04145e181dd198a008c01981191a5e09a415784f90e82011c0098e4b03de308422380651a5500f615e80030a5a0132019c629053e34b2001c033000200f463e804918f614bc641808b18f202dc63b80830146000c630403d806616ac000808b018e34b469f8027009234d4222852f016e0154664803d05e603bc0ff825f052205146128d2301ea07bc725877708960d2a02ac0011a6a02dc6918071000234b42698547083e111404080e5178e05443b58e7d0ece0c043b88027184a0f5407a8793019e04b43068054818f022c01985ab0002031c6988027016e349c03f80dd1a7211142978d470a221e8c3bb8e4b03ce333401e82f3052207fc615825f01a2034c07a81a502d62f2a063c08b0066000405b852f009203cc063812b021a0a4414483ea821b04640888d2100fe01c408a827281e701c4000852f016e347c6998d2b00fe144407980c78006031a079cbc30bc2046432e81a70026107c61080e58776021c14c40dd8a5e025414b40498066022c02440c7998a333c27b8cc68117058c019c001006603dc24f8c7880d71ddc72581ee808301fc3ba4033800203dc24f8d2d1a6234bc2168d2b023a00cc0ec84f11a3e05fc6994033888e02046988d2d09c233142918119035e34cc31683570702347c13489ef03ea3a9a000c2bd000100be08684f4800700f4179828105d60562000c033005e01c400a8003000201045d6806b17e2111433887a880d70e74020c0150006000402083a5175601ac5d785ab052a15fa035c4430ce215fa020c3c10082013402081dd0c5216bc00a8005000601ac1f1814b0116075c36a81130dce30042b68be88117005417f8bf31776127425284b080d71c0c020c015002e001400180410b5601ac297829501162fdc6038b9f03d21272045c1110dbd01ae02083c1009301ac0724041802a00140018001038201040458049018e2fdc0898c06818f132c0888bf302be2fe2045c0bd05ee0c82020c015002e0104063808b07be01bc5cd40c7802a005c0458b9280932f8c5f3830917c100be0388033009200bc1e0804c805f00cc01780490a5e16ac14a84d5016e0f0407285ab052a031c34e85ab052a20dc2ce8d011b720fac01e844518ae0e34199823d00b7097c02d40c7878202dc07285ab052a1bdc14a84d30b3a36e43298546816f14bc1b88680809300bc019804901e602dc09484d4816f07041e080c705ea037405b861d0d2502de17a81dd0c52009c05b8cf704360aec007831f057e0abc3b582110e8902de1348449004e0aec18f80b681bb0bd41e0859d0c3a3632063c0c7038204c406e859d0252371206ec0dd026e2ff4681803d0522316409dc0f5078904de06e82690b3a04dc1ba8cf71a0a154c13041379b9234046dc8405007a08f41488c5681bb09a406e859d0252371a06ec449004e03746dd8671024904c62ce81291b1903ce01985cd02fa0f042d28669079902de27c8441027602da024c02f00660f042e7845d009203cc6568ca71962110c1c08cb303b20d84635825f01b903ce1e080490b9e11740e080f303b20d841b1825f0df204962ce8dc91b8a371c1e780dc8093173c04b804902d100be038802e820f31b42538c7281b7132c0af402f80660f0406d802f009b18a417a8137041e07e440b82bb069e0ddc064874f06f61f9c6e985bd0b720bec1eb402f8066013406d81250b5600bc053829502620f1c2d58295106e18b4364859d197a05cc288843f07320f941a38c6f0dd2159c10340a78b3a0a5464b402f8066013406d81250b56059c41b82950c5a00bc1f58555088a10ac2ce8e651b9a342c11e8511007a10f4083402f906e18b42d5829507d616741af84750cc2029c329802e814f01fc5fa8c55047a03d40538cfb083e00f41994167824a16ac41b82950c5a043e1e1859d021d05662f88167019104961e080e58ba616ac71982d31d360a5c007844e81b7013401983c101b6077417a870301ca049410d801903821874098859d083a31ba098c2db06b104960ee8c951926319425783e319350396314870305ea07741e082bb063e039403f81c10c3a16741398d0d19f612d468340e585ea0f040ee83e30c3a03942ce8ce91b3612bc6c340e59b0a339c6cb811907b9036e026803301ca036c0928c99196e32ac221808302ee31c42ce8375197504961e0811d024a01fc2d28131088a16740bb8159007a0bcc1ba829103e207f44098c0318ba1054153823d01ea097440241598252342a098c07f1b7e11240bb8cfd06ea) (ReplayFast.packedGroup 6 0x2f7c2888029023201f4009847304961de47148192817b044c21887d300a601a4035842f059a034416e81e10402045c11c81a9065a0ad416c837f06fa09f405e86fb0e761cdc3b78e2d0e8603f407c80ad020e3884656410782aa31a40838c7081f30d1407c80ec81fb045404180fd1c42369208acced188e367c01484ee81fb020c7108cef1b6203f46d7411380a60b3405881e1056a0bc40d4410d8a22375a082c0830145034616680d081e715d41f48c9281e3144470440ef8b4615cc30b83b10d760742072c3f10aae184c21782cd030203662f181e0818f00fc2d4857704821b7435f4035800a1a5c05a80c7000a01040ba812900aa028407b8d2b198a308401481c500fa046401a804d00262f0a063c005008202d469980f7014309fc035846b01c6116c396847701e1010600286970252031c002864d01ca03a405080f7038a0ba41338d2b198a020c1948029023234c402680410c522f0c37383410a3a0f4406c8c2081d301ac1f5870d06360fe41fe83fb06aa09ec065827508b611aa072c4eb0009037601b806b0b92167c386870b0c2e0c6c1fc83fd07f6032c2b2845b03760cf40b081eb058d031e002864d1a8234a46998d3b01ee1c2c1f58629010600143268d3301ee0c6c1fe85b104e6031a069c01304ed03461d182b8819f01f462d40cd80fa13f2058c2cd065a02c2063c4eb199d02d6326800480eb14ac38280b500e902fe10b864a817b07840ef82390402141a05bc66d075902c60298248815b01fc1ac40a181ee34ba045c0311a29014e10a82c28003073c00040318e2e000a002c00500620af463e4031800a014c63c808b0061014e06b80318142014c05b80308143001463c84b700a7001401880530d3631ea029c00500a631e4641806b01ee00c4002837119020c6c0b983f907f610fc06583e50ac215bc1a44053800a320c01880a100aa014a050c005092a120c08c8c60806300140508031011631e2050c0a1000a14cc056842918f502b6050855707ce14cc20f80051906000c0188c790e4e31dc2888e090eee379c1e585df19010286002803118f203dc050803318f502860028c83006231e407b80030e1a172464083eb0c2e05cc21f806788d611b418e87250cd500c606b800518ee00c40608c7a806300146418031092a3182018c08300bd001615e8031000a34b406b82bd000a00c46968067018234d2033c129057a00140188d2d00ce01cc5e3406780ce0af400280ad008a01541ea4067815a001415e80311a5a024c0338171178d019e0228005057a019c69e84470006345413580ad006234b46a08093066203a40508cc9027214241a484d1031a163c61281910342067c07a83f7060e08e434282a10461019e00282bd0062019c69640ad800a0af40188d2d00e62f1c15e8005006234b40018d151a4609940408025015a34f4223805d0c26309420f80f50d2a1bf2056c2bd000a00c469680898252019a002c0050062000c68880d7000600140188d11011202b40588d12815b000c00280311a22022468e85c302321aac6604089800a000c0188d110112030468940898062000c0028d111a3a343c03f84830232125466040058062022400280ab081a347a055c3310d11022625b800480e3130c043819d024605c41878e94800b00141c0807080bb0a44237843b033a021c05d805d053501c60188005083601c46958d1f04ca18b40448d2f088e19dc20c85090b961ebc2fd83350d690226416800480e3035c002404d8a2211ea01ac00d0081001601a8005009a01c4694826507e2019c039846f1a8a2f346168447092a050408c8cce80e300d4002804d00e2022403982da811314442e1811900e6009424a8ccb182e330c5d9826501ea111c02b407180ce0012035c437097a0efa02bc06b0f4501360028035009a015c6a2826b088e01c40398bcd02820154616407182321aac667404d806a001402b804c80bf046424140558b9e0152026c5110b9e170c08c809301d2332c026868b1999015e00283710ae5001601a80311a6614440448d1f000a34bc22384970285001638683eb1a6614445888b15010200946108071000a046418d83e707fa2f0c02b877f0ca6101a02bc0f504ca0094233836f1ca21b9c02b81ef019a0b7c2a48293040a0dac02f8480811300c401a8d330a220224697868b071e34c2044c031006a34cc04080250baa01542ea837100e204640248cc480e33084020800d00262f0c1fe831a808314441c44035806200d42168d2b02a634841328071004a308c0338d3700e612540568bc5022a331c25280f5015604642e38e4b0bda04fc066403580621a6c69580bf008202240088035017902fe08c86ab198d010634d80311a56087405f8d3704d61eec2d184950082398c663873b0b6a34e205fc69b006234ac033c70d0ae50106033803506d900c615e8041006203dc33e80bf1a6900c6020853d006201040018d1d018e111404084f70a22346c204877b08021a24168831f0d1a1922063c031008203dc0018d13017f174c2cf86688063010405f8031018e188c05b80d1088a13dc28886771a4d031e06380d10102111406780f681a3103469440cf8a2210243bb867b1bce090c22c40c78e0203da018c61f006102fe02080bf018e103469040c781ee167c02085d30cd102fe02080b781ee188c10f40418082))) (q (ReplayFast.packedGroup 6 0x1e603c804e810b0a1c0f9856309a1015e3608057044a335202bc057010a152c66f408581e633443268c6300fe0fc42518cd70776021420f81850f1102162518cd70a22015c1f883bd0776129429f849109820214058405780e619342d68c6301e633445da83f10946335c66c844704d2035c66f851100ae03d42378c1881e7071c0948527198103c603f80811a9503be6b187a11ae9008e04080231c2e1bf2074c3f10b4619a40e483b90c12177433f80ca805f00bc162816f024500be2ac819d0b0e03240e5802e81cb167400240dd81060e4400686e3087e1dfc3a284a9083e0e2a056c0830159033e310821e818f0cc41cf86db099102f619880930319023e2e4808e815b01ec62340a9888e0502053c69f070e062a050c6e9055603b2047c6170d41018e236805300c611aa028c28d011a00dc0d98305034214842ae837900a1018e0d482130509011e0718053050609d40d482d4803f007c0a78063000a01ac2188047066a06dc28c8344810b12e435f406d80d6031a031c025003d00d60428433021500b60358431008e1ae422d83e4805306a412c40258c5a034200fc2bd003e071c012869b003d00960948025005a00a401a801f0d96018c07d86cf0db21674654817b00e612942588da080c71b3c36c8063011e37f40b2859d17ea36842e78203099a11741388dc080c704642ce8bf51952015424c807918a90096012802d005200d400f806301f616746e28d01195e173c375826b08ba0492031c029004a00b401a801f0f4e16746e28bfb1a02173c101845d1b8e1abc18b84d301260cc46d385f3046900960168029006a007c03180fb0b3a00940368073015a029a036ccb500da341a012c59d197a01cc01280a080db02040794063805a00a401a801f00c6023c6fe801100321674050806d0152029a056c59d015312bc194838f1b65029e2ce8cf10b9e129c22e8d0a80db16740368055019d02866e58d0d1b6a015408c871f00fa317a031c02d005200d400f859d00c6028465a8c6f0b9e0ca422e8cba814314442ce808100da0b9c3bf8e510336080c0ea8413177901b62888d0705c2017c6d640639b9632f46028d0d00aa09ac22381190282317a016c01f0b9e007c0358431008e024c198824f036a065c11a818f030e091c2ae80c90f060fbc08d815c8053007c10f8623006a00a401686ca809311ac2b580e2805b01b40318049005a0f04014801f03c602841f580e906aa1944021868307ce107c008878b04561f12033c431008d018e00f8175009200a401a80e907ce194420f806309a90126014801f006a0dc42b986908053007c01a8049078200a40f1806700db0ff407440678baa0db41b0827f0085012601483710b3e08742ce80490ae60eba024c59d06e2167c05083eb01d215cc65083fd05f20e142328db301021182014c5d50091007e00f80e5005101061138504803f1b5c094801f00821a74020801f00da029c0948067086201ac02386cd0306110c2ce8d9b1886144425384af00fa366467484090b42027426b858b0ef60c7c35681aa814f04a42cf870d01ba1a7408780a680db04a400f80410d3a01043668067008216746cd8d7d1886125403e805f19d1019e020846f07e2145434e849d094a11bc1f387850b3a33a422a805c803f02a4020801f00ce04a4036859d1b72315c6e2823d09122084101841f0a562fea036c0bd0a5605ec20f84a501be16741e081e30202047405680ef04ce03c46548c55089212c411e8417139201b467d40f184ce1674016822f0886070c19181d3020d03be65a8c5b08a636f205ec59d005a03f405e80ef17ea2e745ff84430a2208f432340ef805a080c275810701a6133462d822d18a902f62ce80bd17ea2ec45ff810d0886099436a84270c7102f62ce802d040602f424481e5182a1bb462a40bd996a153c62d40a988de0f9c2d38041003e019c0168129015216746dc8bfb1b8a080c31340a9893a129423783e70b4e00b409487850b3a017422a8bbd1a0e343467d8203021a3a140f24067805a10c403580470252078c1f580dd01d202b41f38067087e15ac1e480e30ed61dc412f87431ca20c4c39940678c2e1724033401f808202a43778129008202f400f81290c9a16745fd8caf0a9e315a05ec46f07e21a42054c129008203e405e83fd0a5601cc20f80e90b3a36846da8c4d1b5a02a407840e98e1a0c6a05ec04101f202f400fc1290b3a2fbc626801f0406138c20b8dad1942037606e80e8817b10c403580470af604a40bc849501de02f400c859d01fa04545fa805f177904561018015020e017c08c823b1b79041e68384e3183503f66e58c0504da317a07cc12908de12742d383f1094a01746f5801908aa126c2ce8bef1b6a33c400a8119067503ce08c804c817b01dc6fe80ac81630ec40994029801600a42148847077e0d942dd82dc80531f4c029811300d202f4014802d016236446728d83085e0b3416e8d8f03c2080435984d305c6012c0d4843f08da362a058c0bd00d2044c3e9802900d610c402380fd187e2f84671801304e603cc0db8053059a0b7405881e1022e0ad407c837d035103f605e806902261f4c014806b0862011c3e9805300d210bc16680d105ba0784100811703520cb40dc82b505b20df437d827d01f21cec72886d50ede38b408340299b02338461e8d791aee) (q (ReplayFast.packedGroup 6 0x110c38e402d803e027a001c02d0006021c017c01f044a027a016c03502460ffc02684ed005e0a440208327005a0cb406483190006007c31180150c52100c034805d0b823814028c59d010900be01680350246067404385590b0e00bc15b404d805a00d4091819d010e18bc3f085590b0e00be18780c8805b00d4091819d010e0ea4016862f0fc217640178e94805b0ea401a819d005a037c22a8e94805b00b4001801f0c460142016c087002200d415c831f056e01c41ff802d07520664091850109da007c001819d010e0c340a68e951bde000407e805901721424026818880b335346aa8d4919a21114212404d806a0132027c129003900d61ff819d010e0b14164804f00b2161c01a80c880b318b41588041052100d61cd804f006a0ffc0ce808700b215ec0b6806104aa06f2030c57b0b060ce44224059806a047c148805900c20ef202cc035023e000c00f82d1002a01a40ce842308aa0392027c035023e0b24162819d010e18bc27d84a10872161c28b80c9019610cc027403585920b140ce80870eb200d431784ad0b0e032402782210756145c0c440358eb212f43ac83ff00b20b24162819d010e0a4425c803501960d340db804103120cb42af80c902120e5c14e80ec80b3000c00f82d100a3005403480e4809f067404380bb054a0a6a026c2b702460c3c0cc8501010e05240178e8c8083067404384d103e6158c29085830a6e14e43ac80bb028e0164211402d833a021c1c08331017a07cc2b185210a6e14e43ac819905360c541648245018e03242cc838306c1000e03486a50005008e2518d4d092a193403983f10d820eec112808919a200045e7841f013e353c08c8013004500762ce8014803703ec7464015802a346406d801b1ab6005468c801d1ada01446a88069186e01ec009802d1aea00cc04f80411ace14441cc8cdb0e1a13ac6b984f70001010600e865b1ad900b600a80251a31006e00d801d1ada01446a88103013e020c35184a31ace120c3168d748037128c6b3801d005a35b200ac01d1ada005400d8d5b0946359c016c11900da336a00dc015003a35b43868d73057a359c41681191aea336c275842d000213dc04f4015803a35b432d801d1ada167c6b3804117b200540288d5103da006c0008493013e01346ad802101ba00b46ba404d803a0da46b6401b80822f6400a801d1ada01446a8807f0036013404f8103009e356a026c01d1ada185c0288d510b0a1dc406e8d750c4a35cc0c0810c8083010400b85a7186d0106020809f0cca00746b68041013e040c6ad8d670d2e055c0008079186d01060208d67003a35b42e480ff01e501060288d51010600746b6804d00ca03ca00ec04119b6007424e846f094a0f9c1f88d5b0f0a042a032c0af1ae900760208cdb00ca039c0288d51186e01ec04e8d19002e106c057809f1ae600740df8de70c2a035c6ad401d805600740874065986e027468c8d7500a2354411e807b002e010466d82bd1ace04642be8001011a037c5ec801d00ca356c0608483013d019608c871f0362027a020c0ef013a34640288d5109d6000413481151ab6019404f8117008230da08bc0011ab6112401380511aa2021c15f876b0b020e4a032c1151ab601446a884eb0002027468c870917b204ec0328c36822b13ac0008d7500a2354425184d91ace35cc0bf813d013d03be0288d5109d60004134809d1a32106c04f805d186e141437386d5092a356a073c1190242359a054c2690151036e3e98bd8813b00940288d5101b6000404e8d670946356c332809f0106037c3988bd8813b039c04f8d7501b600042178d73094e0272073c0db0d2e000206dcd7500a2354407780e71ace046466d83a71ae605fc04f813d01b6356a073cd750cca027c08b84a31ab601446a88263090e110428480e71ae503be0778d67022a199404f4117863e1ca208ac4a31ab6009c0288d5100fe1502077c0c30fa62f6408a842d01dd04560098069186d043e6ad807317b104361928d5a821712cc6b3405180a2356c08586ab19b5042e1c08d7500a2356c2518d670d36027c08c810b0b860002085c051013b19346ad4051857a0e046ba83310d36027c6b3810b19b602746b984f700021154028410b870235d4198869b013e046426684af0d6e35b43c386f106e2379c00083251ae5041e2ce808a81b301fc3268000813f027c15e8d60813f027c24581070252358c0c086130b3a344c16680d8813f04a46b1842f013d041e0948d630216041c5e9410b9ac2355c0948d630b3a344c0e380691a9630cc069811319a9041e2ce87d31a25027e2ce8d12810b03dc6884043849a173c35040018252000402181070109010e0948001092a318c362809f191e03040218c88813f04a40838000810b323c643810d174a02141f3859d000a01a46058013013e10b4644409f80d20af4645879b0b22044c6314085810a318c2ce8113000902161de84a50086211c6444043825604345d2810b00ee1e6c3ce8011013e010c1988084821b01d4072410b857a322c2678119003a171c00a8013000a01a46054107885e0392000c001020e0012000c001003e3232083c01f04163232080c02105ad03e604680f9054a14c207ec07f0f3a352a07dc3150632077a07cc22908fa14c2070c0e1000503ce0bd83fd08b213fc10c403980720732058c0311a1d) (ReplayFast.packedGroup 6 0xf8045009e000c217800080070af40028045003e19340458085000619d42fa805880070af40078001003e0114002864d010a11c468e80390116027c08280508003001c01c80b5000e00e4060800b000e00e430980070072002415e8011007e007c0228dfd083e015c0c0800101ae000a000c2bd004e003c00f804500020364016805f1ad2185c6b283ed088e0312004c0070d8200e2003c01300121f4c0034009801a0af416681e104ae011400f8041002e1b5c016806b1ad2002c00483c10fa6014c089806700520f6c2708cd70af606e400d812f024e012c01e8d64801b007c02280150002044c08c801f008a0154012801709ee003200ac2bd0232007c02284eb011a0b34012805503c2005c12b86d7005e014c01484a7065a3364208804680270af402280050026007c04581190099004e00380df0009001e00782bd008a007c0038015000a03dc0458bbf0046004c04f8c1d08aa01940828048802b0af400f80450032003c00f804500d2009400b811300760414006c6d70059001e007801f008a00c4006801d000e2f6c6b7801504e633740348c39008600aa00ac00f008a01dc041802e800f011401a8015005a001c06a401d857a003c0228bd50efa35940348c350086000434b872f013d003600682bd001e01143be859f0f32007c00585c90066185c029820d013e11b421f84ba801b011400f859f0f32005c005805b17b6008402e8473001a1de43c7801d006d01760078045010601ec01681351871016e022859f0f32002c01a8037806600b200ac01f0782011408082d7002a1b940004035801e007c1e08045010604440808015000100c600782bd003e011407b86050116346c2658023013e020c19f85110091008e07b8493000900665ea801300d9003e01382bd0046003c691801f04163532007c0450046003c061803500ea007c5e7803101e201a46178019002600e4139811319a100c600780c30859003e15e8031006e007c000864d0072009421780031aa6003c2538011012200b201bc023006d00c60118031006f007c0584031857a007c0008d4f06d220b401c80030412003e00f800f006e33440348225016e028c04f4023839e00c400f804e803300640114039825200e4018801f00b900e601c805b003e082c6184039857a00e436b805b015a007c105809f1ab21f4c5e88013085e018c01280030a2211e40898cd280b7007c3e480608073009c00f820b1a91005606f806f003e1a5c01c803117b62f4415e8031013e2efc2ce80150c461c2c5eb84a70082000a01cc2bd00de007c00c86970072027c5e88bcf0106082401b8bb500b604140248bd680df0af400f806f008a2f52037c7d3057a00c4027808a80c7007c6ae401d803a076a02cc019183a00140588bbf010a3444160809b00f6004c1f98cc080ab007c2178cdc80a30014026c4eb198101264168002808b082c018404384d20e5201dc01f0c61009e00f8019804e068c01381cd0031009e0708018803b129431a838a803304a400a801d0032071c083401d803a00ec0e3869b013e01f404c80270782021400280df066e09fc3478bbf002e03e400985110732330201dc01d038e010402a8c1c804f009c021803b00e20122021c179004d00ee29a8027825200540e38058803318bc06882cf002a0064245859d0099006602180450032175407f8051004e165c01d868f04fe018c128833d0142183a031c0510032175407f86f104fe116c35e80e280a3174400c40438032175407f803b019e1a3c00a859d049a03cc5df403b8032009c3158621002a16740218004804f087c00cc019059e005200cc4a300a21a6c04f85e909ba000200bc2bd0007000c68e80170032357a00bc063013e35ac0138017000213ac66f40039ad6000c6af801719be018c04f8027005713ac00040039ad6000c08c849519bd000e0018c3b0076000403c8d55005601cc5ee406380fe0ffc017870f0102000403180971aaa01bc0198d708103018c00b82c119bd018e0608d5e807700ec059844d08ae03a400e405b82320b2a024c633006b030c002402b8a2603aa013c4dd010211140138671000635ac00b8cdf01020f0400a859d1a3a02fc2f2805b0069005e00b82791875005e0248bdd002e1f4c68e401780922f7426681190056005c03c817b05ca3552024c0d300f2355201ac01117ba357c0108069044a08cc61d809f1aaa01246b88443006a000401b8cdf02ee15046b540499aaa027c0348c3b17ba357c04782390092000401b8063019a02243a2843f0f2a1472031ccdf023206546b540499aaa027c6af80c3088a012202dcbdd0032357c0498087011a02546aa8c3b0002027c22280351ae2002c0478239009310c4031845f0af2012402d8568811300840058653081d0066360864d0002128c00881710016006401f8cdf0182000c04f80811ad604645ee8c3b0bca03d423983d90e86071c6aa80a91ae2023c11c8735014a0c7c0c8818d0552061a03fc6651ad501e60e38d1d00e31674055801480db01a461a406580623302021c617008501860348d11087614cc00e405d803a344202cc59d1a21013604584a31a2101060e0862d1d4e13b41ab830b066a172c41680410d5202bc03385190d3e0cbc05383870ace0bf408d815b001e063a020c2ad0cc61a6201ac0210106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24991 : (runProg 6 (evenMask 217) (s24991,get4 s24991 0) p24991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h74 h77 h89 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s24991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z5580,Z989,Z989⟩,⟨Z1873,Z6880,Z1873,Z1873⟩,Z2829⟩,⟨⟨(R u1 Z207 1),Z4951,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1192,Z5862,Z1192,Z1192⟩,⟨(R u112 Z2071 112),Z7093,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3101⟩,⟨⟨Z377,Z5064,Z377,Z377⟩,⟨(R u32 Z1414 32),Z6262,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),Z7380,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3373⟩,⟨⟨(R u77 Z659 77),Z5342,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1605 96),Z6648,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),Z7659,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5684,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1945 u34 34) u54 54),Z6950,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,(R u113 Z2927 113)⟩,⟨⟨Z263,Z4977,Z263,Z263⟩,⟨(R u96 Z1235 96),Z5980,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7142,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3158⟩,⟨⟨(R u74 Z504 74),Z5107,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1475,Z6375,Z1475,Z1475⟩,⟨Z2342,Z7504,Z2342,Z2342⟩,Z3436⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5366,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1648 96),Z6732,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7773,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4913,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1116,Z5742,Z1116,Z1116⟩,⟨Z1978,Z6978,Z1978,Z1978⟩,Z2985⟩,⟨⟨(R Z299 u66 66),Z5002,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1333 u10 10),Z6056,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2189,Z7307,Z2189,Z2189⟩,Z3262⟩,⟨⟨Z534,Z5197,Z534,Z534⟩,⟨(R u32 Z1523 32),Z6460,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),Z7551,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z6794,Z1765,Z1765⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7815,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3856⟩⟩,⟨⟨⟨Z176,Z4935,Z176,Z176⟩,⟨Z1149,Z5828,Z1149,Z1149⟩,⟨Z2026,Z7054,Z2026,Z2026⟩,Z3038⟩,⟨⟨Z343,Z5031,Z343,Z343⟩,⟨Z1379,Z6134,Z1379,Z1379⟩,⟨Z2239,Z7334,Z2239,Z2239⟩,Z3325⟩,⟨⟨(R Z564 u73 73),Z5277,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1572,Z6592,Z1572,Z1572⟩,⟨(R u112 Z2430 112),Z7605,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3617⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5526,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1814 u97 97),Z6821,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u118 Z2770 118),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1017,Z5597,Z1017,Z1017⟩,⟨(R (R Z1897 u33 33) u53 53),Z6887,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2836⟩,⟨⟨(R u65 Z226 65),Z4958,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,Z5871,Z1197,Z1197⟩,⟨Z2079,Z7099,Z2079,Z2079⟩,Z3115⟩,⟨⟨Z382,Z5074,Z382,Z382⟩,⟨(R u32 Z1432 32),Z6284,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,Z7394,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5347,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1627 32),Z6700,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2481 112),Z7665,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1070,Z5694,Z1070,Z1070⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6956,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z276,Z4983,Z276,Z276⟩,⟨(R u96 Z1245 96),Z5998,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2159 u10 10),Z7149,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u118 Z3192 118)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5142,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u77 Z1500 77),Z6402,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2352 48),Z7511,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3454⟩,⟨⟨Z742,Z5374,Z742,Z742⟩,⟨(R u96 Z1652 96),Z6739,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2613 113),Z7780,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3821⟩⟩,⟨⟨⟨Z153,Z4923,Z153,Z153⟩,⟨Z1126,Z5787,Z1126,Z1126⟩,⟨Z1996,Z7002,Z1996,Z1996⟩,(R Z2994 u114 114)⟩,⟨⟨Z310,Z5014,Z310,Z310⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6072,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2202,Z7313,Z2202,Z2202⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z544,Z5202,Z544,Z544⟩,⟨(R u32 Z1533 32),Z6468,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2401,Z7569,Z2401,Z2401⟩,Z3530⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5423,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6802,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7831,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3861⟩⟩,⟨⟨⟨Z186,Z4939,Z186,Z186⟩,⟨Z1164,Z5834,Z1164,Z1164⟩,⟨(R u48 Z2032 48),Z7060,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3048⟩,⟨⟨Z348,Z5036,Z348,Z348⟩,⟨(R u89 Z1390 89),Z6142,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2243 48),Z7340,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3331⟩,⟨⟨(R Z591 u10 10),Z5309,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1577 32),Z6602,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),Z7616,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5541,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6828,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u118 (R Z2783 u114 114) 118),Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4820,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u116 Z1025 116),Z5642,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1906,Z6894,Z1906,Z1906⟩,Z2840⟩,⟨⟨(R u65 Z233 65),Z4968,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1209 32),Z5938,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7109,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3132⟩,⟨⟨Z401,Z5080,Z401,Z401⟩,⟨(R u96 Z1446 96),Z6365,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,Z7492,Z2312,Z2312⟩,Z3393⟩,⟨⟨Z671,Z5355,Z671,Z671⟩,⟨(R u32 Z1636 32),Z6713,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),Z7672,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4902,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1089 u81 81),Z5706,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6962,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z2946⟩,⟨⟨Z283,Z4993,Z283,Z283⟩,⟨(R u89 Z1287 89),Z6024,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u98 Z2170 98),Z7156,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3223⟩,⟨⟨Z516,Z5182,Z516,Z516⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6420,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u48 Z2362 48),Z7537,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3462⟩,⟨⟨Z749,Z5379,Z749,Z749⟩,⟨(R u96 Z1656 96),Z6745,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2617 113),Z7793,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3826⟩⟩,⟨⟨⟨Z159,Z4927,Z159,Z159⟩,⟨(R u118 Z1131 118),Z5813,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2016,Z7008,Z2016,Z2016⟩,Z3005⟩,⟨⟨Z323,Z5018,Z323,Z323⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6096,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2208,Z7320,Z2208,Z2208⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z548,Z5223,Z548,Z548⟩,⟨(R u96 Z1547 96),Z6488,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),Z7575,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3566⟩,⟨⟨Z894,Z5453,Z894,Z894⟩,⟨Z1797,Z6809,Z1797,Z1797⟩,(R u113 Z2718 113),Z3867⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4943,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1180,Z5846,Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z7066,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3052⟩,⟨⟨Z352,Z5046,Z352,Z352⟩,⟨(R u89 Z1398 89),Z6164,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2259 48),Z7367,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3339⟩,⟨⟨Z616,Z5319,Z616,Z616⟩,⟨(R u32 Z1581 32),Z6622,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),Z7629,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3651⟩,⟨⟨Z972,Z5561,Z972,Z972⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6856,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2795,Z4745⟩⟩⟩,⟨⟨⟨⟨Z88,Z4843,Z88,Z88⟩,⟨(R u116 Z1035 116),Z5652,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1920 u97 97),Z6919,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u118 (R u116 Z2878 116) 118)⟩,⟨⟨Z247,Z4972,Z247,Z247⟩,⟨(R u32 Z1219 32),Z5960,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7116,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3153⟩,⟨⟨(R u1 Z421 1),Z5087,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1456 96),Z6370,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u77 Z2337 77),Z7498,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3427⟩,⟨⟨(R Z695 u13 13),Z5360,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1644 96),Z6724,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2515 113),Z7685,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4906,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5730,Z1095,Z1095⟩,⟨(R u98 Z1968 98),Z6969,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2962⟩,⟨⟨(R Z294 u66 66),Z4997,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6048,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z7169,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3251⟩,⟨⟨Z524,Z5193,Z524,Z524⟩,⟨Z1519,Z6440,Z1519,Z1519⟩,⟨(R u112 Z2376 112),Z7544,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨(R u77 Z766 77),Z5394,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6770,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u116 Z2672 116),Z7800,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3830⟩⟩,⟨⟨⟨Z172,Z4931,Z172,Z172⟩,⟨(R u118 Z1140 118),Z5824,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2022,Z7020,Z2022,Z2022⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z331,Z5023,Z331,Z331⟩,⟨Z1360,Z6118,Z1360,Z1360⟩,⟨Z2235,Z7328,Z2235,Z2235⟩,Z3321⟩,⟨⟨(R Z559 u73 73),Z5231,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1558 96),Z6572,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),Z7598,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3613⟩,⟨⟨Z920,Z5505,Z920,Z920⟩,⟨Z1809,Z6815,Z1809,Z1809⟩,(R u113 Z2725 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4947,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5855,Z1186,Z1186⟩,⟨(R u112 Z2061 112),Z7086,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3078 u52 52)⟩,⟨⟨Z357,Z5055,Z357,Z357⟩,⟨Z1403,Z6244,Z1403,Z1403⟩,⟨(R u112 Z2274 112),Z7373,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3353⟩,⟨⟨(R u77 Z652 77),Z5332,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1601 96),Z6640,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),Z7653,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3665⟩,⟨⟨(R Z984 u81 81),Z5573,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6862,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R (R Z2810 u51 51) u53 53),Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z5583,Z992,Z992⟩,⟨(R (R Z1892 u33 33) u53 53),Z6881,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2833⟩,⟨⟨(R u1 Z213 1),Z4952,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1194,Z5865,Z1194,Z1194⟩,⟨(R u112 Z2073 112),Z7094,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3105⟩,⟨⟨Z378,Z5065,Z378,Z378⟩,⟨(R u32 Z1420 32),Z6268,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),Z7381,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375⟩,⟨⟨(R u77 Z660 77),Z5344,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1606 96),Z6652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),Z7660,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5686,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6951,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z267,Z4978,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5982,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7143,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3182 u54 54)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5109,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1489 u13 13) u25 25),Z6388,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2348,Z7505,Z2348,Z2348⟩,Z3437⟩,⟨⟨(R u77 Z706 77),Z5367,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1649 96),Z6734,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7775,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3763⟩⟩,⟨⟨⟨Z139,Z4915,Z139,Z139⟩,⟨(R Z1121 u54 54),Z5749,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1989,Z6979,Z1989,Z1989⟩,Z2988⟩,⟨⟨Z300,Z5004,Z300,Z300⟩,⟨(R u89 Z1335 89),Z6066,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2191,Z7308,Z2191,Z2191⟩,Z3264⟩,⟨⟨Z536,Z5198,Z536,Z536⟩,⟨(R u32 Z1530 32),Z6462,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2387 112),Z7562,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5416,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6797,Z1770,Z1770⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7816,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3857⟩⟩,⟨⟨⟨Z177,Z4936,Z177,Z177⟩,⟨Z1159,Z5830,Z1159,Z1159⟩,⟨Z2027,Z7055,Z2027,Z2027⟩,Z3043⟩,⟨⟨Z344,Z5033,Z344,Z344⟩,⟨Z1380,Z6136,Z1380,Z1380⟩,⟨Z2240,Z7335,Z2240,Z2240⟩,Z3326⟩,⟨⟨Z565,Z5279,Z565,Z565⟩,⟨(R u32 Z1573 32),Z6596,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2431 112),Z7609,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩,⟨⟨Z936,Z5529,Z936,Z936⟩,⟨(R Z1815 u97 97),Z6825,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u118 Z2776 118),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4812,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1019 116),Z5624,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,Z2837⟩,⟨⟨(R u65 Z227 65),Z4960,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,Z5872,Z1198,Z1198⟩,⟨Z2083,Z7100,Z2083,Z2083⟩,Z3121⟩,⟨⟨Z383,Z5075,Z383,Z383⟩,⟨(R u96 Z1440 96),Z6288,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2303,Z7395,Z2303,Z2303⟩,Z3385⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5349,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1628 32),Z6704,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),Z7669,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4882,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1071,Z5696,Z1071,Z1071⟩,⟨(R u98 Z1957 98),Z6957,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2936 113)⟩,⟨⟨Z277,Z4985,Z277,Z277⟩,⟨(R u96 Z1247 96),Z6000,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7150,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3207⟩,⟨⟨Z512,Z5157,Z512,Z512⟩,⟨(R u89 Z1503 89),Z6404,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2359 48),Z7531,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3455⟩,⟨⟨Z744,Z5375,Z744,Z744⟩,⟨(R u96 Z1653 96),Z6740,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2614 113),Z7781,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3823⟩⟩,⟨⟨⟨Z154,Z4924,Z154,Z154⟩,⟨Z1127,Z5788,Z1127,Z1127⟩,⟨Z2009,Z7005,Z2009,Z2009⟩,(R Z2996 u114 114)⟩,⟨⟨Z320,Z5015,Z320,Z320⟩,⟨(R u89 Z1340 89),Z6074,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2203,Z7316,Z2203,Z2203⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z545,Z5203,Z545,Z545⟩,⟨(R u32 Z1534 32),Z6480,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),Z7570,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5425,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6804,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7850,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3862⟩⟩,⟨⟨⟨Z187,Z4940,Z187,Z187⟩,⟨Z1167,Z5836,Z1167,Z1167⟩,⟨(R u48 Z2038 48),Z7061,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3049⟩,⟨⟨Z349,Z5041,Z349,Z349⟩,⟨Z1394,Z6144,Z1394,Z1394⟩,⟨(R u48 Z2248 48),Z7341,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3333⟩,⟨⟨(R u74 Z593 74),Z5311,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1578 32),Z6604,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),Z7617,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3645⟩,⟨⟨Z967,Z5550,Z967,Z967⟩,⟨(R Z1843 u52 52),Z6848,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u118 (R Z2785 u114 114) 118),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1028 116),Z5646,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,Z6897,Z1911,Z1911⟩,(R Z2865 u52 52)⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z4969,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u32 Z1212 32),Z5954,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2105 u33 33),Z7110,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3143⟩,⟨⟨Z403,Z5082,Z403,Z403⟩,⟨(R u96 Z1450 96),Z6366,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2318 u13 13),Z7493,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3397⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5356,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1639 32),Z6719,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2487 112),Z7682,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4903,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1091 u81 81),Z5707,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u98 Z1963 98),Z6963,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u50 Z2957 50)⟩,⟨⟨Z287,Z4994,Z287,Z287⟩,⟨(R u89 Z1293 89),Z6030,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7157,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3234⟩,⟨⟨Z518,Z5189,Z518,Z518⟩,⟨(R u89 Z1510 89),Z6422,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2363 48),Z7538,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3465⟩,⟨⟨(R u77 Z761 77),Z5380,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1657 96),Z6765,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2662 116),Z7794,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3827⟩⟩,⟨⟨⟨Z161,Z4928,Z161,Z161⟩,⟨(R u118 Z1134 118),Z5815,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2019,Z7012,Z2019,Z2019⟩,Z3006⟩,⟨⟨Z326,Z5019,Z326,Z326⟩,⟨(R u74 Z1349 74),Z6098,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2209,Z7323,Z2209,Z2209⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z555,Z5225,Z555,Z555⟩,⟨(R u96 Z1548 96),Z6490,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),Z7576,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3589⟩,⟨⟨(R u50 Z896 50),Z5473,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1798,Z6810,Z1798,Z1798⟩,(R u113 Z2719 113),Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4944,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1181,Z5849,Z1181,Z1181⟩,⟨(R u48 Z2048 48),Z7067,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3068⟩,⟨⟨Z353,Z5049,Z353,Z353⟩,⟨(R u89 Z1400 89),Z6166,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2261 48),Z7368,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3341⟩,⟨⟨(R u77 Z646 77),Z5327,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1582 32),Z6624,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),Z7630,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3653⟩,⟨⟨Z979,Z5563,Z979,Z979⟩,⟨(R u98 Z1848 98),Z6859,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2796,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1036,Z5671,Z1036,Z1036⟩,⟨(R Z1922 u97 97),Z6929,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u118 (R u116 Z2879 116) 118)⟩,⟨⟨Z258,Z4973,Z258,Z258⟩,⟨(R u32 Z1221 32),Z5974,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2115,Z7117,Z2115,Z2115⟩,Z3155⟩,⟨⟨(R u74 Z497 74),Z5094,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1457 96),Z6372,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u77 Z2339 77),Z7499,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3430⟩,⟨⟨(R Z697 u10 10),Z5362,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1645 96),Z6727,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7686,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4907,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1100,Z5731,Z1100,Z1100⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6970,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,Z2965⟩,⟨⟨(R Z295 u66 66),Z4999,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6050,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u98 Z2179 98),Z7170,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3254⟩,⟨⟨Z525,Z5194,Z525,Z525⟩,⟨(R u32 Z1520 32),Z6444,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),Z7545,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩,⟨⟨Z768,Z5397,Z768,Z768⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6771,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 Z2673 116),Z7802,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3831⟩⟩,⟨⟨⟨Z173,Z4932,Z173,Z173⟩,⟨(R u118 Z1141 118),Z5825,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2023,Z7031,Z2023,Z2023⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z333,Z5028,Z333,Z333⟩,⟨Z1369,Z6120,Z1369,Z1369⟩,⟨Z2236,Z7329,Z2236,Z2236⟩,Z3322⟩,⟨⟨(R Z560 u73 73),Z5234,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1559 96),Z6574,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),Z7602,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3614⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5513,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1810,Z6816,Z1810,Z1810⟩,(R u113 Z2726 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4948,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1187,Z5856,Z1187,Z1187⟩,⟨(R u112 Z2064 112),Z7087,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3080 116)⟩,⟨⟨Z359,Z5056,Z359,Z359⟩,⟨Z1406,Z6246,Z1406,Z1406⟩,⟨(R u112 Z2275 112),Z7374,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3357⟩,⟨⟨(R u77 Z653 77),Z5334,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1602 96),Z6642,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),Z7656,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3666⟩,⟨⟨(R Z985 u81 81),Z5574,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6866,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R (R Z2813 u51 51) u53 53),Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4805,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,Z5585,Z997,Z997⟩,⟨(R (R Z1894 u33 33) u53 53),Z6882,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2834⟩,⟨⟨(R u65 Z221 65),Z4956,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1195,Z5867,Z1195,Z1195⟩,⟨(R u112 Z2074 112),Z7095,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3108⟩,⟨⟨Z379,Z5067,Z379,Z379⟩,⟨(R u32 Z1426 32),Z6280,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),Z7382,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3380⟩,⟨⟨(R u77 Z664 77),Z5345,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1607 96),Z6692,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),Z7663,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4870,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5692,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u98 Z1951 98),Z6952,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2930 113)⟩,⟨⟨Z268,Z4979,Z268,Z268⟩,⟨(R u96 Z1241 96),Z5994,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z7144,Z2136,Z2136⟩,(R Z3184 u54 54)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5132,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u89 Z1497 89),Z6392,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2349 48),Z7508,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3451⟩,⟨⟨Z724,Z5368,Z724,Z724⟩,⟨(R u96 Z1650 96),Z6735,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7778,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4921,Z141,Z141⟩,⟨Z1124,Z5751,Z1124,Z1124⟩,⟨Z1990,Z6980,Z1990,Z1990⟩,Z2991⟩,⟨⟨Z308,Z5006,Z308,Z308⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6068,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2193,Z7311,Z2193,Z2193⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z538,Z5200,Z538,Z538⟩,⟨(R u32 Z1531 32),Z6464,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2388 112),Z7563,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5417,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6798,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7827,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3859⟩⟩,⟨⟨⟨Z184,Z4937,Z184,Z184⟩,⟨Z1160,Z5831,Z1160,Z1160⟩,⟨Z2028,Z7056,Z2028,Z2028⟩,Z3046⟩,⟨⟨Z345,Z5034,Z345,Z345⟩,⟨(R u89 Z1388 89),Z6138,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2241,Z7336,Z2241,Z2241⟩,Z3327⟩,⟨⟨(R Z588 u10 10),Z5297,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1575 32),Z6598,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),Z7614,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5531,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1817 u97 97),Z6826,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u118 (R Z2781 u114 114) 118),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4817,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u116 Z1022 116),Z5631,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1901,Z6889,Z1901,Z1901⟩,Z2838⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z4966,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1199,Z5918,Z1199,Z1199⟩,⟨Z2084,Z7104,Z2084,Z2084⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z391,Z5076,Z391,Z391⟩,⟨(R u96 Z1444 96),Z6354,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2307,Z7396,Z2307,Z2307⟩,Z3388⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5351,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1629 32),Z6708,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),Z7670,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4888,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1077,Z5697,Z1077,Z1077⟩,⟨(R u118 Z1958 118),Z6958,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z281,Z4991,Z281,Z281⟩,⟨(R u89 Z1281 89),Z6002,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u74 Z2166 74),Z7154,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3211⟩,⟨⟨Z513,Z5164,Z513,Z513⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6416,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u48 Z2360 48),Z7532,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456⟩,⟨⟨(R Z747 u13 13),Z5376,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1654 96),Z6741,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2615 113),Z7791,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3824⟩⟩,⟨⟨⟨Z155,Z4925,Z155,Z155⟩,⟨(R u118 Z1128 118),Z5795,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2010,Z7006,Z2010,Z2010⟩,(R Z2998 u114 114)⟩,⟨⟨Z321,Z5016,Z321,Z321⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6076,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2204,Z7318,Z2204,Z2204⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z546,Z5205,Z546,Z546⟩,⟨(R u32 Z1535 32),Z6484,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),Z7571,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5427,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6805,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7852,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3863⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4941,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1175,Z5837,Z1175,Z1175⟩,⟨(R u48 Z2044 48),Z7064,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3050⟩,⟨⟨Z350,Z5042,Z350,Z350⟩,⟨Z1395,Z6156,Z1395,Z1395⟩,⟨(R u48 Z2254 48),Z7362,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3335⟩,⟨⟨(R u74 Z595 74),Z5312,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1579 32),Z6616,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2436 112),Z7627,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647⟩,⟨⟨Z968,Z5558,Z968,Z968⟩,⟨(R u98 Z1845 98),Z6849,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u118 (R Z2786 u114 114) 118),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1030 116),Z5649,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1912,Z6898,Z1912,Z1912⟩,(R (R Z2866 u52 52) u54 54)⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z4970,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1215 32),Z5956,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u33 33) u57 57),Z7114,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3150⟩,⟨⟨Z404,Z5085,Z404,Z404⟩,⟨(R u96 Z1451 96),Z6367,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u77 Z2328 77),Z7494,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3424⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5357,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1642 32),Z6722,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2511 113),Z7683,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4904,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1093 u81 81),Z5726,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u118 Z1966 118),Z6964,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2958⟩,⟨⟨Z289,Z4995,Z289,Z289⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6040,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u74 Z2172 74),Z7167,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3235⟩,⟨⟨Z519,Z5191,Z519,Z519⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6424,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u48 Z2364 48),Z7539,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨(R u77 Z763 77),Z5389,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1658 96),Z6766,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2664 116),Z7795,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3828⟩⟩,⟨⟨⟨Z163,Z4929,Z163,Z163⟩,⟨(R u118 Z1137 118),Z5816,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2020,Z7013,Z2020,Z2020⟩,Z3009⟩,⟨⟨Z329,Z5020,Z329,Z329⟩,⟨(R u74 Z1350 74),Z6108,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2233,Z7324,Z2233,Z2233⟩,Z3319⟩,⟨⟨Z557,Z5227,Z557,Z557⟩,⟨(R u96 Z1556 96),Z6492,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),Z7577,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3591⟩,⟨⟨(R u50 Z899 50),Z5484,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1800,Z6811,Z1800,Z1800⟩,(R u113 Z2720 113),Z3870⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4945,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1184,Z5851,Z1184,Z1184⟩,⟨(R u48 Z2050 48),Z7082,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3075⟩,⟨⟨Z354,Z5050,Z354,Z354⟩,⟨(R u89 Z1401 89),Z6168,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2269 112),Z7369,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3351⟩,⟨⟨(R u77 Z647 77),Z5328,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1599 96),Z6628,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2465 48),Z7631,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3658⟩,⟨⟨Z980,Z5564,Z980,Z980⟩,⟨(R u116 Z1852 116),Z6860,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2797,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4853,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,Z5679,Z1042,Z1042⟩,⟨(R Z1923 u97 97),Z6946,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u113 Z2921 113)⟩,⟨⟨Z261,Z4974,Z261,Z261⟩,⟨(R u96 Z1229 96),Z5976,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7137,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3156⟩,⟨⟨(R u74 Z498 74),Z5096,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1458 96),Z6373,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u77 Z2340 77),Z7500,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3433⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5363,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u96 Z1646 96),Z6728,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7769,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4911,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,Z5738,Z1101,Z1101⟩,⟨(R u118 Z1970 118),Z6973,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2975⟩,⟨⟨(R Z296 u66 66),Z5000,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1328 u10 10) u25 25),Z6052,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z7171,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3260⟩,⟨⟨Z528,Z5195,Z528,Z528⟩,⟨(R u32 Z1521 32),Z6448,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),Z7548,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩,⟨⟨Z775,Z5403,Z775,Z775⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6776,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 Z2674 116),Z7812,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3854⟩⟩,⟨⟨⟨Z174,Z4933,Z174,Z174⟩,⟨Z1142,Z5826,Z1142,Z1142⟩,⟨Z2024,Z7034,Z2024,Z2024⟩,Z3026⟩,⟨⟨Z341,Z5029,Z341,Z341⟩,⟨Z1370,Z6122,Z1370,Z1370⟩,⟨Z2237,Z7330,Z2237,Z2237⟩,Z3323⟩,⟨⟨(R Z561 u73 73),Z5252,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1560 96),Z6576,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),Z7603,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5520,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1812 u97 97),Z6817,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u118 Z2763 118),Z3877⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4949,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1189,Z5859,Z1189,Z1189⟩,⟨(R u112 Z2065 112),Z7088,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u116 Z3087 116)⟩,⟨⟨Z360,Z5057,Z360,Z360⟩,⟨Z1411,Z6248,Z1411,Z1411⟩,⟨(R u112 Z2279 112),Z7375,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3359⟩,⟨⟨(R u77 Z654 77),Z5337,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1603 96),Z6644,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),Z7657,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3668⟩,⟨⟨(R Z986 u81 81),Z5575,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6867,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z2823,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4807,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1010,Z5586,Z1010,Z1010⟩,⟨(R (R Z1896 u33 33) u53 53),Z6883,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2835⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z4957,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1196,Z5870,Z1196,Z1196⟩,⟨(R u112 Z2076 112),Z7098,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3109⟩,⟨⟨Z380,Z5073,Z380,Z380⟩,⟨(R u32 Z1431 32),Z6282,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),Z7392,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3382⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5346,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1608 96),Z6696,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),Z7664,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5693,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u118 Z1953 118),Z6955,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u113 Z2933 113)⟩,⟨⟨Z270,Z4981,Z270,Z270⟩,⟨(R u96 Z1244 96),Z5996,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7145,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5137,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6396,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R u48 Z2351 48),Z7510,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3452⟩,⟨⟨Z741,Z5373,Z741,Z741⟩,⟨(R u96 Z1651 96),Z6736,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2612 113),Z7779,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3820⟩⟩,⟨⟨⟨Z152,Z4922,Z152,Z152⟩,⟨(R u118 Z1125 118),Z5785,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1993,Z7001,Z1993,Z1993⟩,(R Z2993 u114 114)⟩,⟨⟨Z309,Z5013,Z309,Z309⟩,⟨(R u89 Z1337 89),Z6070,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2197,Z7312,Z2197,Z2197⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z543,Z5201,Z543,Z543⟩,⟨(R u32 Z1532 32),Z6466,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2389 112),Z7566,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5422,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1787 u33 33),Z6799,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7830,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3860⟩⟩,⟨⟨⟨Z185,Z4938,Z185,Z185⟩,⟨Z1161,Z5833,Z1161,Z1161⟩,⟨Z2029,Z7059,Z2029,Z2029⟩,Z3047⟩,⟨⟨Z347,Z5035,Z347,Z347⟩,⟨(R u89 Z1389 89),Z6140,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2242,Z7339,Z2242,Z2242⟩,Z3328⟩,⟨⟨Z590,Z5298,Z590,Z590⟩,⟨(R u32 Z1576 32),Z6600,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),Z7615,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3642⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5534,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1818,Z6827,Z1818,Z1818⟩,(R u118 (R Z2782 u114 114) 118),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1024 116),Z5637,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1905,Z6893,Z1905,Z1905⟩,Z2839⟩,⟨⟨(R u65 Z232 65),Z4967,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,Z5922,Z1200,Z1200⟩,⟨Z2096,Z7105,Z2096,Z2096⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z400,Z5078,Z400,Z400⟩,⟨(R u96 Z1445 96),Z6356,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2309,Z7489,Z2309,Z2309⟩,Z3390⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5353,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1632 32),Z6712,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2484 112),Z7671,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4900,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1084,Z5704,Z1084,Z1084⟩,⟨(R u118 Z1960 118),Z6959,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z282,Z4992,Z282,Z282⟩,⟨(R u89 Z1284 89),Z6020,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u74 Z2169 74),Z7155,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3222⟩,⟨⟨Z515,Z5177,Z515,Z515⟩,⟨(R u89 Z1505 89),Z6418,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2361 48),Z7535,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨(R Z748 u13 13),Z5377,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1655 96),Z6744,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2616 113),Z7792,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3825⟩⟩,⟨⟨⟨Z158,Z4926,Z158,Z158⟩,⟨(R u118 Z1130 118),Z5801,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2015,Z7007,Z2015,Z2015⟩,Z2999⟩,⟨⟨Z322,Z5017,Z322,Z322⟩,⟨(R u89 Z1342 89),Z6092,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2205,Z7319,Z2205,Z2205⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z547,Z5213,Z547,Z547⟩,⟨(R u96 Z1546 96),Z6486,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),Z7574,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3564⟩,⟨⟨Z883,Z5430,Z883,Z883⟩,⟨Z1796,Z6806,Z1796,Z1796⟩,(R u118 (R u113 Z2714 113) 118),Z3866⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4942,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1178,Z5842,Z1178,Z1178⟩,⟨(R u48 Z2045 48),Z7065,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3051⟩,⟨⟨Z351,Z5044,Z351,Z351⟩,⟨(R u89 Z1397 89),Z6160,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2255 48),Z7366,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3337⟩,⟨⟨(R u74 Z605 74),Z5317,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1580 32),Z6620,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),Z7628,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3649⟩,⟨⟨Z970,Z5560,Z970,Z970⟩,⟨(R u98 Z1846 98),Z6853,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2787,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4837,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1031 116),Z5651,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1918 u97 97),Z6918,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u118 (R u116 Z2867 116) 118)⟩,⟨⟨(R u65 Z239 65),Z4971,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1218 32),Z5958,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7115,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3152⟩,⟨⟨Z405,Z5086,Z405,Z405⟩,⟨(R u96 Z1452 96),Z6368,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u77 Z2334 77),Z7497,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3425⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5358,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1643 96),Z6723,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2512 113),Z7684,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4905,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1094 u81 81),Z5727,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6968,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z2959⟩,⟨⟨Z293,Z4996,Z293,Z293⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6046,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u98 Z2176 98),Z7168,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3236⟩,⟨⟨Z522,Z5192,Z522,Z522⟩,⟨(R u77 Z1512 77),Z6436,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2375 112),Z7542,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩,⟨⟨(R u77 Z765 77),Z5390,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u98 Z1749 98),Z6767,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u116 Z2671 116),Z7799,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3829⟩⟩,⟨⟨⟨Z164,Z4930,Z164,Z164⟩,⟨(R u118 Z1139 118),Z5823,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2021,Z7019,Z2021,Z2021⟩,Z3018⟩,⟨⟨Z330,Z5021,Z330,Z330⟩,⟨(R u74 Z1353 74),Z6114,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2234,Z7325,Z2234,Z2234⟩,Z3320⟩,⟨⟨Z558,Z5229,Z558,Z558⟩,⟨(R u96 Z1557 96),Z6570,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),Z7597,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3594⟩,⟨⟨(R u50 Z902 50),Z5487,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1801,Z6814,Z1801,Z1801⟩,(R u113 Z2724 113),Z3874⟩⟩,⟨⟨⟨Z194,Z4946,Z194,Z194⟩,⟨Z1185,Z5852,Z1185,Z1185⟩,⟨(R u112 Z2058 112),Z7083,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3077 u52 52)⟩,⟨⟨Z356,Z5053,Z356,Z356⟩,⟨(R u89 Z1402 89),Z6238,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2273 112),Z7370,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3352⟩,⟨⟨(R u77 Z648 77),Z5330,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1600 96),Z6638,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),Z7652,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3663⟩,⟨⟨(R Z983 u81 81),Z5565,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u116 Z1854 116),Z6861,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2807,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1044,Z5681,Z1044,Z1044⟩,⟨Z1924,Z6947,Z1924,Z1924⟩,(R u113 Z2924 113)⟩,⟨⟨Z262,Z4976,Z262,Z262⟩,⟨(R u96 Z1232 96),Z5978,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7138,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3157⟩,⟨⟨(R u74 Z501 74),Z5106,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1466,Z6374,Z1466,Z1466⟩,⟨(R u77 Z2341 77),Z7503,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3434⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5365,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1647 96),Z6729,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7772,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4912,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1103,Z5741,Z1103,Z1103⟩,⟨Z1977,Z6974,Z1977,Z1977⟩,Z2984⟩,⟨⟨(R Z298 u66 66),Z5001,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6054,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z7172,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3261⟩,⟨⟨Z531,Z5196,Z531,Z531⟩,⟨(R u32 Z1522 32),Z6458,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),Z7550,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3509⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5405,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6793,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7813,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3855⟩⟩,⟨⟨⟨Z175,Z4934,Z175,Z175⟩,⟨Z1148,Z5827,Z1148,Z1148⟩,⟨Z2025,Z7035,Z2025,Z2025⟩,Z3037⟩,⟨⟨Z342,Z5030,Z342,Z342⟩,⟨Z1378,Z6124,Z1378,Z1378⟩,⟨Z2238,Z7331,Z2238,Z2238⟩,Z3324⟩,⟨⟨(R Z562 u73 73),Z5257,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1561 96),Z6588,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),Z7604,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5524,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1813 u97 97),Z6820,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u118 Z2768 118),Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4950,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1190,Z5861,Z1190,Z1190⟩,⟨(R u112 Z2067 112),Z7091,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u116 Z3092 116)⟩,⟨⟨Z372,Z5058,Z372,Z372⟩,⟨Z1413,Z6260,Z1413,Z1413⟩,⟨(R u112 Z2280 112),Z7376,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3372⟩,⟨⟨(R u77 Z658 77),Z5340,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1604 96),Z6646,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),Z7658,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3670⟩,⟨⟨(R Z988 u81 81),Z5576,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1871,Z6878,Z1871,Z1871⟩,Z2828,Z4778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24991 ok24991)
