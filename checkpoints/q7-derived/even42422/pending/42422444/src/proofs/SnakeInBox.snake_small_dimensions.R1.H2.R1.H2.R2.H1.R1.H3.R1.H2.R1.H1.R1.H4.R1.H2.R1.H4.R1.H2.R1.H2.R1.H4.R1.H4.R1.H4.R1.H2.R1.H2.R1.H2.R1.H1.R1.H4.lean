import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29279 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9150512894450206359592) (lf 8781713139655863271498) (lf 1155209)) (node (lf 11879686313) (lf 1157554856136638478) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 8781532959386884407304) (lf 14027399313) (lf 14027399313)) (node (lf 16980599003) (lf 93469494558756) (lf 16980599003) (lf 16980599003))) (node (node (lf 7674566190327676371080) (lf 9371873826633658515502) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015911211163) (lf 909817289648668705) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369947) (lf 6272631652368769122316) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 137454523727976) (lf 3293455) (lf 3293455))) (node (node (lf 12148121765) (lf 9371864833728054919240) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 1157560357452955718) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957033337000) (lf 801732002666823694) (lf 131957033337000) (lf 131957033337000)) (node (lf 3195211) (lf 9224137738959569895460) (lf 3195211) (lf 3195211))) (node (node (lf 59927477723179) (lf 9298276023513268551766) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625469003) (lf 1125981279830884360) (lf 59929625469003) (lf 59929625469003)) (node (lf 9445818464107209818288) (lf 1125990076729212964) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3416479) (lf 8707746001783609655338) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728896521) (lf 7600842279266732589100) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11363716799950966136868) (lf 141303083073644) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 990910679573102740) (lf 9224434961141814099976) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 139104127525053) (lf 127554489745446) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10330573028833030774792) (lf 7822338320538517733428) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 882796790993436705) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 909824990659559436) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 1107975678622351396) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 9298239987019668127816) (lf 22542605918217) (lf 22542605918217)) (node (lf 14362984647) (lf 1157562559026380908) (lf 14362984647) (lf 14362984647)) (node (lf 68727060930605) (lf 1107983374398439438) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408225) (lf 9224254832549881741348) (lf 3408225) (lf 3408225))) (node (node (lf 6936768500368374268044) (lf 141303216980001) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 765696608175472648) (lf 130305886822541) (lf 130305886822541)) (node (lf 1675407239156768820) (lf 107764086112324) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 9371765728147973521432) (lf 9224471008630530801706) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 10537279629) (lf 8855364991469339918380) (lf 10537279629) (lf 10537279629)) (node (lf 105015642841255) (lf 17248632906) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254830145734) (lf 738671712144752652) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445881521099197104318) (lf 13154795588) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86322065875085) (lf 9371864823832450269238) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 1157536166317735978) (lf 8523341871) (lf 8523341871)) (node (lf 778333) (lf 8781559983183671934988) (lf 778333) (lf 778333)) (node (lf 3359023) (lf 1107993270808395844) (lf 3359023) (lf 3359023))) (node (node (lf 97318121824393) (lf 9298276018015710412876) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 8559919828922833928200) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929871) (lf 1261716) (lf 62129856929871) (lf 62129856929871)) (node (lf 3244397) (lf 9076861023945032040484) (lf 3244397) (lf 3244397))) (node (node (lf 61026049810447) (lf 1157562552315494408) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 8781388844198808289288) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905775308983) (lf 1071965572898340934) (lf 136905775308983) (lf 136905775308983)) (node (lf 9372080982320913285148) (lf 1126008770440151110) (lf 9372080982320913285148) (lf 9372080982320913285148)))) (node (node (node (lf 113811198713999) (lf 9371756733043346669614) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 141300801421386) (lf 16711622839) (lf 16711622839)) (node (lf 6241869899) (lf 107761535320076) (lf 6241869899) (lf 6241869899)) (node (lf 3416479) (lf 137452107808836) (lf 3416479) (lf 3416479))) (node (node (lf 270365) (lf 7896134307331279798330) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 141303620190324) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 10335928334) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 6272640672762163413028) (lf 3547567) (lf 3547567))) (node (node (lf 10994736881380318609451) (lf 9371909876321398472788) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 50033081294923) (lf 9076437670186895654920) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144046262788145326) (lf 107762475499588) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3211639) (lf 1071954578990022694) (lf 3211639) (lf 3211639))) (node (node (lf 7010555477762724118670) (lf 1157552656979132428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465229) (lf 8781415865796572561416) (lf 5436465229) (lf 5436465229)) (node (lf 136905641238713) (lf 1126034057194324084) (lf 136905641238713) (lf 136905641238713)) (node (lf 9371765736944066543656) (lf 8781541999571487998020) (lf 9371765736944066543656) (lf 9371765736944066543656))))) (node (node (node (node (lf 1220749) (lf 9150548923247225389096) (lf 9224480033421971603530) (lf 1220749)) (node (lf 16174686377) (lf 1157562552718147598) (lf 16174686377) (lf 16174686377)) (node (lf 745557) (lf 8560181037701221892104) (lf 745557) (lf 745557)) (node (lf 1144052860663316666) (lf 111061680865316) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10537345173) (lf 9150548926545760272430) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109995) (lf 1157552658589745188) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 7453223273088327909388) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 137454792163436) (lf 3490065) (lf 3490065))) (node (node (lf 1324087980348211239) (lf 9371873840927309676616) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 116561924391109) (lf 1157555959674814538) (lf 116561924391109) (lf 116561924391109)) (node (lf 8255283307) (lf 7453250295785603809294) (lf 8255283307) (lf 8255283307)) (node (lf 3342667) (lf 1062947379601047588) (lf 3342667) (lf 3342667))) (node (node (lf 90673421238059478307602444) (lf 9298239996915272777818) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162573) (lf 93467615510536) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056437) (lf 909818394126663718) (lf 2056437) (lf 2056437)) (node (lf 3473791) (lf 7453376411968333201450) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13490266249) (lf 9297969755648862617644) (lf 13490266249) (lf 13490266249)) (node (lf 103915996995733) (lf 141303754162294) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834291348) (lf 9224479997138087886856) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089087) (lf 135251071254566) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 9371873829932193398836) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091067) (lf 1157552658723962918) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 1098976175009464332) (lf 8523604047) (lf 8523604047)) (node (lf 3211559) (lf 1071950180138205226) (lf 3211559) (lf 3211559))) (node (node (lf 26940786647049) (lf 9372081006510169096264) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1157560360539963508) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314407980) (lf 9076707889463073259534) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539297) (lf 9002902910864219226148) (lf 3539297) (lf 3539297))) (node (node (lf 8707709974640019669132) (lf 747672307484598280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 909811796251590664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135043461982617780) (lf 129754318667884) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 8855419023669752184856) (lf 1044942877635706948) (lf 8855419023669752184856) (lf 8855419023669752184856)))) (node (node (node (lf 112710479126669) (lf 9371909854331165917228) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287311026) (lf 17248927854) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8120901717) (lf 909808497985142796) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 15839150188) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615939732) (lf 9371900852629469298742) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325087) (lf 1157559256062263338) (lf 12819325087) (lf 12819325087)) (node (lf 729121) (lf 9224416948942327840780) (lf 729121) (lf 729121)) (node (lf 3473717) (lf 1126008768829538374) (lf 3473717) (lf 3473717))) (node (node (lf 128104447402121) (lf 8855401038958056620110) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 9076428662987640897544) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856700463) (lf 1458324) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244399) (lf 9224443983734231646244) (lf 3244399) (lf 3244399))) (node (node (lf 97318524510351) (lf 141297580081164) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 801732002264170504) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144050661371592886) (lf 1044946174157324362) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 9372080983420424912926) (lf 1098989371699134538) (lf 9372080983420424912926) (lf 9372080983420424912926)))) (node (node (node (lf 113261375783055) (lf 9371783754641110941742) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622825) (lf 141303619993716) (lf 16711622825) (lf 16711622825)) (node (lf 12765696389844770185290) (lf 129751768203276) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3547567) (lf 130855172161606) (lf 3547567) (lf 3547567))) (node (node (lf 1319069) (lf 9298122885732774887482) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 1157536168062566468) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 11946541070) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 8781397866791225835556) (lf 3293509) (lf 3293509))) (node (node (lf 102816082665643) (lf 9298239993616737894484) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246156383649867) (lf 738671711876317192) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129856946257) (lf 134150754566260) (lf 62129856946257) (lf 62129856946257)) (node (lf 3408249) (lf 8781532975879558823974) (lf 3408249) (lf 3408249))) (node (node (lf 8781505959783715618958) (lf 1157560353560641548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 882803392626851848) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979499) (lf 11409768490) (lf 69827377979499) (lf 69827377979499)) (node (lf 9150422822457658785832) (lf 9224281871739832057924) (lf 9150422822457658785832) (lf 9150422822457658785832))))) (node (node (node (node (lf 1613973) (lf 9298140890235679752232) (lf 1613973) (lf 1613973)) (node (lf 12550840499) (lf 10335977601) (lf 12550840499) (lf 12550840499)) (node (lf 6241820741) (lf 9076689871766028861448) (lf 6241820741) (lf 6241820741)) (node (lf 68727732019261) (lf 134151425392676) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 117110136316053) (lf 9371927869829187059758) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 1157560355171254308) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 801732002532605964) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 135256305746036) (lf 3490073) (lf 3490073))) (node (node (lf 100617059377319) (lf 9371900862525073948744) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 1157554862176436328) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7449960523) (lf 9002776797980024717326) (lf 7449960523) (lf 7449960523)) (node (lf 3162451) (lf 1125997774384349220) (lf 3162451) (lf 3162451))) (node (node (lf 95119232770189) (lf 9372063014101892137072) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 111059801817096) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056371) (lf 97867944591402) (lf 2056371) (lf 2056371)) (node (lf 7822203192758487072784) (lf 9224263843047671382058) (lf 7822203192758487072784) (lf 7822203192758487072784)))) (node (node (node (lf 900812294652559497) (lf 7527172396562072010796) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9002857885867424759972) (lf 17248337958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986733143) (lf 801718808392876044) (lf 7986733143) (lf 7986733143)) (node (lf 69827243663423) (lf 108863060230186) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 102265185861787) (lf 9298140896832749518900) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091053) (lf 1157555957258895398) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 8707745985290935238668) (lf 17114587355) (lf 17114587355)) (node (lf 3506473) (lf 107764086161476) (lf 3506473) (lf 3506473))) (node (node (lf 57727112224777) (lf 9150539935839179931724) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 666609719791681544) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127393965) (lf 9224416950041839468558) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260771) (lf 8707773020082839044132) (lf 3260771) (lf 3260771))) (node (node (lf 26941189349391) (lf 141299190661128) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 1107970179856252936) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440148023) (lf 891820488291565636) (lf 66528440148023) (lf 66528440148023)) (node (lf 9371765730346996776988) (lf 1107993272419008580) (lf 9371765730346996776988) (lf 9371765730346996776988)))) (node (node (node (lf 112711552966797) (lf 9298239971626505338924) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 17248993398) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 1098959682335047692) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 16778674298) (lf 2105597) (lf 2105597))) (node (node (lf 1288081174635479071) (lf 9372026953419035902006) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 17114325175) (lf 141300533182534) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 9933275150) (lf 1827025) (lf 1827025)) (node (lf 3506491) (lf 1099008061786194028) (lf 3506491) (lf 3506491))) (node (node (lf 8560118009301034123428) (lf 9371927887421373104206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 6272532570977943535624) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503521126143666798638) (lf 15570468968) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3408241) (lf 7231889380094826070054) (lf 3408241) (lf 3408241))) (node (node (lf 105015105904807) (lf 1157518572118163468) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 9076545756577952743432) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528306077785) (lf 1071984264596013160) (lf 66528306077785) (lf 66528306077785)) (node (lf 8043564134837543878696) (lf 1126027462137823336) (lf 8043564134837543878696) (lf 8043564134837543878696)))) (node (node (node (lf 9346855575561) (lf 9298059828740921819182) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624193450027) (lf 141304022646906) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003676356763) (lf 137448349712396) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326217) (lf 127556905664586) (lf 3326217) (lf 3326217))) (node (node (lf 29140078370853) (lf 9150666026733141884986) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 1157559257807093828) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 127552879132686) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227975) (lf 801734203166507044) (lf 3227975) (lf 3227975))) (node (node (lf 12483657899) (lf 9372081013107238862932) (lf 12483657899) (lf 12483657899)) (node (lf 119860593524939) (lf 882786899952435208) (lf 119860593524939) (lf 119860593524939)) (node (lf 111225898279995991730552880) (lf 765702106538917924) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3506553) (lf 891810594163310634) (lf 3506553) (lf 3506553))) (node (node (lf 7583703087) (lf 1157516373229092878) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 1062947377721999368) (lf 14027448525) (lf 14027448525)) (node (lf 68727731871803) (lf 13557252170) (lf 68727731871803) (lf 68727731871803)) (node (lf 7600959370658021179432) (lf 8560199086184591867974) (lf 7600959370658021179432) (lf 7600959370658021179432))))) (node (node (node (node (lf 22541666230281) (lf 9298275998224501112872) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864357) (lf 17248436372) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 9076707886164538376200) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672121417788) (lf 11946737702) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295670933) (lf 9372062977818008420398) (lf 14295670933) (lf 14295670933)) (node (lf 4094074909) (lf 1157518573862993958) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 7305676342096147333132) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 97867541987364) (lf 3359007) (lf 3359007))) (node (node (lf 12215238823) (lf 9298122893429356281928) (lf 12215238823) (lf 12215238823)) (node (lf 118211393167559) (lf 1157562558757945448) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 909824990793777166) (lf 7181262891) (lf 7181262891)) (node (lf 3490133) (lf 8707745998485074772004) (lf 3490133) (lf 3490133))) (node (node (lf 130303739125901) (lf 141298653020193) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629963) (lf 134149546344456) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727597867061) (lf 1044928581971279914) (lf 68727597867061) (lf 68727597867061)) (node (lf 8043735258429244735504) (lf 8781713122063677227050) (lf 8043735258429244735504) (lf 8043735258429244735504)))) (node (node (node (lf 42334217805837) (lf 9150503889449974857772) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 1458209) (lf 65424767508519) (lf 65424767508519)) (node (lf 122060287959238) (lf 9002650696090946486284) (lf 122060287959238) (lf 122060287959238)) (node (lf 115457138711701987074490430) (lf 130853293113386) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1286173) (lf 9372080995515052818484) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 97867944697898) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 8560181039900245147660) (lf 14967038111) (lf 14967038111)) (node (lf 3244331) (lf 137450900111482) (lf 3244331) (lf 3244331))) (node (node (lf 97318121824421) (lf 8855419052257054507084) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 801717708612796424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 138554371571884) (lf 9003083042754686468110) (lf 138554371571884) (lf 138554371571884)) (node (lf 3211625) (lf 9224281854147646013476) (lf 3211625) (lf 3211625))) (node (node (lf 25841409253391) (lf 1157552656710696968) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104501263) (lf 7231862342004387381256) (lf 52232104501263) (lf 52232104501263)) (node (lf 1684412239320891446) (lf 1107993270405742660) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 8855419025868775440412) (lf 1062958375656849478) (lf 8855419025868775440412) (lf 8855419025868775440412)))) (node (node (node (lf 43432789811215) (lf 9372080991117006307372) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 141298385502246) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 90169349013516) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 129755526299716) (lf 3219847) (lf 3219847))) (node (node (lf 999887088878043278) (lf 9298059835337991585850) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 466993) (lf 127555295256680) (lf 466993) (lf 466993)) (node (lf 2105565) (lf 1062930885450235918) (lf 2105565) (lf 2105565)) (node (lf 3440961) (lf 1126030759062093934) (lf 3440961) (lf 3440961))) (node (node (lf 8560118009301034107016) (lf 9372081009808703979598) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 8559928836122088685576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773255855) (lf 16509993078) (lf 140203773255855) (lf 140203773255855)) (node (lf 3506545) (lf 891810593894875174) (lf 3506545) (lf 3506545))) (node (node (lf 131404458746027) (lf 882782497342234636) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297862) (lf 7305676339897124077576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955257345633878072) (lf 1126029659147812972) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 9371729708147047514152) (lf 1099009162908434542) (lf 9371729708147047514152) (lf 9371729708147047514152)))) (node (node (node (lf 79724190736521) (lf 7896134300734210031662) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648923) (lf 97867541782564) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126021967399051418) (lf 891797398010511372) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3326221) (lf 135253487173706) (lf 3326221) (lf 3326221))) (node (node (lf 160532187676709) (lf 7600977402648716738632) (lf 160532187676709) (lf 160532187676709)) (node (lf 1459212463857270853) (lf 1157552660871446598) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361843598065704) (lf 135249460641806) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457353) (lf 8707628904894762926116) (lf 3457353) (lf 3457353))) (node (node (lf 59926672416811) (lf 9371927891819419615318) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 1062930885047582728) (lf 1679437) (lf 1679437)) (node (lf 132507192074417) (lf 1044925283436396580) (lf 132507192074417) (lf 132507192074417)) (node (lf 3244411) (lf 1071954579258458154) (lf 3244411) (lf 3244411))) (node (node (lf 11879702701) (lf 1157532865903755278) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1125997772505301000) (lf 14027432137) (lf 14027432137)) (node (lf 13946297033705294348346) (lf 16375824500) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 9371846801737359360040) (lf 8781713137456840015942) (lf 9371846801737359360040) (lf 9371846801737359360040)))))) (node (node (node (node (node (lf 1220745) (lf 9150539916047970631720) (lf 9076861044835752968266) (lf 1220745)) (node (lf 11879686289) (lf 1157555955648282638) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 9076680864566774104072) (lf 16174948497) (lf 16174948497)) (node (lf 139105067032763) (lf 11946721316) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674638256168252850316) (lf 9150539919346505515054) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610987) (lf 909817293339967524) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869853) (lf 801730903020961804) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 130857722298476) (lf 3326223) (lf 3326223))) (node (node (lf 98967590600869) (lf 7896134315027861192776) (lf 98967590600869) (lf 98967590600869)) (node (lf 13758963909) (lf 1157562556476244038) (lf 13758963909) (lf 13758963909)) (node (lf 136355079848104) (lf 7231871352502177021966) (lf 136355079848104) (lf 136355079848104)) (node (lf 3244363) (lf 882803394505900068) (lf 3244363) (lf 3244363))) (node (node (lf 59926403964941) (lf 9372062999808240975958) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458688525) (lf 10335879176) (lf 51132458688525) (lf 51132458688525)) (node (lf 9445818464106941382832) (lf 97867676155942) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3506557) (lf 8781532978078582079530) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1188989886728962057) (lf 8855220876281263800364) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 101716973740197) (lf 141303217291374) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716052) (lf 9003083039456151584776) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9445872513900345131196) (lf 129753513033766) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878685320454292) (lf 9298077846437966217268) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685107381) (lf 1157532867514368038) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 1044932979480920076) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 97867944640554) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 9372026963314640552008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 1157559260625666158) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 8781532962685419290638) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473761) (lf 7453376408669798318116) (lf 3473761) (lf 3473761))) (node (node (lf 8707709976289488486564) (lf 141303619682337) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 97866870751240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1675405039931916340) (lf 108863597740102) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 9371864807339775852568) (lf 9224480015829785559082) (lf 9371864807339775852568) (lf 9371864807339775852568)))) (node (node (node (lf 11611021453) (lf 9298086849239174463532) (lf 11611021453) (lf 11611021453)) (node (lf 135802505322663) (lf 15570575464) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 765693309909024780) (lf 5973401685) (lf 5973401685)) (node (lf 9445881518900173848766) (lf 13289013318) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 103914386186389) (lf 7896134305132256542774) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341855) (lf 1157552658992398378) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 9224281840953506480140) (lf 761945) (lf 761945)) (node (lf 3375413) (lf 1126007669317910596) (lf 3375413) (lf 3375413))) (node (node (lf 128104984289447) (lf 9372062994310682837068) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 8707493781512778776584) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856929839) (lf 11007066148) (lf 62129856929839) (lf 62129856929839)) (node (lf 3309933) (lf 9224434976534976888868) (lf 3309933) (lf 3309933))) (node (node (lf 61026049777679) (lf 639588115115261964) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 9002749773083725561864) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783927) (lf 1098987170662613062) (lf 17114783927) (lf 17114783927)) (node (lf 9298077834343338311710) (lf 1044946176170590282) (lf 9298077834343338311710) (lf 9298077834343338311710)))) (node (node (node (lf 113811198828687) (lf 7896026214343152943150) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622761) (lf 141302814687336) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 108861046964236) (lf 67626206978123) (lf 67626206978123)) (node (lf 3449251) (lf 111063962566726) (lf 3449251) (lf 3449251))) (node (node (lf 270361) (lf 8855364999165921312826) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 141303754408054) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 90169483231246) (lf 2105553) (lf 2105553)) (node (lf 3178821) (lf 801732004143218724) (lf 3178821) (lf 3178821))) (node (node (lf 1342130966160048171) (lf 9150566961834990714964) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 58829979623499) (lf 9224011622776840503304) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654017433774) (lf 108861987127366) (lf 139654017433774) (lf 139654017433774)) (node (lf 3252619) (lf 1098976176754294822) (lf 3252619) (lf 3252619))) (node (node (lf 8781505959783715651750) (lf 1157554856002420748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465225) (lf 9002776794681489833992) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812360920) (lf 1126035156705951862) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 7379535391378320605224) (lf 9224263857341322543172) (lf 7379535391378320605224) (lf 7379535391378320605224))))) (node (node (node (node (lf 1351821) (lf 9371909852132142661672) (lf 9224444023316650246252) (lf 1351821)) (node (lf 16174686353) (lf 1319060) (lf 16174686353) (lf 16174686353)) (node (lf 745559) (lf 8707754990291166740488) (lf 745559) (lf 745559)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701))) (node (node (lf 99516339658901) (lf 9371909855430677545006) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001260044443) (lf 1157554857613033508) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 8781388846397831544844) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 134156391448686) (lf 3522833) (lf 3522833))) (node (node (lf 161631296618535) (lf 7896161336625625464904) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 1157559258209747018) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 8560054940210190172174) (lf 7315742795) (lf 7315742795)) (node (lf 3457357) (lf 1071954578855804964) (lf 3457357) (lf 3457357))) (node (node (lf 97318390292645) (lf 9298276025712291807322) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 11946491912) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007219) (lf 1044926382948024358) (lf 2007219) (lf 2007219)) (node (lf 3506559) (lf 8560181056392919564330) (lf 3506559) (lf 3506559)))) (node (node (node (lf 110511187435657) (lf 9297978762848117375020) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702322573461) (lf 141304022597754) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 666610819571761164) (lf 1761367) (lf 1761367)) (node (lf 69827243729007) (lf 137450094542886) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407194837147) (lf 9298113875234985246772) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 1157554857747251238) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1107983374264221708) (lf 8523603999) (lf 8523603999)) (node (lf 3227943) (lf 1098971777902477354) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128485) (lf 8855365009061525962828) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 1157562559563251828) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749316948012) (lf 9224281842053018107918) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162467) (lf 9076689887159191650340) (lf 3162467) (lf 3162467))) (node (node (lf 8707709976289488437388) (lf 747672313591545864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1044919785072951304) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 130853830295662) (lf 2023543) (lf 2023543)) (node (lf 9372026936926361485336) (lf 1062957276145221700) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 112711552868493) (lf 8855419034664868462636) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287311014) (lf 16375881844) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901705) (lf 1044916486806503436) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 15973367918) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939724) (lf 9371909859828724056118) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 1157560355573907498) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 9003083041655174840332) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359035) (lf 1126010967852793930) (lf 3359035) (lf 3359035))) (node (node (lf 128104447385737) (lf 9150548944137946316878) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 9224002615577585745928) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324303) (lf 13154549828) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 9076897052742051069988) (lf 3285391) (lf 3285391))) (node (node (lf 131403519221931) (lf 738667307118895116) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717255) (lf 7231871349203642138632) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 1071967771921596490) (lf 2039929) (lf 2039929)) (node (lf 8855211866882985787432) (lf 1107996570953891914) (lf 8855211866882985787432) (lf 8855211866882985787432)))) (node (node (node (lf 927837191354318991) (lf 7600959373956556062766) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 141303754211446) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 130851279847436) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 134153707094086) (lf 3178761) (lf 3178761))) (node (node (lf 1319065) (lf 9371909862027747311674) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 1157552660737228868) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 107761669537806) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 9002758795676143108132) (lf 3342661) (lf 3342661))) (node (node (lf 102266259734699) (lf 9372026969911710318676) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486246157188956235) (lf 747678911131074568) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129856946225) (lf 135250266194038) (lf 62129856946225) (lf 62129856946225)) (node (lf 3424633) (lf 9224434977634488516646) (lf 3424633) (lf 3424633))) (node (node (lf 8781505959233624260750) (lf 1157562552583929868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 891810591881609224) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979483) (lf 1458330) (lf 69827377979483) (lf 69827377979483)) (node (lf 9297996775047603634216) (lf 8781713136357328388164) (lf 9297996775047603634216) (lf 9297996775047603634216))))) (node (node (node (node (lf 1613989) (lf 9371927866530652176424) (lf 1613989) (lf 1613989)) (node (lf 12550856883) (lf 90169885884449) (lf 12550856883) (lf 12550856883)) (node (lf 7852499029) (lf 9224263824355973709832) (lf 7852499029) (lf 7852499029)) (node (lf 68727329366109) (lf 135250937036836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147990677) (lf 9150666020136072118318) (lf 12147990677) (lf 12147990677)) (node (lf 4094124061) (lf 1125990077601628196) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 7231871351402665394188) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 137455329034356) (lf 3391773) (lf 3391773))) (node (node (lf 100067236446375) (lf 8043744296414825070664) (lf 100067236446375) (lf 100067236446375)) (node (lf 179225630408775) (lf 1157555961688080488) (lf 179225630408775) (lf 179225630408775)) (node (lf 7449960491) (lf 9076563774274997141518) (lf 7449960491) (lf 7449960491)) (node (lf 3277139) (lf 7305793448880598712356) (lf 3277139) (lf 3277139))) (node (node (lf 130303739125925) (lf 9372081028500401651824) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 127552476479496) (lf 114912724082829) (lf 114912724082829)) (node (lf 137455464251570) (lf 882798995385647146) (lf 137455464251570) (lf 137455464251570)) (node (lf 9371765723749927010320) (lf 8781559999676346351658) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 1155085) (lf 7600977387255553949740) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 11408850977) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667591) (lf 7231763265011608305676) (lf 7986667591) (lf 7986667591)) (node (lf 69826975227967) (lf 111062083518506) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 119857371906203) (lf 9298239976024551850036) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091037) (lf 1157559255793827878) (lf 16980091037) (lf 16980091037)) (node (lf 14967070879) (lf 8781532961585907662860) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 108863597789254) (lf 3522857) (lf 3522857))) (node (node (lf 57728185999369) (lf 9298113888429124780108) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 76974940848136) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554573168844) (lf 9003074035555431710734) (lf 138554573168844) (lf 138554573168844)) (node (lf 3309923) (lf 8781559996377811468324) (lf 3309923) (lf 3309923))) (node (node (lf 61026184060971) (lf 1157532865501102088) (lf 61026184060971) (lf 61026184060971)) (node (lf 43435743043599) (lf 1125984578365767688) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975031351) (lf 1044942875622441028) (lf 69826975031351) (lf 69826975031351)) (node (lf 9371783744745506291740) (lf 1126007670928523332) (lf 9371783744745506291740) (lf 9371783744745506291740)))) (node (node (node (lf 918828892453732493) (lf 9372026947921477763116) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639465) (lf 17249026170) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 1107966881589805068) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 108864805060676) (lf 2105593) (lf 2105593))) (node (node (lf 10551960982613844549646) (lf 9372062982216054931510) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 111062620840010) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 765693310043242510) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 1126029659550466156) (lf 3350935) (lf 3350935))) (node (node (lf 8560081976655523119240) (lf 9150666037728258162766) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 801718808124440584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584176538449985582) (lf 15838904428) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441009) (lf 8781415882289246978086) (lf 3441009) (lf 3441009))) (node (node (lf 96218744414351) (lf 97865930383372) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 9224119709167897591816) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306077753) (lf 1099005862360285288) (lf 66528306077753) (lf 66528306077753)) (node (lf 8855220874082240544808) (lf 1071986465632534636) (lf 8855220874082240544808) (lf 8855220874082240544808)))) (node (node (node (lf 82209907429036952849072140) (lf 9371846805035894243374) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1414197357364871227) (lf 1157516374705487908) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 138003407790235) (lf 738675010679635980) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178765) (lf 129755928952906) (lf 3178765) (lf 3178765))) (node (node (lf 1315079681447624741) (lf 9298239979323086733370) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 1157560357318737988) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098120) (lf 129751902421006) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260743) (lf 7231889378995314442276) (lf 3260743) (lf 3260743))) (node (node (lf 12483674283) (lf 8855419057754612645974) (lf 12483674283) (lf 12483674283)) (node (lf 13826097355) (lf 891794099207192584) (lf 13826097355) (lf 13826097355)) (node (lf 111225898279994892218925104) (lf 882795696850763812) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539321) (lf 909824992672825386) (lf 3539321) (lf 3539321))) (node (node (lf 7583703085) (lf 1157518572252381198) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 1071954576976756744) (lf 14027448521) (lf 14027448521)) (node (lf 69827243630651) (lf 15570518120) (lf 69827243630651) (lf 69827243630651)) (node (lf 7896107275837910876200) (lf 8707773038774536716358) (lf 7896107275837910876200) (lf 7896107275837910876200))))) (node (node (node (node (lf 40133852274697) (lf 9372062974519473537064) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299813) (lf 141300398719044) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 9224281838754483224584) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792886373586534460) (lf 107763280150566) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 954862087519273109) (lf 9372080992216517935150) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107765) (lf 97867675254817) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 9224137725765430362124) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 882795697253416996) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 9371909869724328706120) (lf 1384489) (lf 1384489)) (node (lf 117661570236615) (lf 1157555961956515948) (lf 117661570236615) (lf 117661570236615)) (node (lf 1941613) (lf 1062947378124652558) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 8781532974780047196196) (lf 3359067) (lf 3359067))) (node (node (lf 130304007577765) (lf 141300398063649) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 135249057988616) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 1062942980480794666) (lf 66528305913909) (lf 66528305913909)) (node (lf 9372026932528314974224) (lf 9224434979833511772202) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 1206988891270283277) (lf 9298077842039919706156) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 65425170161703) (lf 1458337) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830153943) (lf 9224011624975863758860) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204578824415) (lf 134151828045866) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1279072875734892573) (lf 8855337975369133785142) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8523341883) (lf 141299190939690) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 8707754992490189996044) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 891820488694218820) (lf 3309867) (lf 3309867))) (node (node (lf 101716168335525) (lf 9298140910026889052236) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 7231754255613330292744) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135039063399170220) (lf 9224443971639603740686) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3228009) (lf 8781695104366632828964) (lf 3228009) (lf 3228009))) (node (node (lf 61026049810471) (lf 1157554855733985288) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 7305649318299359805448) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684415537855774774) (lf 1126007668915257412) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 9298239962830412316700) (lf 1071965574911606854) (lf 9298239962830412316700) (lf 9298239962830412316700)))) (node (node (node (lf 43433863553039) (lf 7600869301964008489006) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 11946639393) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 91268860657676) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 130855037943876) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609754) (lf 9371846811632964010042) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788214909369626001440) (lf 141302814883944) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 1071938084704993294) (lf 1810593) (lf 1810593)) (node (lf 3473729) (lf 1108019659087462516) (lf 3473729) (lf 3473729))) (node (node (lf 1400875) (lf 8855401042256591503444) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 8707502788712033533960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139654084813006) (lf 16778428538) (lf 139654084813006) (lf 139654084813006)) (node (lf 3539313) (lf 909824992404389926) (lf 3539313) (lf 3539313))) (node (node (lf 131403384971407) (lf 882794047046451212) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 7453250292487068925960) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775456473) (lf 1099009160895168622) (lf 136905775456473) (lf 136905775456473)) (node (lf 7379517376979811090472) (lf 1108016362163191918) (lf 7379517376979811090472) (lf 7379517376979811090472)))) (node (node (node (lf 97316511015049) (lf 8855364992568851546158) (lf 97316511015049) (lf 97316511015049)) (node (lf 103916399583387) (lf 141299190890532) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020867820175514) (lf 1044919785341386764) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162383) (lf 137452510462026) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 8855355999663247949896) (lf 99517413531813) (lf 99517413531813)) (node (lf 178125984563269) (lf 1157554859894734918) (lf 178125984563269) (lf 178125984563269)) (node (lf 132506789159081) (lf 137448483930126) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490121) (lf 8781415881189735350308) (lf 3490121) (lf 3490121))) (node (node (lf 33538124898341) (lf 9150666042126304673878) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162635) (lf 1071938084302340104) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057856721) (lf 1062939681945911332) (lf 132507057856721) (lf 132507057856721)) (node (lf 3277179) (lf 1098976177022730282) (lf 3277179) (lf 3277179))) (node (node (lf 11879702697) (lf 1157533965415399438) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 7305793433487435923464) (lf 16174948557) (lf 16174948557)) (node (lf 13946306040904549089338) (lf 16510042230) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 9371864816135868874792) (lf 9224434995226674561094) (lf 9371864816135868874792) (lf 9371864816135868874792)))))) (node (node (node (node (node (lf 1351817) (lf 8043744278822639026216) (lf 9224434997425697816650) (lf 1351817)) (node (lf 16174686381) (lf 1157559254183215118) (lf 16174686381) (lf 16174686381)) (node (lf 6107619413) (lf 9224254817156718952456) (lf 6107619413) (lf 6107619413)) (node (lf 17114816699) (lf 107763145932836) (lf 17114816699) (lf 17114816699))) (node (node (lf 7674638256168252850312) (lf 9298113871936450363438) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001528610971) (lf 1157536165915082788) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820749) (lf 7231862344203410636812) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 134156257230956) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 8855365006862502707272) (lf 1368103) (lf 1368103)) (node (lf 14295834821) (lf 1157552661139882058) (lf 14295834821) (lf 14295834821)) (node (lf 1117024664621220008) (lf 801734201690112014) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260747) (lf 891810593760657444) (lf 3260747) (lf 3260747))) (node (node (lf 33538124849165) (lf 9372081014206750490710) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710733) (lf 90169080578056) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445818463007429755056) (lf 882796796362391590) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3383707) (lf 9076680883258471776298) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11342585993) (lf 9297942734051098345516) (lf 11342585993) (lf 11342585993)) (node (lf 101716973740181) (lf 134150351650849) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070629994644) (lf 9224443968341068857352) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445872513900345000124) (lf 130853024677926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878685320454280) (lf 9371864822732938641460) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107373) (lf 1157533967026012198) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 1062947377990434828) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 882798995788300330) (lf 3326245) (lf 3326245))) (node (node (lf 26940786663433) (lf 9298276015816687157320) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 1157560360137310318) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 9224263827654508593166) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490145) (lf 8707755005684329529380) (lf 3490145) (lf 3490145))) (node (node (lf 8707655931444491223180) (lf 141303753916449) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 882790198487318536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1675407238955171892) (lf 111062620995658) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 9371873814539030609944) (lf 891820490304831556) (lf 9371873814539030609944) (lf 9371873814539030609944)))) (node (node (node (lf 13758505101) (lf 9371873825534146887724) (lf 13758505101) (lf 13758505101)) (node (lf 855785096552530086) (lf 17248878696) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8120901719) (lf 97866468130828) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 13557448778) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 9150512902146787754038) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325111) (lf 1157554858015686698) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 9003056020057410568204) (lf 761937) (lf 761937)) (node (lf 3391797) (lf 909835986715361350) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335497) (lf 9372081008709192351820) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 8781280757807751200776) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574799) (lf 11141283878) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342701) (lf 9003083054849314373668) (lf 3342701) (lf 3342701))) (node (node (lf 91277957943850287122137102) (lf 639588121557712908) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 9224110701968642834440) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577650871) (lf 1107994369917370438) (lf 16577650871) (lf 16577650871)) (node (lf 8043735266125826129950) (lf 1062960574680105034) (lf 8043735266125826129950) (lf 8043735266125826129950)))) (node (node (node (lf 95668115996815) (lf 9150404811357684154414) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622837) (lf 141303083122796) (lf 16711622837) (lf 16711622837)) (node (lf 6376087627) (lf 111060070252556) (lf 6376087627) (lf 6376087627)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023))) (node (node (lf 270353) (lf 8043744288718243676218) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 141304022843514) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 91268994875406) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195205) (lf 7231871364596804927524) (lf 3195205) (lf 3195205))) (node (node (lf 1342130966965354539) (lf 9298140914424935563348) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12175328519692063703115) (lf 9933225992) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1974385) (lf 129752708055148) (lf 1974385) (lf 1974385)) (node (lf 3277175) (lf 7305793449980110340134) (lf 3277175) (lf 3277175))) (node (node (lf 8781442908838841073806) (lf 1157555955514064908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965263) (lf 9076563770976462258184) (lf 7583965263) (lf 7583965263)) (node (lf 9445854497302812229816) (lf 11007115300) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 8043618178033072422952) (lf 8707773037675025088580) (lf 8043618178033072422952) (lf 8043618178033072422952))))) (node (node (node (node (lf 1613965) (lf 8855419032465845207080) (lf 1613965) (lf 1613965)) (node (lf 102816619602099) (lf 2105492) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505596500) (lf 8781541966586139164680) (lf 185823505596500) (lf 185823505596500)) (node (lf 68727732084845) (lf 129753378816036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117108525703317) (lf 8855419035764380090414) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150620029098) (lf 1157555957124677668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 9002749775282748817420) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 135255903092846) (lf 3408153) (lf 3408153))) (node (node (lf 161631833489447) (lf 8855392028460266979400) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 1157560357721391178) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 8707628892800135020558) (lf 7315742763) (lf 7315742763)) (node (lf 3490125) (lf 1098976176620077092) (lf 3490125) (lf 3490125))) (node (node (lf 130304007577771) (lf 9372063002007264231514) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 107761266884616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056439) (lf 1107976777731325990) (lf 2056439) (lf 2056439)) (node (lf 7527046280379342618640) (lf 8707755008982864412714) (lf 7527046280379342618640) (lf 7527046280379342618640)))) (node (node (node (lf 110512261177481) (lf 9371765739143089799212) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702591025317) (lf 1319066) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986683991) (lf 78074720927756) (lf 7986683991) (lf 7986683991)) (node (lf 69827243728991) (lf 11946770474) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120409073885339) (lf 9298122882434240004148) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 1071947978161569825) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 1125997772773736460) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 1107978977157234730) (lf 3309863) (lf 3309863))) (node (node (lf 31338833158153) (lf 9298086866831360507980) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 1157562559697469558) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944845393964) (lf 8707908115977032499214) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3195235) (lf 9224263839749136498724) (lf 3195235) (lf 3195235))) (node (node (lf 1433647) (lf 1157516372826439688) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1062934183582466056) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827109511255) (lf 135251876806774) (lf 69827109511255) (lf 69827109511255)) (node (lf 9372062965723380514840) (lf 1071964475399979076) (lf 9372062965723380514840) (lf 9372062965723380514840)))) (node (node (node (lf 11611119757) (lf 9298140892434703007788) (lf 11611119757) (lf 11611119757)) (node (lf 3825655861) (lf 17248977012) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 1062930885316018188) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 16376021108) (lf 1056881) (lf 1056881))) (node (node (lf 8117414157133615890572) (lf 8855419040162426601526) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 1157562554597195818) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 9224443970540092112908) (lf 1827037) (lf 1827037)) (node (lf 3391803) (lf 1126027460527210600) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160329) (lf 9298122896727891165262) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 666610819303325704) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 13288767558) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309935) (lf 9224471005331995918372) (lf 3309935) (lf 3309935))) (node (node (lf 97318524477583) (lf 1157515273583230988) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 7305658325498614562824) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393833) (lf 1107996568940625994) (lf 66528440393833) (lf 66528440393833)) (node (lf 7379481348182792060968) (lf 1126010969463406666) (lf 7379481348182792060968) (lf 7379481348182792060968)))) (node (node (node (lf 113261375897743) (lf 8855337970971087274030) (lf 113261375897743) (lf 113261375897743)) (node (lf 1531963) (lf 137449289236513) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 134149814779916) (lf 138003542139035) (lf 138003542139035)) (node (lf 3211529) (lf 135253218738246) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 8855419042361449857082) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 1157554859760517188) (lf 2105529) (lf 2105529)) (node (lf 66528037642281) (lf 108861181181966) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 9076545771971115532324) (lf 3162439) (lf 3162439))) (node (node (lf 102266259734699) (lf 9298276022413756923988) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486246157188972619) (lf 765693309640589320) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 111225898279995991999184976) (lf 137449289449594) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3449251) (lf 9224443984833743274022) (lf 3449251) (lf 3449251))) (node (node (lf 3288719405) (lf 141297177444366) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 909824990391123976) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979451) (lf 13154598980) (lf 69827377979451) (lf 69827377979451)) (node (lf 9371783751342576058408) (lf 9224434994127162933316) (lf 9371783751342576058408) (lf 9371783751342576058408))))) (node (node (node (node (lf 882795696851353736) (lf 9298239969427482083368) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 102266796671155) (lf 93469294100522) (lf 102266796671155) (lf 102266796671155)) (node (lf 7852433477) (lf 8707773004689676255240) (lf 7852433477) (lf 7852433477)) (node (lf 68727329366077) (lf 137449960325156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474325) (lf 9298239972726016966702) (lf 14295474325) (lf 14295474325)) (node (lf 8389107771) (lf 1157562554194542628) (lf 8389107771) (lf 8389107771)) (node (lf 14832804045) (lf 801734201555894284) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 137455463252086) (lf 3473693) (lf 3473693))) (node (node (lf 11678318759) (lf 8855401035659521736776) (lf 11678318759) (lf 11678318759)) (node (lf 179226167279687) (lf 1157559260223012968) (lf 179226167279687) (lf 179226167279687)) (node (lf 8255266891) (lf 9224137726864941989902) (lf 8255266891) (lf 8255266891)) (node (lf 3293523) (lf 7453367401470543560740) (lf 3293523) (lf 3293523))) (node (node (lf 103915460059277) (lf 9372081032898448162936) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 129751499767816) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 891806194640404522) (lf 2007157) (lf 2007157)) (node (lf 9371783738148436525072) (lf 9076707904856236048426) (lf 9371783738148436525072) (lf 9371783738148436525072)))) (node (node (node (lf 24740957921293) (lf 8043699245025388494892) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424645268) (lf 11409563690) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 7453124193896525578252) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711704186634747998) (lf 127554758180906) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 119859250954395) (lf 9372026952319524274228) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341815) (lf 1157560355305472038) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 9076680866765797359628) (lf 14967038159) (lf 14967038159)) (node (lf 3162411) (lf 127555295461480) (lf 3162411) (lf 3162411))) (node (node (lf 89464347826477860678582280) (lf 9371900864724097204300) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 693631317555904520) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554573168812) (lf 9076861011850404134926) (lf 138554573168812) (lf 138554573168812)) (node (lf 3342691) (lf 9002920925262728740900) (lf 3342691) (lf 3342691))) (node (node (lf 26941189316623) (lf 1157533965012746248) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271330891) (lf 6272631650169745866760) (lf 61029271330891) (lf 61029271330891)) (node (lf 1684415537923154006) (lf 1071964473386713156) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 9371864809538799108124) (lf 909835988325974086) (lf 9371864809538799108124) (lf 9371864809538799108124)))) (node (node (node (lf 1171471) (lf 9298276000423524368428) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 90170288537633) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 1125981280099319820) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 111063828348996) (lf 2105585) (lf 2105585))) (node (node (lf 105014032031887) (lf 9372080996614564446262) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 141300801617994) (lf 17114325167) (lf 17114325167)) (node (lf 1810649) (lf 97866468147214) (lf 1810649) (lf 1810649)) (node (lf 3375425) (lf 1099009161297821806) (lf 3375425) (lf 3375425))) (node (node (lf 8560118005452542083208) (lf 9298239990318203011150) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 7231763262812585050120) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 15973122158) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457393) (lf 9224137740059081523238) (lf 3457393) (lf 3457393))) (node (node (lf 131403384971431) (lf 97865931169804) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491847) (lf 801734201287458824) (lf 131406606491847) (lf 131406606491847)) (node (lf 113643749955258445950812216) (lf 1126027460124557416) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 9150368779262130241576) (lf 1108015262651564140) (lf 9150368779262130241576) (lf 9150368779262130241576)))) (node (node (node (lf 82209907429036952849072136) (lf 8043699246124900122670) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11585104751533025091626) (lf 1157518573728776228) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1126021967399051466) (lf 97866870784012) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244301) (lf 130855440597066) (lf 3244301) (lf 3244301))) (node (node (lf 160531650773029) (lf 9298276008120105762874) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 1157562556342026308) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098088) (lf 130851414065166) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293511) (lf 7305676355290286866468) (lf 3293511) (lf 3293511))) (node (node (lf 1417261) (lf 9150566962934502342742) (lf 1417261) (lf 1417261)) (node (lf 14631403723) (lf 909808497716707336) (lf 14631403723) (lf 14631403723)) (node (lf 132507192107241) (lf 891802896105521188) (lf 132507192107241) (lf 132507192107241)) (node (lf 3187075) (lf 1044932981494186026) (lf 3187075) (lf 3187075))) (node (node (lf 7583703081) (lf 141299190710286) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 1098976174741028872) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 15838953580) (lf 69827243499579) (lf 69827243499579)) (node (lf 8043681228427855724584) (lf 9224281872839343685702) (lf 8043681228427855724584) (lf 8043681228427855724584))))) (node (node (node (node (lf 40134926016521) (lf 9372080988917983051816) (lf 40134926016521) (lf 40134926016521)) (node (lf 1387141674337476644) (lf 141300532936774) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 134704470204565) (lf 9224416946743304585224) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245805) (lf 108862791794726) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1261056277933719577) (lf 9371765743541136310324) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094009373) (lf 97867676000294) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 882803392895287308) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 891802896508174372) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 8855419050058031251528) (lf 26940786663461) (lf 26940786663461)) (node (lf 13826064583) (lf 1157559260491448428) (lf 13826064583) (lf 13826064583)) (node (lf 68727060930667) (lf 1071954577379409934) (lf 68727060930667) (lf 68727060930667)) (node (lf 3318163) (lf 9002893903664964468772) (lf 3318163) (lf 3318163))) (node (node (lf 130304812884133) (lf 141300800765985) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 137448081276936) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727329169461) (lf 1107978976754581546) (lf 68727329169461) (lf 68727329169461)) (node (lf 9372062961325334003728) (lf 9003083058147849257002) (lf 9372062961325334003728) (lf 9372062961325334003728)))) (node (node (node (lf 1207006484530069517) (lf 9371864818334892130348) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 101717107957927) (lf 2105522) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254427492550) (lf 9933258764) (lf 135254427492550) (lf 135254427492550)) (node (lf 9445881521099734106302) (lf 135251339690026) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10478164998020239958028) (lf 9150485880549023481910) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228309039) (lf 1157532867782803498) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 8781541968785162420236) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 1062957274534608964) (lf 3326251) (lf 3326251))) (node (node (lf 92919941079177) (lf 9298239989218691383372) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 7305541231908302716936) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 9224470993237368012814) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 9224416962136467374116) (lf 3309929) (lf 3309929))) (node (node (lf 34637770743823) (lf 1157555955245629448) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 7453223270889304653832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114800375) (lf 1044943975134068806) (lf 17114800375) (lf 17114800375)) (node (lf 9372026939125384740892) (lf 1098987172675878982) (lf 9372026939125384740892) (lf 9372026939125384740892)))) (node (node (node (lf 1216014783430656015) (lf 7822230230848925761582) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639145) (lf 11946639489) (lf 12416639145) (lf 12416639145)) (node (lf 9150562459341049888920) (lf 93467883945996) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3318163) (lf 134153572876356) (lf 3318163) (lf 3318163))) (node (node (lf 999903581619609742) (lf 8043699252721969889338) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564861) (lf 141303083319404) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 1107966881724022798) (lf 1777873) (lf 1777873)) (node (lf 3506497) (lf 1126034057596977268) (lf 3506497) (lf 3506497))) (node (node (lf 32438747504683) (lf 9150548947436481200212) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443753096) (lf 8781289765007005958152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139654084812974) (lf 90170289455140) (lf 139654084812974) (lf 139654084812974)) (node (lf 3178869) (lf 1044932981225750566) (lf 3178869) (lf 3178869))) (node (node (lf 105015105872015) (lf 1157532865769537548) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 8560054936911655288840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905775456441) (lf 1126030758659440750) (lf 136905775456441) (lf 136905775456441)) (node (lf 8855256902879259574312) (lf 1126030760672706670) (lf 8855256902879259574312) (lf 8855256902879259574312)))) (node (node (node (lf 114908697059465) (lf 9150512897748741242926) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001394393259) (lf 1157532867380150308) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967331803290) (lf 1098962980869931020) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 130857453863016) (lf 3211535) (lf 3211535))) (node (node (lf 11611218085) (lf 9150503904843137646664) (lf 11611218085) (lf 11611218085)) (node (lf 178126521434181) (lf 1157555959406379078) (lf 178126521434181) (lf 178126521434181)) (node (lf 136355549880520) (lf 1107970180258906126) (lf 136355549880520) (lf 136355549880520)) (node (lf 3539273) (lf 9002776810074652622884) (lf 3539273) (lf 3539273))) (node (node (lf 24741897609229) (lf 9298239994716249522262) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 1098959682066612232) (lf 59928551710789) (lf 59928551710789)) (node (lf 9445818464107210014928) (lf 1098968478964940836) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3375485) (lf 1107983376277487658) (lf 3375485) (lf 3375485))) (node (node (lf 11879702673) (lf 1157536164438687758) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 7453367386077380771848) (lf 14027432081) (lf 14027432081)) (node (lf 17114833147) (lf 16778477690) (lf 17114833147) (lf 17114833147)) (node (lf 7896134297435675148328) (lf 9224444002425929318470) (lf 7896134297435675148328) (lf 7896134297435675148328)))))) (node (node (node (node (node (lf 1613961) (lf 8855401018067335692328) (lf 9224444004624952574026) (lf 1613961)) (node (lf 11879653521) (lf 1157560353694859278) (lf 11879653521) (lf 11879653521)) (node (lf 712789) (lf 7453376393276635529224) (lf 712789) (lf 712789)) (node (lf 16846119099) (lf 108862657576996) (lf 16846119099) (lf 16846119099))) (node (node (lf 7674638256168252833928) (lf 9371900848231422787630) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816351084699) (lf 1044925280483049505) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 7305649320498383061004) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 135255768875116) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 9150512912042392404040) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295867589) (lf 1157554860163170378) (lf 14295867589) (lf 14295867589)) (node (lf 7449976939) (lf 7231889366900686536718) (lf 7449976939) (lf 7449976939)) (node (lf 3293515) (lf 909824992270172196) (lf 3293515) (lf 3293515))) (node (node (lf 59926403915789) (lf 9150666044325327929434) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 91268592222216) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 891803995617148966) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 9224254835848416624682) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13490069641) (lf 9371729710346070769708) (lf 13490069641) (lf 13490069641)) (node (lf 103915996995749) (lf 141303619944564) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269653250196) (lf 9224470989938833129480) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872510601273245884) (lf 134151559610406) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7969822190145161560200) (lf 8855364995867386429492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107357) (lf 1157536166049300518) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 1071954577245192204) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 891806195043057706) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 9372062992111659581512) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 1157562559160598638) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314408012) (lf 8781559984283183562766) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3514795) (lf 8781541981979301953572) (lf 3514795) (lf 3514795))) (node (node (lf 8707709976289488486540) (lf 141297177395208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 891797397742075912) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549845) (lf 127555295412328) (lf 16980549845) (lf 16980549845)) (node (lf 9298113859841822457880) (lf 909834888814346308) (lf 9298113859841822457880) (lf 9298113859841822457880)))) (node (node (node (lf 95118293082253) (lf 9298113870836938735660) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925158) (lf 17248911468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 891794099475628044) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 15570714728) (lf 1056895) (lf 1056895))) (node (node (lf 121508719730837) (lf 9150539923744552026166) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325103) (lf 1157555957527330858) (lf 12819325103) (lf 12819325103)) (node (lf 729169) (lf 9076842996352382992396) (lf 729169) (lf 729169)) (node (lf 3424565) (lf 1062958374046236742) (lf 3424565) (lf 3424565))) (node (node (lf 128105521160359) (lf 8043744299713359953998) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 9002641686692668473352) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574767) (lf 11409719338) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211631) (lf 9076870031144286797860) (lf 3211631) (lf 3211631))) (node (node (lf 97318524510375) (lf 141297177427980) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 6272640657369000624136) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310192311) (lf 1126008768426885190) (lf 140204310192311) (lf 140204310192311)) (node (lf 9298239963929923944478) (lf 1071967773934862410) (lf 9298239963929923944478) (lf 9298239963929923944478)))) (node (node (node (lf 113260302041231) (lf 9297996778346138517550) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416524441) (lf 141303217340526) (lf 12416524441) (lf 12416524441)) (node (lf 8255135819) (lf 127552744914956) (lf 8255135819) (lf 8255135819)) (node (lf 3514795) (lf 129755660517446) (lf 3514795) (lf 3514795))) (node (node (lf 1319071) (lf 9150548933142830039098) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 1157533969039278148) (lf 1548465) (lf 1548465)) (node (lf 2900074) (lf 93468018163726) (lf 2900074) (lf 2900074)) (node (lf 3227973) (lf 7453232293481722200100) (lf 3227973) (lf 3227973))) (node (node (lf 1342130966965370923) (lf 9150666041026793046100) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486237360290627659) (lf 84672328564744) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129856946281) (lf 130852219682926) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342711) (lf 8560172046994641551398) (lf 3342711) (lf 3342711))) (node (node (lf 8781505959783715651726) (lf 1157559254048997388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 9224137723566407106568) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 11141333030) (lf 2056315) (lf 2056315)) (node (lf 8855274917277769089064) (lf 9076707919149887209540) (lf 8855274917277769089064) (lf 8855274917277769089064))))) (node (node (node (node (lf 1351829) (lf 9150566937645734903848) (lf 1351829) (lf 1351829)) (node (lf 12282405043) (lf 10335977505) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 9002902895471056437256) (lf 1744981) (lf 1744981)) (node (lf 68727732019293) (lf 130852890460196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12147957909) (lf 9150566940944269787182) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029082) (lf 1157559255659610148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 9224110704167666089996) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 137454926381166) (lf 3424537) (lf 3424537))) (node (node (lf 161631833538599) (lf 9298113886230101524552) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 1157562556744679498) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255299691) (lf 8781415869095107444750) (lf 8255299691) (lf 8255299691)) (node (lf 3457359) (lf 1107983375874834468) (lf 3457359) (lf 3457359))) (node (node (lf 103915460059301) (lf 9298276037806919712880) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 108860778528776) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 1125991176240840742) (lf 2023603) (lf 2023603)) (node (lf 8855211853688846254096) (lf 8781541985277836836906) (lf 8855211853688846254096) (lf 8855211853688846254096)))) (node (node (node (lf 110512261243017) (lf 9371783753541599313964) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936804533563976614036) (lf 2105498) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376054855) (lf 6272532573176966791180) (lf 6376054855) (lf 6376054855)) (node (lf 69827243663455) (lf 107763548586026) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 120409073901723) (lf 8855419039062914973748) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 1071947979437228070) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 8560172032700990390284) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 1125993375666749482) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999397) (lf 8043735291414593568844) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745223) (lf 5239505895649074839560) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057627309) (lf 9076842997451894620174) (lf 132507057627309) (lf 132507057627309)) (node (lf 3228003) (lf 8560199067492894195748) (lf 3228003) (lf 3228003))) (node (node (lf 26941189349415) (lf 1157518571849728008) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534087) (lf 1098962980601495560) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511223) (lf 137450900062330) (lf 69827109511223) (lf 69827109511223)) (node (lf 9372080980121890029592) (lf 1098986073164251204) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 13758734477) (lf 9371927868729675431980) (lf 13758734477) (lf 13758734477)) (node (lf 3825655849) (lf 16509747233) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 1071938084570775564) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 16510238838) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 9150666024534118629430) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 141300398964804) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 9224479999337111142412) (lf 1827033) (lf 1827033)) (node (lf 3440955) (lf 1071986464021921900) (lf 3440955) (lf 3440955))) (node (node (lf 6789194545579406164104) (lf 9371909873022863589454) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 78074452492296) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584177088541573166) (lf 13557203018) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3375473) (lf 9224480012531250675748) (lf 3375473) (lf 3375473))) (node (node (lf 131403519221927) (lf 1157516373094875148) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491851) (lf 8707610875103090622472) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528440295481) (lf 1126010967450140746) (lf 66528440295481) (lf 66528440295481)) (node (lf 7527055300772736909352) (lf 1071984266609279080) (lf 7527055300772736909352) (lf 7527055300772736909352)))) (node (node (node (lf 1187857) (lf 9150485876150976970798) (lf 1187857) (lf 1187857)) (node (lf 67624059232299) (lf 137449289293946) (lf 67624059232299) (lf 67624059232299)) (node (lf 122610245001371) (lf 135249326424076) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 137452242026566) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 9150566947541339553850) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 1157555959272161348) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 111060204470286) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 9224119724561060380708) (lf 3211591) (lf 3211591))) (node (node (lf 11678351531) (lf 9372062998708729348180) (lf 11678351531) (lf 11678351531)) (node (lf 120410416455883) (lf 97866468098056) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991998988336) (lf 747687708029403172) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3473785) (lf 882803394908553258) (lf 3473785) (lf 3473785))) (node (node (lf 3288719401) (lf 9529729038) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 1044932979212484616) (lf 7583965201) (lf 7583965201)) (node (lf 68727732002875) (lf 13288816710) (lf 68727732002875) (lf 68727732002875)) (node (lf 7527172394363048755240) (lf 9224444001326417690692) (lf 7527172394363048755240) (lf 7527172394363048755240))))) (node (node (node (node (lf 1122313) (lf 9372026945722454507560) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 141298653888554) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 8781559980984648679432) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 114852675792889672658288700) (lf 93469628776486) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117110136348821) (lf 9298276001523035996206) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 765703206922960934) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 7231889365801174908940) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 747687708432056356) (lf 3490077) (lf 3490077))) (node (node (lf 12215189671) (lf 9150548940839411433544) (lf 12215189671) (lf 12215189671)) (node (lf 179226167328839) (lf 1157560359734657128) (lf 179226167328839) (lf 179226167328839)) (node (lf 8255266859) (lf 882803393029505038) (lf 8255266859) (lf 8255266859)) (node (lf 3342675) (lf 8560172045895129923620) (lf 3342675) (lf 3342675))) (node (node (lf 130304812884139) (lf 141296371245064) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886871749) (lf 130851011411976) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867093) (lf 909820593149919274) (lf 68727597867093) (lf 68727597867093)) (node (lf 9371864802941729341456) (lf 9224281857446180896810) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 42334217707533) (lf 8855355984270085161004) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 17248370730) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101254) (lf 8781289767206029213708) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 115457138711704186097745982) (lf 129753781469226) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119859250970779) (lf 9372062981116543303732) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341807) (lf 1157562554328760358) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 9224254819355742208012) (lf 17114587351) (lf 17114587351)) (node (lf 3195179) (lf 129754318717036) (lf 3195179) (lf 3195179))) (node (node (lf 89464347826477860678565896) (lf 9298122895628379537484) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135164195684672269221896) (lf 6051162634893771505672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131957301805228) (lf 9224434964440348983310) (lf 131957301805228) (lf 131957301805228)) (node (lf 3178857) (lf 9076707901557701165092) (lf 3178857) (lf 3178857))) (node (node (lf 34637770743847) (lf 1157536164036034568) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556239) (lf 801730902752526344) (lf 61028197556239) (lf 61028197556239)) (node (lf 1684415537923153974) (lf 1098986071150985284) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 9298113862040845713436) (lf 1044943977147334726) (lf 9298113862040845713436) (lf 9298113862040845713436)))) (node (node (node (lf 25840603766799) (lf 9372062976718496792620) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 141298251284516) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 10335911948) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075))) (node (node (lf 122606218076303) (lf 8855337977568157040698) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 127555295051809) (lf 17114325151) (lf 17114325151)) (node (lf 1810641) (lf 909808498119360526) (lf 1810641) (lf 1810641)) (node (lf 3408193) (lf 1108016360552579182) (lf 3408193) (lf 3408193))) (node (node (lf 8560118009301034123400) (lf 9372062995410194464846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 7305550239107557474312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507191861423) (lf 16375775348) (lf 132507191861423) (lf 132507191861423)) (node (lf 3482023) (lf 882803394640117798) (lf 3482023) (lf 3482023))) (node (node (lf 105015105904783) (lf 141299190693900) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 7231889363602151653384) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445145505848) (lf 1071986463619268716) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 9297942731852075089960) (lf 1126029661161078892) (lf 9297942731852075089960) (lf 9297942731852075089960)))) (node (node (node (lf 82209907429036952849055752) (lf 9298077843139431333934) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103916399648939) (lf 97867541020705) (lf 103916399648939) (lf 103916399648939)) (node (lf 999920078253801626) (lf 882790198755753996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 134153975529546) (lf 3293453) (lf 3293453))) (node (node (lf 160532187643941) (lf 9372062984415078187066) (lf 160532187643941) (lf 160532187643941)) (node (lf 46734412161093) (lf 1157536168196784198) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551554600) (lf 134149948997646) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342663) (lf 7453250307880231714852) (lf 3342663) (lf 3342663))) (node (node (lf 26941055131685) (lf 9298140915524447191126) (lf 26941055131685) (lf 26941055131685)) (node (lf 14631420107) (lf 1044916486538067976) (lf 14631420107) (lf 14631420107)) (node (lf 132507192107185) (lf 909817294615035940) (lf 132507192107185) (lf 132507192107185)) (node (lf 3219847) (lf 1062947380003700778) (lf 3219847) (lf 3219847))) (node (node (lf 7583703057) (lf 882794047180668942) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1107983373995786248) (lf 14027448465) (lf 14027448465)) (node (lf 13946306041455445885018) (lf 15973171310) (lf 13946306041455445885018) (lf 13946306041455445885018)) (node (lf 8855337967672552390696) (lf 9224416980828165046342) (lf 8855337967672552390696) (lf 8855337967672552390696))))) (node (node (node (node (lf 40134926082057) (lf 7527055302971760164908) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387172460931514421) (lf 141302814638184) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1098999269854716100) (lf 8781713103371979554824) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139105067180253) (lf 111061815083046) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330573028833030774792) (lf 7527172400960118521908) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 141299190906918) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 891810592150044684) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 1098968479367594020) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 9150566955237920948296) (lf 31338833174565) (lf 31338833174565)) (node (lf 14362935495) (lf 1157560360003092588) (lf 14362935495) (lf 14362935495)) (node (lf 68727060930637) (lf 1098976175143682062) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 9076680879959936892964) (lf 3375457) (lf 3375457))) (node (node (lf 130303739076749) (lf 141302814277665) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 738675010411200520) (lf 130306960629957) (lf 130306960629957)) (node (lf 1675407239156768852) (lf 1125993375264096298) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 9372080975723843518480) (lf 9224443987032766529578) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 1207006484530167821) (lf 7896134299634698403884) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 135802102669479) (lf 17248600134) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101254) (lf 84672328597516) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445881521099733975230) (lf 137450362978346) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164998020239958028) (lf 9371846809433940754486) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341879) (lf 1157533967294447658) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 9224263826554996965388) (lf 17114587295) (lf 17114587295)) (node (lf 3506477) (lf 1071964473789366340) (lf 3506477) (lf 3506477))) (node (node (lf 128104447402149) (lf 9372026965513663807564) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 7453115184498247565320) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574827) (lf 9224480000436622770190) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178861) (lf 8781713118765142343716) (lf 3178861) (lf 3178861))) (node (node (lf 61027123585067) (lf 1157559253780561928) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300615) (lf 8707601867903835865096) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130775) (lf 1062958373643583558) (lf 16712130775) (lf 16712130775)) (node (lf 9372062967922403770396) (lf 1107994371930636358) (lf 9372062967922403770396) (lf 9372062967922403770396)))) (node (node (node (lf 1216014783430770703) (lf 9297969756748374245422) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639129) (lf 17248436378) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 11946524684) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 135253084520516) (lf 3350935) (lf 3350935))) (node (node (lf 270367) (lf 9298077849736501100602) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 141303217537134) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 1125981280233537550) (lf 2105561) (lf 2105561)) (node (lf 3522881) (lf 1126035157108605046) (lf 3522881) (lf 3522881))) (node (node (lf 58827026571307) (lf 9298122900026426048596) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 9002650693891923230728) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 11946639508) (lf 131957436039342) (lf 131957436039342)) (node (lf 3277173) (lf 1062947379735265318) (lf 3277173) (lf 3277173))) (node (node (lf 131403384938639) (lf 1157533965281181708) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 8707628889501600137224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641238745) (lf 1108019658684809332) (lf 136905641238745) (lf 136905641238745)) (node (lf 9150404808059149271080) (lf 1126034059207590004) (lf 9150404808059149271080) (lf 9150404808059149271080)))) (node (node (node (lf 6493974569610265067656) (lf 9298086850338686091310) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015911276715) (lf 1157533966891794468) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 1107970180124688396) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 135255500439656) (lf 3244303) (lf 3244303))) (node (node (lf 12148088997) (lf 9298077857433082495048) (lf 12148088997) (lf 12148088997)) (node (lf 178126521466949) (lf 1157559257941311558) (lf 178126521466949) (lf 178126521466949)) (node (lf 136355549880488) (lf 1125984578768420878) (lf 136355549880488) (lf 136355549880488)) (node (lf 3162443) (lf 9076563786369625047076) (lf 3162443) (lf 3162443))) (node (node (lf 59926403964965) (lf 9372026971011221946454) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 1107966881321369608) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107210014896) (lf 1107975678219698212) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3391869) (lf 1125997774787002410) (lf 3391869) (lf 3391869))) (node (node (lf 16174686383) (lf 1157552657113350158) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 8560172030501967134728) (lf 16174948553) (lf 16174948553)) (node (lf 140204713140443) (lf 91270471270436) (lf 140204713140443) (lf 140204713140443)) (node (lf 8855364989270316662824) (lf 9076843030437243453514) (lf 8855364989270316662824) (lf 8855364989270316662824)))))))
set_option maxRecDepth 524288 in
private def p29279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1954468865311a6442445f84eb05b2194446a88c90fce20b488985211621232632788c92212444c26c84e305b2193c32888d50caa234488488bf222223041d4865311a613ac5888521009e20b2889c6550ca613f2888c51f05ee2bb2887d10d1639442e329865105da0ba42d4858b0022004c11751098c9e1954468865111aa4424460851f05b2291a884d10905b2442c58e82d9221b162c56e510b85b2193c32988d30ca2235427184df09b216542cb88c9060210a400483a8a2130b64327865511a2194446a84e309b214844168303220f013c1d440bd8ca2193c46a82a10916039432988d30c8a176405e8768813f1a14331868f013d02f633086930179441607d84fe919700cc025879301ca232a880c31521fb0bf487dd0390dd943ae26f82ed2145232e1f7807685b3193c32988d30caa194426f84d909a614cc16c84450892112c46588c9117e0c0420f877f8b0e10ea16cc6510c9e194c46988d521f60b642cb85991192227404880970f421ec4071848b05421dfc330869301751dfe327865311a60964071868d01390b66875851b0c9e194c469865511a2194446a864509c60bc417790fd0f62038424582a121f2186c16c825704b21dfc3c187e10f42198433387510d2e15cc05f83ed07de00cc45f8793005e021a87ed0fb0caa1944299853521d6146c327865311a6234432290fd0bb21da43b587710cc2198c333877f0ea61a4488087a101c6028400b90f30f26440e0fb83ef0ae54406328864f11aa1914046808b1192227424390ff8536186a87ec25904aa1e84045889ca1f7195432885330a6a193c26c82f105d243ec87e87b100a2033287ed0eb0a36193c32988d30caa234432888d50c8a137c17882ed09160a8430d90f90efe0b6412b82590cc21f843d08751014e15cc01783ed117d43ee327865311a6194446a84df09b216542cb8423119143e6150848b0bb2186c3b490f78f021dfa87ad01d02c943ce27182f105de012c04350f18ca643be32a84fea1db1a8c844c71d0dd11a965448aeb01e61a9484482fea1d7193c32a88d10ca6234c27588bf0ca214cc181864f0ca6234c32a88d109d622fc27687e109d2138c26f802906b943a658c84671609439e51485cd143d439617d90e389ce1b8c870c7750e55437e56289e302fa2a2a86ec6550ca214d286dc4df05e20bb405150d9850e085286bcac5163606ec55550d596060ec459350d38caa193c2ad50d189c6137c006800106b9433e01086a70cd71dd4335507f8d5e41fc18a50cd8caa194429950cb857a093416d50c9840203ec0a750b7888a192c12882bd0b620b6c2eb90b10db142ae85580be8d8b134c32790b684431b1411050c781d20a9c16282f293bb07e40d345858caa0ffc2c249db93b6277417950c58caa1612861c36f07b5430636b82daa037139c80d8162a17f159c2a850bd8b16108a85dc119029d42e607d8158a16f15741ef50b58cd21ca2859c111048942c6331876aa157132c34987810e411c9615a90aa8e1b199c39284ca83130a7c0c446bf899e0f6a0c4c4890a4a06241c686bf0e4e1c32855c291049a0b6c855821ca15f1e0436250ad85b642ae36287810dad42a610082ab01f60682549ca93152a0bca853c0eb2146137c17946c78eda1b1a852c0fb055608c255cc2ab04020bca54bcabb15720bca50bca9715320bca50aca15142e0bca824c36920920592851c0eb0149419e27390670215428602f86f10cff1d8c33f46cb8f0a1b2a144c28902e518e63238638a13f1e04349509d8c9a15c436dc2db0eaa1d5c36d509b8c92193429450998ec61de284bc6b50e7f1dd439f50958caa194432789590a8e25523f4c1bb038627ca3f3c2ef05d2004c00681aa8fc7195432987e90fc613ac3f350938e3a1bd2848c1ad02cd423e0dc8166a11b042c07b897ba0b61a9a35ec6550ca625ea32fc65f0d79422e35e82fb2113197c3755087800a0682842c36d2092059a81fd03f0625420e32f86aea1031abc18b907f8cbe1bda33ec7770cf941f632a865309fa13fc191811b0626042c37a871d0d59233e32a865309de13c4467497b89de13c44bd504da09a139a381c7630e0541ee28384e6a0f3197c35250778b22297a83ac6550ca24192839d05b0d691c4681c8710a0db1954328906ca0e31c7438a506f806e278a389c74b0e2541b60c98534a0d70cfc27e506989ce419e35487770e5941961cb8532a0c7048c07b50618386043a82fcb29082a2bca82ec4df09b2003c0098428a0b71dd434e46738eea19ca82cc50b20af41141b55055a0321c0a829c5110a262b02828c5b31131413e2d88956a09b1ccc819c70706d940c632a8651206640c2825d03b05f5412635d87078e3a1c1a823ca8502462c12822c70709ce19743995043951e048c58a504186da0c5c81fd0270e0140f61b582ff20771bfc81cc7750dc540de03c8068a06b08dc08750338caa19442918525112940c6412851f104540be32a864f111a22442a2836ca05b0df417f502b89ce0c5c814c72d204f1ddc377502589ce406c0b350238ec61ae232dc65b20431cbc273485b8ca6194442d887d0b3221fa80fc5230a4a262280ec4e720371ae480cc7630e5d405e35b90158eee1aa251bca49037628da809c6550c9e07542ae5011958606ec589500f87da07d42778570a01b0bbc176811102a1) (ReplayFast.packedGroup 6 0xbb485c408980220224001864f0ca61eb427184df05e20bbc1aa89270012021c3ce801b0d1607ca044c6530c9e02242ce808f116d023633286868113194c32780890f7e0a8404684870c8a186c3c186670d2e02ea046c6530c9e038407187bf0f5a023404589a30b3a22da3b0c74f0d331e1434c42d981420b6405f46638eee1d8200fc6630006007a3d1c1f3066a1e8a32ecafb08662c7a00fc6550ca6007c27f84fd02360c8c866865c8f2f1954328864f0f2e1ed44c947b185de0ba40d587970f6119762c5803515ba2b3c1c5865d13ae002c53d465d806a1954328864f11a2103c17e86e90cba1a8c07a858b15ba148c292899291a3194c32885a904562b741c5800913ad007e01a90cd21d6007a465c4f1102d007e17782ed003e1e860078158803f138c26f835d0ca6194432787a11196147c4ca89290f5e2074275801e9197138c26f835d0ca6193c5888aed13760cd4460892691932bcc1be8b0c918313b43fc408d8ca61944046808b0b5122fe00e89b8914b19443278653132a19544c984e309be0d7449484eb003626e241ec5b112fd1fee32986510c9e26542d889848f6b148c42c47b18ca2193c32a899309c60bc417782e9010e06ac3cf8859006e148c4f147978caa193c3cb47a386562be23d0c6550ca6141432789910f56205c49184f1003f007c4dc47978a3e1494429468b8caa194c27184df06aa13f2331c41d221514765858467165501de32a8653029213fa01ac7a10a3a43343278651128a195449f865309b20bc417782e90f6201dc0d5883d0a42278c4dd8003019a1ed401a8797004a009c28240778f621e84274851d219a194c32789430ca2251432a893f0c8a137c17882ed0066000400486631376265c05385210f4620f42268259008617643cb877303ee0fbc03b86690d151ec6329864f12861ec4004800d0ca225143fd88a5113b1b8c416c599144d1fee174851d05da1f86117858b04691ec600b82ed05de147432787b10ff6053c8668651128a195449f84e309b20bc417481ab010e20f43cb852121be278c01a80710f6a280406581d302d602a403247b18ca6046c87787a18f42194c32789430caa24fc3d887fb09da287a3d0c51d219a1e8417482ef001206aa3d8c51d219a1e8417482ef03560bb400081588f431474866864f0ca6250c32889450caa24fc17782ed107a148458884eb09da24043fd802902b11e4e81484e68eab13b456d46e38ca6194426f84d9084216a228ec00b0ca6193c4a18655127e147427687fb01fa1b8a37ec44d01411b8e32786531286195449f851d09d6240427687fb0cb21e5c8668651128a136417882e9107a14844f180350f6a003c066465989c60bc4177802d010d147637e86530caa13fc327851d01fe229232bc6550ca604fc27f451da19a194c32789430ca225142cc910f0ca6193c32889450dfa195449f851d0cb2162c27e84e70646085c32886530b52103c39586570dc60be4567841d143119663278651128a195449f851d09ce1cb432c86ef0d521cac32b86e30ca6193c4a18651128a16644d1829b0dfa195449f84e305e20bbc27f84fd0236052c09f8323010e2acc3cb810b021a07dc17d90b715e20c5419f8afe8dfb43343278651128a2c4437e8b150c1a2c642c88ada8dfb162c56d46f989ce41541b446b385f61a9687680f48cc7194c32789430ca2251417682e90b2a16642cb88a5126a08d404b80910f6a1e8c070848b054202fc226825901420b6634987810d190886332875483e726d44d98329137104de3ab86f8817b004c04fc00702b1026617782ed02a200140ab40478c9e19544689109117e0fb432988d309d6194446a8047105a148432281f30ae61d4c331868f017a1e8412c80e308960272023c64f0d4a232432a88d10ca6234c88488bf09d60b6432888d505da0ba40238599113a027c460851f162204dc04c8234826f195432980fb0a09027e327865311a602f43d0825901c6442445f844b0caa2344110813700961e4c0fb809f119504de110864f0ca6234c32888d5008e166444e80bd0f42096432a88d1221222fc275844b07da0b6427184d905de0ba41d481ab05ea03bc07d83390fc21bf40fa81370cd21aca023c64f0ca6234c05e87a104b21a9432a88d1221222fc275844b07da0b6432888d50c8a138c26c8b1d0bb2147c3b788c10cca1be41108339008e0bd41d442218c9e02f43d09109117e005c00d90f30f2502f6464864f0caa234432988d3221222fc275844b05b2194446a864505de0ba488890f921b60244046889d0f620a6c12a85d9017a1da40d5866101de088287cc8c90c9e194c469865111aa166487c889ca2231a94464864f0caa234432988d305b2194446a84df09b20bc4176882d0a422c742cc889d012210a400380a68d4b1954329910909fa1a9287cc09121b5011e019864f0caa234432988d3221222fc275844b07da191412c85d90ed6198c05e80e30d0a1ec4023879303ee01da05ec0330c9e1954468865311a6442445f84eb0896194446a864521f202f428f879300962302352c5951192103c327865511a2194c4699109117e13ac22582d90ca2235427184d91622148428f882d118244441d48033009601443c987b1017a095c12a87e1113a03ec352511191921074327865511a2194c4699109117e13ac50f48c98c9e)) (q (ReplayFast.packedGroup 6 0xac16c84c706960cfc34384e305de0bc4042879f0196194c4ca89710b3626fc038800913cd1a1e06587ed144d131e16c802f005619443278653132a024417884d305de0bb41718a4509da20740ac802d0f3e03743e4805700b2226c4ac900d06321a32262ca0513fe173450344299366032c4df81f58ca2193c26f84d9083e07d2017c00f005d0b6688980910ca2193c32989951252095e2758a44805f194432782f109c60bbc017879f000a0212017c005005d01265138415143500be01580cb0ca2193c26f84d9009224a4513802f067e10a450d81f5882a25c2024c64f0ca20bc417684df014e01243d741358caa194c26f8355125213f40f9402b8c9e194427182ef05e200ac042879f026a0044007868b0d0d04d609a864f0ca2138c17782f1005602143cf89c70f2e269a09ac0090ca2193c27182ef05e200ac042879f001a193c32882f105da137c05387af09c60d5449480498036269a015c64f0ca202443298995005613ac49484ed00522072017c0cb0ca2193c3298995126a163c50c402b8ca2193c32989950f5a1da43d68a450c9e1944024879f01ca005c01587270d22194c4ca8135103a00bc37e87ae826b046c878402b8c9e1944024879f0f5a291401581f5002e194c4ca80910c8a1ac43ac85710a7a1eac0828149103a095c09a4049804e1eb2015c0170ca2193c329899501220bc427182ef098e13141f783eb0f3e2514041802d0056012c0248033103a1ebc42c87c104ae0a7416c41f58122194432781f503ee2074016879e8f57138c26982ef05c61eaa3f6c0cb0ca2193c329899509be136417682e9046a10a43dec8b90b3625c23d6d11314891eae1ef81e90ca2193c4ac809111361524328864f12b2195444d856100b6280a344c7590e4e1a223cdc1f707de01ca3cbc07113d91dfe07d822e8ed3095c12c881d005e1eba065c58b0b0e032a346c8d50b920c1a343c0910ca2193c27184df05de0bb40ac835b103a1eb449445a982fe2a22065c6510c9e194c4ca84df09a60bb4171843b049226140658046812f195432886870069007e00f804705da0b8c2c58900803f161c26f801f0122134c21d83070b52148404b45a98ca6193c42b8849019716c45284097803e4374523401f8d1a138c26c8097003e032c00885a907491a5e39386968b53137c26985a90efe0c822d4c4d305e20b8c1e6836f01ba02ca04bc0970202004c37143078ff6294204bc0970b16194c32882ed05d208bc2d483070dc51b5e87b86d68d37119c5304693879a0dda346c58b14bd19a6328864f0c111986334869a8ae71b6c2b940ab8122194c32788f709da1fb204bc2ef05d2122a048c6550c9e136417882e9113a02443de80cd0006025c44e86610156279a330c89d0c9e195404887bd05d2136417880cd0197194c3288093012a16a2055c6610c9e195427182ef05e22274043879b012e136417480910f7a032c06684df137e01c450290eb0f56006c4918011074a0d541e683770156019a330c64f0caa138c17782f1113a021c3cd809709b20ba404887bd019a137c176801f137e198440b80191181025e174889d09b20bc4327865501221ef406686511326194c4c885970b32025a330c64f0caa138c17782f1113a021c3cd868d0ca2264c32989910cc222d42cc84d9113a0ba4178864f0caa02443de80cd003e2932346c035113a1954328864f10a614ec3cb906e8d0f14ec3cb89e28cc30bbc17480fb091743340d542a189be134c18e84388457068429a40bb8a361a1a048c0910cc21a4c32786550ca2264c150848b013b038405d40918c9e1954070865313221a3404887ab089a096404e40918c9e195449f88b50ed2194c4c884df05e20bb417180a311a60244526896b0456112441e8251122120f617882ed09be028c46982e30c9e194c32a89910c8a17542d5883c927f193c329865513221a3449f87ab21b60bbc17682e905c6000c853493f84aa0384226809c926b439c51342d981c60b62488c0471203161c124483d8492011c32786530caa264426f84d314a210ec41e489d8012193c32a800b0ca2264c329899105da0ba4480858b0caa193c32889930ca6264417682e900160024006822f113a22d236cc6d905b5240611a882d11691c6632a864f0ab91b1632a864f09c61b142b0409792d6025c45a46678cce1c62469c6510c9e19544c986531322165c2cc896b012222d2468c1c11561232e17782ed05d20b8c00090a69183428c3d548bf83e215ca45bc7b50ff20ca48088aa88ff32a9455f81bb15f91a1e32a865309c6137c008835509fa1a1a3dfc1bb135d1ed655e8aef03762a8a343c4d900221a1c26f864f0112138c1aa81f3083e24423d6c4ef117d1e8e32a864f03be15723c1caf9160a0ec458944c38b3209543c184c30bb11e8632a86510f3b0de429947838b3243fa343c0110ca6193c27184df06aa1a2c0f98687124d07ce3d181f315ce0ccc57546878d160bbc17687a109be138c1aa868b0b16199456d40898ca6194432784e309be134c20780110112165c00183550d0e16a434590dd0b0e023c21b866515f22bac4dc8b17065610cc48d468789be138c1aa86550c9e0bbc17689bf15e22bfc1958923001e1a1c3fc868b02b11a1e32a8653023613b42828b148ccb1954327866509d6232a332c6550c9e2304491408f85de) (ReplayFast.packedGroup 6 0x208c18b86f50e3a1ab408584df09a610dc35e88ec887310e42e446838da61a0a340c71d0d0123c638e86e905fd23b618986ef14a61ddc523872d10dd231655f8ac306522af2023c6530c9e23148278046918b16b42d988c491d72bf42b38afa8fe319543f888eb09e213b448248eb8caa194c4a984ef120d221e2cb88868ecb1d2c3b2477b8e961dea474c86f16212396329864f15522ad455b862b0122226427687d891c311cc83b48df8caa194c328864f11c225244a7894b129a1ff427685ed1631207640e894e91bb138c26f830306a5235e3de88d5164d1f4e32987d28fe3195432987f0919f1fcc56548bb960610cc59648b5919e2ad241fc6550ca225244a68521107d203657c8433162d1f5e329880c8fab22ec45a8afc8fa71f4c3eb87d509d61f32406c80d0feb203c27587f491ab194432784d909a6253c4a6886b0bda11e414388e091a71954328887b0a4221fa468c8d10372070c56348d191a22a62467c43315491fce2198abe8f5b194c3d687f2918713b458848c1862e22f681386b691770edc1dd8af691730df482c47df812602823d6c6530fbe1af43d648b587662c223f9c7df122e13b43f948a581f2227627390e10d39226e31586651489204e329864f012226342768812911719543288091131217b4476488990ca1bc2440c50f0c1a41ec2fc90990e5d21e60b4853490df142427348078cca151c437880c8fb719943ed880714b121be2a385eb0ed2298a1c6c6550c9e0e32435c6510c9e25344a785eb128d21a6328864f1236244c2f589188ef3194432787790bea23ac2f588e890cb1d8c3a448638eea1a7407a4857886640aa429c50f0c56196a424c62b0bf51eae87182fe8ef3194432787ab11c9196e2fd865b0ef120f6287902a901b1954329891d130e13c440647d38caa194c3e94823947e20862198a508f7b195432787bd10f1207646185af12951f7e32a87de9037144c8124817875620560d685609017199432a86530ed217b43f188f109e2235a3b4c6550ca619443b448078caa19440838547102a17ac40647eda1260c5a3efc8070d7a24523eec7dd0ccb194c32780910cca1fb427789268fbb18ac52847d789da13bc43747d18ca2193c3ec87d70bd61f423e9c8930fa613c443645f38ca6193c048898309da202a2f7c5ef0be60062398c73109cd1f6e32a86530fb6233c45d84ed11791f6e32a86530fba1f7c27587da901341a4086480185de0b8c17682e9152d1fee28c86510c9e220443f85ed0bd642123f8c7ff100213ac3f847ed8ca6193c332881a8f9318ac2a943578ca6193c1ab47c18caa194c43e887b09d621aa3dec94f0a8e25221abc3570f7a16bc2d688628f7b193c3298357008e16c444547b182ea14d23a3c7770e8d1ebe1d5836c8f5b13ac40447ab92ee17b44bc4797a0d2043a3b6c73509cd1dae39684e68ed3263c40a84f1124117d62fa85f100311d3658d83b115f51bf61bc836a8daf194401a88df0bd62372358c51920911a963278019112217c4434469190461514410468f939e060c555468d86520bea343c9e5070a2c6a342c54d0a92024230dc93b1272148441a457189ce40a4189448b806a1954328892b0a8a20cc290892c890f0e84299438d90d624242a38904812b025415780a086b314442a883690e0e1d321abc86520a2222216cc35709ba0d6209ac3f1218503361fc848f09c9032e3268570814b07c42b740a181d2033204bc16913b900ae17b83e90719006e14d864903da149486586d70c92121c2ce861a80330064001801905b2032c51380050fd90066327865109c60bbc1788687010e1e7c0728653132a137c17680a50f5e096422680190eda1a3c015892900360282015c64f0ca20bc417684df014a1ebc27182ef0d0e021c3cf82d9114a194c32a84ff0c9e194427182ef05e21a1c043879f05b20bb426f80a50f5e22941aa802b0ca62654322844d04b213a400c876d0ed6175c2d585d9026a025c27182ef05e2021c26c84d305da0ba4171814f03a6046403280690492036c1e68287074a122c0b54097819619443278653132a03fc82e87bc8033193c32884e305de0bc434380870f3e0b6445284e901220fbc0fb80e50056015432284d90d0a1d4c03a91030032146c40e83a9128a025c07e87b0826b04d4343c2d900160024343413585b2032c328864f05de0ba409a8005000606843f68859151e279c0be8ac8860b2c4c0dd8aa8826b1944327865505e2138c17782e9010e1e7c09a80970a66069a04bc64f0ca2251442c8037012d04d627182ef05e2021c16c802b0ca2195426f84d905d20b8c1d283a9026a0f3403490d303c60c741ae8657045504d6327865109c604d416cc0cb0ca2193c329899505e2138c26f82ef05da0ba4003800d002600440438235014e1e7c45c87af144e269c2cd801b12e20c1449441f583a605ca017c011143d00ae328864f0ca6265404882ef05da00ac01782d903ea131c4ff84eb09da24a440e834102b1131e32a865320d510a635282fc83eb0b644fc80cb03ea2812183c1a1074a14ea16cc02b05e2137c17682d9098e0d2c052864f0ca2138c17782f100560b64263834b010a1e7c19f802f0196137c26c84d305da0ba417187af0852107c00c868d103a08c40a7858f01ba10ec3e4830700ae2354088889a8d1b193c32888b9005e))) (q (q (ReplayFast.packedGroup 6 0x179632985e48bc7194c2f140d981ce0362320c64f0c8118fe327863e8c7b193c31e46258ca21892311c6510c451b560148abe8d7315941d5855e8d530b6c26590b50dbd1a76724869d0d5205fc80d46a994ee29e4273872f0ec61ae40b1816702f206043cb823b04721b5234ece0302fe139c396872f0e561ddc3b187750d521ae434e81650e92041e08380f48e9305fc0db81af0e92043456b8ad9023e03e414886d585b609cc36586d48fbf1b5416d46e185b61b8436f47bd87ae0c823aac6090c1614a42b2855c8e93048c08647358a26141c7cd46e98a2a10cc233904083d7139c80c874883cb079417081ea8d830df417d46af8a22141c583468b80ee1a2a303c7850d810bc6813869e805300a4079c591147900a651f84c50051011e2c78ae48053181c0148ae501e6292441188d48053011c303865709a6138c079802907be0bc426c82ef05d20b8c357837306ee11e414381710dd206ac02880dd01611ba632a865309c6137c1cb84fd00ee0d52357c4d301e60bc426c82e308ea29244888a71050e1aba303ca3d005203cc17182ef03d2134c27183df09b21ba41bb890102e500a602382f109c60bbc01481d303ea22d40b781150eaa05240328043010d00a651e860709a6011c32a865309b20bb4171873506ee11e41438171049613f427f82150052432239ac607145e0bb4171828702e605c412587350fbe0852303c0f309c6134c1ec87bd03ea181c45a875585e2134c17187548f7b1364269847509c603cc1ec86e914922b943de83b115a91ef626f84d3086e208c43546e989b2134c23a88dd122229c4143873502e1152e2198b0c8a83227407a40998e56139a044c54b0a820242023c04715a2011c0798afd09c6134c2c8858f16062c0437a850f0c56146c00c84e70e661c74374809907be27ec3de837306f20e5c57382ff011228723decb030c9e13642698af708ea1f542338950813303cc0238099154a0bc427184d305c61ef40e981f507b201b43aac28701b5181e0e9806c8be70a1c0b94047808e13162c78a3c88730ddc057806c808f03cc3aa88d7122a0ddc2f984c511be181c2398a670872235c48a84d309be10dc57182ed05c60924023460791862c9a2f9c755122a0ddc46b84c50132246c46f86070be5246e45a8ab6922b03cc46b84d309c60f7c45a88df91ae026454f48d7813213142c88ab701e62c9c3aa84e309a61ef41ef88c394120eec46f47bd8b22074c48a81728eab235c46e8099098a246c27180f309a60f64328864f09be10dc45a890711be1ef4145860902e6117c3aa8047161a1444826475589be134c21b84e302221d5440687f1107f0d4c3fec00706b51d5632a8653129625243aa87fc8f7b29ac26284e301e6134c1ec80991236237446b88b5120e237c327865109b211dc30484df086e011c21986550ca619444a587bd129204440b487fd107e14d446148df89be134c21b86550ca62cb458c88bb008e252c3de894909da04443fe48d7898a164459688dd0132246c27180f309a60f6426f84371246241c45d88d714e2011c088828711bd248e26f84d3086e138c07983d903a60a2458788bb21aa235a48dc4e301e6134c1ec84df05da0b8c5588ab5154e2adc1d88591048e10dc023481d88be4132023c0470ca6193c40e49098ca6193c048895709d6242248cc19902e1241e3ea83b113f917ce17884e305de074c034816b022a010c0128086898b208c26288dd0be6235626f84d3086e03cc27188b507be2354473c62b15c523563278439129d22d617682e30492244a2f9c4df09a610dc04c82ef05da2aa455a88b50c5621bc2f9906d02a1131646e89071222137c26984370bce03cc271858b122a05cc0e983df1046179c47384c50776235248ac0f309c613642698287042611e41bb83df1227074c08c491189be134c21b80f309c60f6441184d909a6179c23a864f10d61de41d88287161a1a6c3158978920f137c269843701322aa455a88b511ce17342c58ab291cf179c32986510c9e13642698981130617b42f588e712ea2406143847891ef074c1098118826b04d483b48eda1fa0c4a474d0fb05f5238e27787e2915b143c28a8b0888730eec4fa4099820a0264456843891bb03cc52448ad8b1e02623eec0910caa19443ee489b8c1a2c52437c09115b6159c56e47dd91c617b44aa46f595fa2c0457c8b0311d618ac0484099947a28bc2c8810505da0b8c1258a5309b2134c2c881050dea05c40b980f305c60bbc0f4873508ea026410a87df06e6292446e889b0fba2c5a3efc2ef05d2018c1b780b1219a013408081aa8e6b136417682e905c602d4125804d0fbe085238ac43710461de237aca3d050e28ba377c5090a1e2c6a079d01301e6163c21c46bd882a0bf221cc6530c9e137c26982ed05c6091421c40f3a02603cc51846af81ba02da09ac6510c9e0a2c470860881e728f432786550aba28bc2ad84d3035a0eac32984df0b220a1c0b88175026a13fc83e811b0b162c045818aff086e042c35686af0d521c7436987770e2a1cd43b3869f01e6085411b86bd10de197483680f514fd1af632887790b72117c206859b0b2e22b2079c11b02ea085c07d80f314fd04d651f8a2f050e193c32a855b075615740d684d303b6164417882e301ba208c05b8317026a1bbc86687770e5a1af44748b188d7b) (ReplayFast.packedGroup 6 0x30021f1cdff026e08640bf8e2509ce408438390230e6e058c2a4837d070a324c0048d84835f0bec01e86790dd504de10c85e70f0a06bc1f184310cce04dc273870706d20ec4703413785ea04da333c43112e1173e2b3876b09ce40843a3870720461cdc2a7836b02ce149c314845f04da182c30444c98cbe058a230c33b063910c621881bb05ea179c3b584e720421d1c38390230e6e059c136813706d20dac1d5845f043a159c7058417867e0c7210ec5270a9e182c3148608826f06ec810902302c606040bc816709ce41c404c87290ed61d1c80a83810a4614942a881370a9e0d84323840d20ce043c139824f0b5e1b4436786cb0cce1b1c3ef821d0992168420b4431885606ec3b584e7204240543a387072046058c0bc81810d6210c421685cf0c9a159c2b48523150e11841b545cf8a9e16cc08743e39c1e06be2f3817f0ed6408404c902720461cdc82d816302ca06ec0db81af0b9e18cc4bb869d09d239a418a831707c6298c295852d01960a543a786cb04e5298e1c28007001a2d124bbc17f0b9e40848118163037625da319c12101e9173e0bf90212046058c0dd809920b6139c383869d067e0c741d58369070a001c00680f502422d12232c79314c10ed60e08162866f11941da836c826f06fc319854e8267159c0b281630a5214ac15b81b309120a541bd86a90e42173c09b84f309ea04cc19b4a6187620c5a187c3b1061d15261b485490a5511862308985021d28763838e0506fa102c1b5475586fa381210cca1d0b2208643aa8e0294a3405c0b14a2f8372043a4c2c23b04721aa23aac17f0ed6139c81080990cc6422438390230e6e416c0b2816304da26140d68a2f0ea928fe2c88c44945f18a4083c1070b7526162158433080a28bc729842b130928be358894493af1c3c39049458b22390a358c33f063d086610c8a2f0d6237fa494c79306291ac60bf89290ed6408404c90270cc6408c39b905b02ca058c84d81ad128a0eac3588562928b1ebc18b8f64925328fc0bf84e7204241c481187370b2225141d5892906f20d844eb8308947f0c8c3b590270b220c547ac47af86fa1be236fd0e30d811ac631485bb0b6a094415b85e701f203d414881ef04e61ebc36f4219943a08646ff461788a6179210cc5e702fe164410c8a3f063a0eac7ab837d0c2e1ac251fc17f14a108662c4859102fe179c19f831d07560f5c4a286a30d7603e40b1821902c925163838369070a0034648421985220adc54e8a9b1a023d8c13981b104321b7e36690c08c2f05fc29e837d128a0da451f86a10dce1bfc07c80f505fe1cfc1488415082214ac29686df0c2e43dc3a84a51864628fc7ab4a2f943a10cc2168431149a10ac18f832106460cfc1d584e72042026451790890e0e408c39b905b02fe0db41b4840502ca058c84d80f901ea11841bd8aa105220adc0f782530d5129362c88f58947f0df417d89450dcd28be48a8ee4943b1a743c24a19a04206e48118162940f06e4502c12120cd1a7628d85e70b221a72500c2ff08120daa4fac1b902c527762dc85b50c8e0afc46a863693af103c20649bb86660c524dac35d09a210ea4d3c5911c95261619083ab1309268e08c811501aa265e12e8248893f0eac37c42b3893e0acc05049958c76156a4c9c1cf027204524c8c2cf01b92616205836c93070e144bfc071007925e60bf8958920305fc4804977886639a24b5c96b12eb164470149718866381a4b5c09920b605fc81090231201256609880f4880b0df417f840506d5254608d80f4929f408c82d8900929b19dc35d494b83be04524a3c31d06460bea4a2d0230e061cdc35cc16306d214ac0d686b8926b046408b81ad023624d24a1c323127f0eac18e493582c641cc07a492982c614ac491c1ad0aca157a48dc6a30d76240248ac37d20960da2488c6ff0e12416c483c65f120303d40b188df823606b408a48dd8b9a235e3b586630b712356386878a919f13cc31485650ab5231638882fe917f030405a48b7870a0da23fcc5911ebd1fce31485b48f5f164454d47558eaa158c22f87ae8f0b164470c4781842e03e23bbc3b3062d1dd6288902e8ec700a445b475f8a7a241a261c64b09851d7601488c48eaf00a4467474b80521fca052c64d014900ae242802a8e8300a43fc47278c9a22fa05dc0bb00311c761318ab88df7097485945d98c9617622ebc64b0bad02fe07080be8c6f191c31b46358c8e18d22eac64b0ba901ce07280728adb19342b646178c92185a30cc6490c3115be326856e8da71c9c37d46798da619e2338c6d30ce119de38e86768cdf1c74337470f8eae1c3a385c7570e151b363c086cc8e371e1438d47398e961d7a39bc7630e8119d63b186748e671ddc39c466d8eee19b2394c7750eb91c8e3ba873689cf1ccc27344cb8e52132a390c72309951c7e39084ca8dbb1c7c26542db8dba0b6a461c62b0a1e154a068c0df01a1034e06f80d280eb039403a47358a1e1cd204ac04d0129025e15280968f3703943cd48b58c9a440a3a4c26321911cbe13190a48e5b1a1484a408781da021a040c0ed010101fe076807e810b03b404240c981d20322041c0ed0105037607380dc81b7039c06d45838caa160a2c0c6550b0115fe32a857e8afb19542be472b8a320daa36fc64d201d029e07580a6814703ac05146278ca2189a321c64f0c85)) (q (ReplayFast.packedGroup 6 0x1c6426983e707b200a4396867515860c1408a808f01222524484408f80522b0c0d981bf133e1cb428d86530c9e191426f82ed07da151c39389570eb21d6c3a8875308961b4c87b90b10672130c00b88a90176023c05388450f4a0a7c12c86e092132c6417482e301221f74315828d0b1e2c5a33ac4e30e32134c1f383d90e5a2afc1d883230a221d8c0148675066624242a38949201e40462f5904ca01f195417782e9159a27040e081bb14122adc81b813d13d6068454a817d1081324e1bc86f89293194c32a89530052194426f84d30a6614d42c483a10b1a42a421b88a7129216642d68b28957f0c8c271871909a60f9c1ec86550ca62be455f87c11212151c4a98c930b122bfc2c68fe18b9a2c02649c02905d20b8c581862b0fba2c042c7828c957f1b542888685112719543288c928f9f1a1432a86530c9e224c2a288988ec7137c27183530e32134c1f383d90f9e0e343ae851303e619543288abf206e1d8c649d01d18eb1ec40b1476389be138c1a9871909a60f9c1ec87cf071a1d7426c81c10ec61ae419489fe957f138c1f386550ca2136444ec3a50a6521b65818af506522c623b1c4df09c60d4c38c84d307ce0f643e78af90cea0e343ae81f3005207043b189fb027a40dc18347cf87ce00a438c8ac715de2c2457e8b1306521f3c546886d05f61464871486d8caa19441bc837f0a76067c4f247cf8e3200a456383e7161214643e7889d0caa19443d880f4904f1954328879d05f50c1e32a865109c6136417782e9060d1f3e091811b022a2ac2348c7890d22209a3c4c6850caa193c420854710891c3e19486b288630e741b943e7946210c426f84e320ea0d4c1af87190caa194429a853302ea0de41ce87cf07ce0e343ae8513022a1d8c52846758fa61a143f843e789be138c1a98029158e2bbc57e8b1313ca0ca417d87d30cca1fc4373908909520b0433a84e7007a145c1f3805b0c6e0ef438787888f9f0ba401482ef0f9d0e3632a864f071a1a14436854510e52946014902109ce408c8448163157a1d7417d4a31a0ea00a432a86530ca2138c26f82ef05d213f429a853309fe0d541ce814b03411fde0be8540886341d421880290caa194417782e90a6a14cc1ce87cf81fa06823e6c51320351e86528810a88631e842718719075600a426f8353022a10c455f87f715860c143e787cd146207ca3fbc4df09c60d4c32a87d30cca1d8c2a387f6957f2bbc57e8b1311d30ca44744a99a1f60c4a218c029219a10c4518c39d0caa194417782e9210e14d2474c8e9062526e619490e488631c64014811509be138c1a989b905de0bb417482e3086228c23dfc5130ae110c621887d3024e1efa4dcc9bd1626049c55849ad953226e409189ac953304840988aa8950f00d42f5836a8ab315643214a77855e069a522c1ff0b0128760f281e703f6045a4fcc5670a5627de39b90208d7327dc4fc84e48433173427a41338d72041c54c8133043229122dcc3230a01086654d81ad04320df43d784e7143a16e210cca9b035a08642dcd02120461c0c4328163030629dc1d88abe843304fc08b8237153606b429e851b20421dac811870310ca3f843318163030629dc1d5800b063a0c846198343085607342dc8581043128fe036806703fa021a2a4c433062d04ce35c84e72126408439b87032046041c0998549070a276455f4133820e2a64522800f001628fc09949d9886629822a4c36907622afc0c1854902c504ce18586b920421cdc381902302c6426c2a4838506fa32bc4ec8132948b1ae481090231532041c005800f148a06ec0b18a3f830628fa522c4e7211240843818a870e5629140c1896b1925291681087370e06408c0b18a870a91290e1d883688863291452182f2885b19e438443378b2231d2099c6b920421c0c19b876b0e661cdc8118133085a10c27f0c8650e06408c1db81c114ee058a7cdc3ab062d3d961d58562934f0aac0fc82f28d731ae44d34d018b9a13e235cc1072042408c38187370016003c35c8a3e95b310542d24ad787f643120abc34102ad2afe0058c6295730ecc1b44aa188660c5254ec3f506392a6e09f81149533004c0834a87870a0df40058c9294f3060c01e44c989921c2253bc3690a461542538c111126929ae13085e4878b0f14533c3430639298e11b85b68d73060c1c286b894ab0df43d784e7143b0eac844894694271aec4a1d0890e0e0bec4a18368940305342f24977a0b618ca4b8d02109ce1c0c8448a0092d7102417f494fa0720bea3aac32306391b461fd85808d9f0fd42c04431a0421dac81187030e6e198c0b18165035a09b408c82370b7618a42a6854708620db234ec11b0809199e229843a8863117c304860b0a5110162b384f687c7073c10ec143022908662e584fe826f40844a78098820f25ac202813707c6041c2f382191c1e06ec218876b09ce40843a386630e0e408c39b836b06d2058c0b3845f02f2060c0c0826d043a19342a285bb047608e413986cb0fbe29544e588bf142510c650e84e6880b04dc3aa810787c605fc3b584e720420264331870720461cdc82d816302ca09b4218836b0a5a117c30586090c52041c1f184e70e0e10c41b4902102fe0eac81181630376422409b8219085610cc20283211fc110c60bf83e32042408c0b181bb0132416c319813704320e141be8cb30002) (ReplayFast.packedGroup 6 0x70455e817304262b3a09ac1570ea2121c32a86510a6a14cc047871909c6137c26c84d305d20b8c12287b5154606640e183a50d7204d41e681730eb210e41474245848a121c32886550a66023c38c86530c9e13642698397098e28f42c7859108ea1c9c3528ab515522a9c55b85cd0c56119c4c647278a2222b458746a5811e131c24381570376194432a8533072e1a9432a86510a6a05d456081930132411c4318a848d4b194432a8533090e055c3428c92848b1c9c122453f8b162b3a122c6510caa14cc3a88af1072e2c2c24381570d0a0de428886f882af09140478157022a0d5e26380bd85de0bb405e42458ea2121c122851d06ae2bca28ec58f159d0d5e3158af5048f1644567424582ae045408c87510caa194429a86530c9e0bb41718019113209141238af10b160922123c5950b322184107872e848b194c32788990032163c2c3872f0f4a2bc20abc7510ca2195429986530c9e137c26c824500322264123851d0b0e0d5c047864f09b2134c1cb84c708ea224487484c70ca6193c44c809105de0bb40ab451d8ca6193c122889901221d4404782ef05da147457984c702ae2c5a28ec2470ca6193c122889901221d4432886550a66023c17782ed0a7e0e5c263851d15b6055e27684eb0fb2055c439451d8c9e1364269858b08ea224428e86530c9e226400c85990b9a218458c82110d4914fe329864f1132006426f84d9159e162c1abcaf1083e221a123c751048d09163a88245048f164456786510caa14cc1cb85910b1a121c29a82ed05c6091c0ba907715aa095c26f84d30a220d5c80d8aca84af0a2c0b942458ea2121c32886550a660de404782450b1e162c12b8af5165a2cac1cb84c7161e2c6428885cd0f9e1be212bc487048a163c3a886510caa14cc26c84d30a1e18ac5798397161a11d423384e70e0e1dd2122c2ed05c609143a884870ca21954299808f0ca6193c26c84d30fa6161c2e48ae115ca095c44a85eb111a2b3c1cb847484af2b9421586550ca619442a2853f112e21fc18c84fd04ae21c229fc5450ca6136426985eb0a7e223c43e836f08e914fe2f58597081a41c429f47d389be134c571835788760d5a3e8c41516291e962cc88608ea31d4451e4763863e1d6e2e283e68cb30f34034865906391d4632886550a661d4439382f5090e14d404784e309be163c2c8875b06de0f343b1819302e617cc109821102321f4487887a50fb60d7400187d28fb71f6c0e18aa9100e2ada3edca090fb627fa3e9ca59038627b23e8c1190caa194c17782ed02a242ec1a584fc8f4b136417a84df083e194c32890f111ca1e9420a87c1910622142cc885c8f4b2cac82187d08ec7023c3a8875b079a194432a853305ea137c1ce84870a6a138c17782e90342003c07e800521e204541ae87630fa6287a3b1c2ef05da0ba417187e90cea285a3afcacd0c562b2a3adc2f50ea21d6626984df011e0c742c886510caa14cc1ce853509c6136417782e906ee11e42f981a10ea703f400290f106b91d4617a86550ca214d429984e309b2013e02783a4845f0bb4174822f0dc51c9e2c58a3c8da728ac3158a288d232c643158b168a7f14fc27344878e3229221f3c4df09a610ea19cc5190df1067e3b5873309f1023e38c808f1491029e01487d50d21023e04786550ca613f419183e709c61c6426983d90052194417782e90672067c0538657034214ec2618379090e0a7e1d8829e890f1b5453f817d13bd0a7e28881b3a07e0da2053c08f0caa194c27e833909fe046c191829f014e144432a865106261bc4381879d06d1029e38c808f0caa194c27f811b0672067c1f381b3053e144427184d307b21d040538486853f144432a86510d0a0ec436a829f15491aae1db83b113f51a46468907c8ceb07040dd89f0890f1b543a087fb160506ce329865509fe13f401484e309be0d540a58306833f0ce428886530caa023c27f84fd07ce138c38c84d307b200a4243819f029640dc34887e90cea06ca348c08f0caa194c27e84ff090e067c271871909a60f9c1ec90370672144401482ef05da0ba41718a1713e20704449419f8caa194427184df05de0bb41aa814f0742067c29d44878caa023c32884870d150ce63298655011e13fc08d84fd0646138c38c84d307ce0f6401482ef05d22bdc560833921ba06843488685038227f481b8069136e01bc01083130ce21bda348c2e900520f9c047833905de43740d08af709c61c6426983d90cea2a9c006868a8ceb194c32a84ff05de0bb4082907d029e40dc3af44c38caa193c348433980522b0428986530caa13fc08d86510cae2a9c0dd829f82161aac8118c74811f0f9c271871909a60f6401486550ca20bbc174808f15822c24289829f0a6a05d40d0833901762a9c1f6c1bb20350ce657b8b0509c6137c4db835b06660e3214fc7630caa1944243413782fa04da047c719011e2c4c3b184e309a60f9c1ec84df05de0bb414f8a030faa001c009835b02b21fc214fc763001a138c38c84d307ce0f6403482ef000e021a0dfc45f04da18220d9c8930da902ee09e8114811f1d8c27184df0e32134c1f383d9011e1ff41c640a789c61c6426983e707b200a432a8651112614cc29a858915920e84854885a811f14441f384e30e32134c1ec802906462afc1d8808f0f82224c561408f957e0ec43b182f509c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4628c889288d3022423444778112138c26c84d3219a19a41d284770e9f0a2c48c474b961e11a62c88ad487cf0f9c28b84688e2b0de40ba84c989920da2055c715015516de02786550c9e0bbc17181e303c20f5c2ad43078112434418343e787ce022432a865109c613642db871b1232227418190cc815702ac2fa88128e37013c32a865110f11c5632a86530ca21c542fa85eb11e623d427687ea8e2b194444586fd09da20442f687e48dfb194c328898b0bda23ba2dbc3e70bce13a40448ac1159616dc56486fd158e1d7c38a90d1003d1c562f384e309be136426986d507b20ec423a84370e9621aa37ed0cd06f2193c32a855b0756022456085150df116de0448ac10a2a195432785b70c562b1c2ad83ab01122b042f4c5150caa19443ce86f88b6f173402786550c9e0bbc171873109ce1dac3b290930e6616dc27c82370236152c2ad83ab022e07841eb856d86261b522a5c2ef05c6045c0f14161a03a0582255c6550ca20bbc174853b002600340d044818ebe2b1a1f3c48107ce0c7a240c0890bce137c26c84d30902091c23a8437095621a2123c51709ce1db4383865f048d12ae2a58af68903179c26f84d909a611d421b875710d111a602781ad1125091e28b804f035a1954328816302ce05d42fa86fd0a75022632986510c9e138c26f90750e2a091c0148a3106a61efc04485e70fd2217428b8ac31596173449285e9124d022604487bf048e137c271907514620d4c38a859509b2134c20f843708d2208c48544698e2a10543a840898f7e013c1238029100e1d4451887150b2a41d432a86530c9e137c26c84d303e6107c21b808915f22c0420a85cd12ce25bc4ae84ef0b66200c463813d2019022683a8715048e28c43a887bf0fd202243ae8513104e0f4c26984df086e13642ca841f07560d7c02781ad0a361954328864f06520c944ff880d0fa225844af895b062e15b437886f30e9e19fc389871b00be1ae4255848108d1022626f84e306a6434c044875d0a26209e589832915f902268698a4909a6137c21b851301121d5c48147bf848e00a451890750b1a1fa442e882721a6216c3df8089164d21763ae851710d9209e12380290b1e0ba4171858d051a1fa426f84e320ea28c41a986510c9e209c2f788db0bd22362413c3ab048e16343a88b0306261bb481c88268f7f091c01487e90b1a28c483a885b10da1efa42dc50f0a2e2b1a3dfc247005216345818acd0f7e2c9a403c6550c9e0bbc17181e303c20f4c2ad47e9a0ea091c518804f035a195432885330a6a0de40ba8a508f9b06b480d47518ea2091c01486550ca20bbc17485330a6a0e740d047518e2a41d41238a3115d600a455e8ae709be138c1a9804f035a195432986510c9e134c17782e30a6614d41bc817514a2144c28b8aef15ea156c1e9858d03c210dc57984330b9a1eb448b813d03e5091e83a804f035a1954328872f0ea22bbc123906d0a6a2af40ba87cc848f41d43a8872f15de091c57a850f14fa1954328876d20f214d40ba80f51436046c8788aeb12b2000c4d947db8b9a16d2123c75120ea091a3e7c50f09cd1f0628981628ea3013c397907509c6137c17782e30ea241b40f381e3079a195c18e800506b91d4638a86550ca214cc1bc87cf0fd21c5432886550a660de429a81750f820ba41ce82ef03421f6c375907901ea046c878880714562c644ac8750900f238433447e98e2a194432a853306f214d43e082e9073a0bbc0d087db05da0b8c549866908e6295a3edc50f09ce42243e7c41505fd1f063978a488eb30f34218472f8caa193c1e5855a8e2b1cbc38a804f0f821d641e58b230a1e0eac0d6902110ca230c3e78b288eb341d4397871515e200a45188aff15922c541948517219a438c3ac47d9a1260c4a3e9c17501e91f06397871521a62c8c287907515e20dcc1bc87c1063a0c8c87247cf8b1e2b823e0c72f0e2a434c591850f20ea2bc45188aff13722c5238ad075009e195432882ef05da0ba417190dd0a66162c2c3839d0e2a434c3e080290342078c00786e301f6092408b47c18e2a194432a8533073a007c3e0862b21a629223e0c5870b162b8a38ac6510caa14cc1ce85870b161c5401483cb0f6b007c3d2c8e714911c5602782ef05c61c541e583cd03cd1c5632886550a660dbc2f382e905c6162c146858709be134c38a472f8e5e16243bac58b15c91d4600189c08e5f2cac83a8af10caa1944327872f15921d44591855b07560f2c5188aff162a0ca418986ed207214cc3acd07515e21d4e1bc82fa8e5f19a4866836f0e5d19a602786550ca221e433447518a7a41d4578804f05de0b8c0ad851303ce1d445188aff162a0ca43a983ab0f7d1d4e83a8af106e60de48724751879a1cbe1bb847314d11c9e0e1810a8e33194c32887c08d73105420646a5833205ba32cc1bb0215121e811870302ce1a141b6409f81ea1a8c04f86a0860f195432884e309be13641d283070ea614ea020c0b10082019221cd0e305f9055e81986ba826b1d94398409f8e0e408c1b6808f8bea0592027c6550ca214cc1bc848702ae1a140278397011e414c37c8a40811f023c02784c70ca2195409a81150a6a0bbc1768193013d091600981a0809f195432885350a66138c26c804f011e04d408a811902ae1d4424386550ca214cc27184df09b2134c1ce86590d72) (ReplayFast.packedGroup 6 0x3ce2b08b268117022c0798a52860f234450141bf8a321944327876d09ce197c3838167037e0db2161c59115b9091601782ef05da0ba41718b21152605fc566420da1be083453a8183139908360bf818713a102f67f08afe81130df43b684e70cbe1c1c0b1836d01121a1457740a9961e0df457a408b864600bc32a84e309b2134c2f3824501220c1c28480a90bd6183404580bd041a0e8c23a8938841b0b0c1d0820d0e621c4c207841d07ce10ac20643e7812219544b985ad0b0e28a2161c02f09c61364150c309053b00341d3420da0ae2c2a05ec6550ca602f2045c0a9048a02442f585e70caa194c04580bd9022261a045c4e9048a02a4183852509e202f42848091011612a4106809120222ba2106c30709d20914054852509e202f4048808b0c5a2324306837d0b0e2c2a045c30709d20914054852509e202f414e844b07d2183c322871f0116427c106429d93360df44ce40bd805e19543f380bd0f95083626c85e709a60c8c1228307012202a42f5860f0c2213c423a84e90caa1f5c3dc80bd017e0e2c1c28ae881170c1c054860f089619141f4870d09e214943068245012217ac2f3832309d2195426f84d909a6022c23a87d7017a23242d6843b12e5022e3b885e709b2134c2d585d504b2094412a84750caa0bb417487d71116212c3d488cd115e022c106877e81530c1c28482450122179c19184e90caa194c328864f0c8a136426982e905c61da44c7844b08ea26242fa84a30d360264479873f0a4e14a41f4847f02ea02f41f385ab053a1eec05487c7054217242c7828d0df605ba14ec0e1053a00e485542a18c8a138c26980df05861c3436e878b0d3218e4069853d00aa0f7415043e78caa194426980910ca6263c26f88c90b5a10ec4be43a58cc2132a183c245005e19543288b07060e0e8423389888743179c4084307805e2c1c12280910bce136426985eb060e2b1423a888b15ba0a1c53243078bd617b428a802f0caa193c808876d20420eac32f848702ce205458d42459482091414a85670a3e145452482bb893e434a14ac02f148d09d631585b4848f145432a864f06d21cac1d585f521221582122c4eb1482179c329865109b2134c23a8467131508ae4fb852c82a314543b690210cbe1c0c047c08f011319543278163102e0db2027c7290131011e07d81a2805f195432884e309b2013c044802f06460c1c0238b0502a208ac58785330a6a06640b483a50fd619941d0880b0bda238a115c04708d1054604480470e9602240238ac10a2e1954328853502ea02240238ac10f9a013a023c22b048a0eac3af804702a217a456641518fd2011e1158245095619543288535219a0de480980470756054437c85150fca164454f4151805e0c8c11582450756011c83684ab20260c1c17782ed02a243341bc804f048e1954328853502d20e84332875f0a7a146c09186f90fc6145414a82bb04ea1b2c366877d0f0e18642608636848f1be428a8a950b2229ea023c75f045609141d583071586011c1f382470df1011e115824509560c1c3af8ac320262aa48368a890756013c0d690cd06f2011c38090150216001c4d643e7860e2b0c1f38aea8a9719a429a44ab845609148668379093e08ac0178323063e134c26f85110a2a2c9c2c6843a887f048c08543a18646194c328876909de13ac40c42458eaa00ba115c04f035a08ac3a886d48457091401485b721a60c1c017808904561e0c18683b106520ccc57789bd09560e8402782ef005216dc869802f0646195432884df09a60ba429a81a1027a152c3d685c5087d08ae02781ad0caa194411585350a6619a60ba8379099108ae12285b700520c1c01783230caa194417782e90eba2b0c25583a1066626bc3f8813d045516de044847789c6134c1ec87a307b509160148307005e013c0d686550ca20bbc17482e303c6434c866853507560de40ba84c90eba0e841224307805e0c8c889402f8caa194c3288307005e13f41818532808f0224582836906ce145422f8669163100be023802f060f11dc2db871b0e2a0eac183831c8e37011c2db871501120eac86987828e2b011c23b85b7158602245828519009e06b432a86510a6a1c5429945b788ee013c0d686550ca6194427184df05de0b8c27f84fd023616dc345835503c6052c86990cd0a6a0eac1bc81750e361acc539907d14fd1c6e3458ae720fa2a8a2dbd0cd06f211dc2db86570caa194c27f811b011219443d8853502ea200c38d86b30a322a12401cae90a322af23d8d0cd06f2194c32a84ff009e11dc2db81110cae19444018abd14fa1ec449a48038ca6195427f85b70cae046c32887b1009e06b438d908b02c51c6e3598a7488ef022432a865109c6136486e853303320e921f3c089160a1954328837906fe14ec0cc89e0848f0224582851508ee2c62023c0890caa194427184d9008e1c6c48c889d008e1c6c04483e7048e19a4274858f10061fae83680290112013c27184d305de0bb40a881592026074c1a087ea8e371c6c023424789b2134c2c68474808f0f9c04482ef05da0ba4171858d008e163c56a8247152d204e27184df107d204626c84d308e9200e0558ae48fd70f7418e43e781e60f9a3f4c75f0b222aea264c51909911f960ba804f035a41b48098a95156e1f4609180f50f7f25ec08543e787ce294a3afc04f035a)) (q (ReplayFast.packedGroup 6 0x112c24f829d09551306589802f16222b0c17782e313fe079c0e08614895700bc0238b1100522b0c520865509c6137c26c82ef05d20e8c1a98aeb06fa00d441984c9125623e40d381ad0a8e209c0f990370d890a7624f844b005e011c58880290caa194427184d905de0ba400981a31086210428f829d1065127e0238af9148219543278783076615840ef89fe890f06b4264444b805e011c588802915860f9c0c1800b13c106ce27184df06b600bc0238b11148213641d18aeb03e6112a03bc029148200bc32a865309c6137c17782ed05d20b8c27f84fd00ee285c0c4814b06aa06cc006868e836701dc520802f155606cc1c289cf0ca6195427f82e305da0ba41778029142e06240a584e309fa137c2e841b380ee2a94329865514820b8c17682e905de00a450b84fd0a320c8c3278487035a158455883b10365121e52084c90762184a0c4c02f1556195432984fd064613fc08d82ef05da29cc0a7817f069e13045514077a1a600a417482ef005e195c0d186550ca613f419184ff1482127c2b881890e9a01dc243817f14e2130a03bc1890faa00bc520874d0caa194c27e832300ee195c2b8849f09fe046c4de8a8d140605fc07a89350d3e0444336802100de01a20c4c6550ca613f419186570ae2290424f802905d20bbc01781a309fe046c328818916362a340bf8841108603d428f84aa8313290432a865309fa0c8c32b868b0ae2127c01482e905de00bc0d1818915f60c4c37890230c320dee006820c83131a2c17a86570ca6195427f811b0052062437886a106f629fc0bf80f486f7195432984fd06460c4a0c4c2e905de00bc0d186510c9e408c381836906da0e141bd845f031209b42fa8609048a18663c481628313059c0b281ed0e5a05fc0c445719482127c01486d5158e0ec42b84613a1a62ac22f4c6131482011c2f485190caa194c328864f09c6134c1ec8615060a1d0427e83230c320c4c37890230e0605941b6826d08be17d43048ab68c33056c51b46158caa19442ea887e8c27011c52085190caa194c32783ab0ac21e0c27f811b0c262a943a087a08c270ec452445e9805e19543278b1115f617a41d585610e9917a632a802f1556056c327907d0aba435a2eac4c90a3e21ea1c6c02f07190c1e0ad8675060d174e0178b1f030627a22e8c00d06a907ae0f590be8b9f013405045b785da0ba417782e3142916b63288035127617b436b45a98caa194430d45259052148c45944eb83061322265c2ef05da0ba417184cb070a276c1be84cb805e2bb41bf89e289830df435944ab86d21c1c35144a78ca619444a085211071128e1bf86f8893f00bc28586af1635122e00689e0890f2a141d88a7e886f07ac4614135826a09d220ec41512d1103e27780f487cf00bc2d48b10871b2c7c0bf8a9087030ca42b8430f82e20dd4136845f0bf10aee2838b170ace27dc29440fb8122147c00c40bb812200642b3889a815741a483040a987520dd2044c8d10382195c5614047808e00340448047086e02ac014808b0caa193c86983ab01521b544ef83850306103c26440a98a1606cc32a864f070a274405489eb0aba06b40df40a9870a2744017815100260832044c089086e02ac045802f09c6136426983d9061e0e9c05482bb070a277a054c02905de0ba401781a709d2195427184df01f60ec424580a901760d6a07dc2ef05d200bc0d3850b0ca6194432289e50d0e2b1c4d086f9030600d41d683af107603ec41c430f801a011a07dc60d0c2617342e888d50c6902ee1c0837b0a1600bc32a86530ca2191417782e90ace0ec4048895312aa174c2e885250b32185442088a720421dac0d180fb10ca409c3ff90bf061e07bc16080bb094e266435442bb8a1600bc32a86510daa23ac57e893d1256183434285cf21a902261c68047015610dc2858089070a00344f3408981122bfa054c56707622412044c6550c9e1be41d583b10ab62c8a023c0ab086e142c1c6808b09d200bc32a84e309be13641d18353008e2bc41be88fb0ace0aec591404789c6136401783a309be13a41a98029008e0df41f38abd0a16194432790210112408c22f816504da17d430480a887cf1954328841c808f00bc32a86530ca20bbc17488fb11fe23f41f3859909da20c4023889e886f00bc055808b15ba10dc234c02f0b1e197221bc029005e2b1428c892915f50e36017910d071a00a426f84d909a60ba417185870b12162c21b8757159a11d4146877888970df41f3441d8a46149449043e78caa194447d852111fd0e3604580ab07ce0e32207c1ad0ab90f9e28580290caa194432784df09a60ba417185870b12162c21b828d20421dac8118703204e0f9c2ad855d075606b437c836d02ce148c29285f5117625f21f3c4d309d200bc27183d90dea29242b383b1061e1f7445d438d8156142c04586550c9e138c26990212046058c0d6855d07b2292401484e909c6137c810902302c606b405d835b071902ee01782ef05d206b43c481a3034e02ec81b8674808f011c3f740ab8052022c0178b07158214341f383ab01562c340178b070caa193c2ad876b16121ccc2b384f3012217343158b0b0b122c3a055c3e7075600a4560802f160e143404586550c9e136426982e905c616342c7855b0ed62c3c146847516121ccc34e80aa87cf022c0148ac115ee00bc583850d0ae1) (ReplayFast.packedGroup 6 0x141c32a865300ee2c6427e84c70646439457a4077805e2c8401180290e5e2c9c28384d909a640844fc886502ea05c40b781ad217e0eac1bb8479050e2b92011c02314a601dc01784e309b20e9c00683a280ef034c00684df09b20024210800b00ee290404786e3009204cc1be8a1a8267194c3288933126220b445040d3805e0bbc17480d30356003c50640d382a201dc069813303060624017820d001e16da099c133031316440b8828b14bd04ce03b8655106e00d4520850b0b1a04cc37c83ab0a8a434c563413380ee00d452086550c9e04cc05f8b2521a615741d5848681a701dc52080d302e20a2c4e4415180ee05445204133826620da0a7c8650e7504ce2a285470991037e3b587330809034e4e880bf0b1a27a205fc50b0265029e1458170811f0bb417485890469023605f879b0117023434a4077804600bc1618b20808f119c82b4023805e291c0238077098e195432984fd06960bbc17684ff1482022c0a781b30116008c27184d9005e011c03b84c70746179c26980a708ea023a053c08b0046138c26c802f008e01dc26383a3006a18c4317853d0caa194c27e8a410ca2191417782e308c617ac49e89410a8e15a42a28877125a07a4031831900aa1f0c49b80df01a611141d2408f806a14f432a82ef05c624e4047854703c621d2045c02309c61364017804700ee131c1d180350c56022a01ac0fb0069022e03b865709c613640178047098e0e8c2f384d305de0ba40538189034611d432a8651011620d4426851f1095062605380770046138c26c802f008e131c1d18a410742023c1be851d1191023e32a80350b5216b449c81690a8e21d2045c1750caa194480f85a88047194c32a807709fe0bbc27e804706960bb4011814f0312046c2638a410a2a022c5778a7d20262af40bf80f50d422444811808e811701dc52081f10311008e0c4804700ee131c32a865309fa0c8c5208657037e07cc011808b00ee29040f8c6550ca613f419185150dbd022e329865500ee13fc08d84fd008e131c52085150ca2193c5788aa30c1a00643b59067202a06b408685610b6616bc0454023837e01dc32b818909c613640178047098e0e8c32a865309fa0d2c27f85e71482194426f84d300462bc43068475083e119c49d898913162594291859b109a1d244584023948201dc2748047098e195432984fd09fe046c19184e309b200bc1d18189037e0df401184e309b200bc0238077098e0e8c32a865309fa0d2c2f38a410ca2134c4df860d08ea119c49d402386fa145436086e50dce19b4381802300422a1c32a86530ca224f40f8894083e7145436f8aee83e3096422683ef03ee175c06582210edd06fe0238077098e195432984ff001e03fc3714189805e2c6c0c4910d148200bc23384d90bce134c23a804700ee131c57684e30746137c58e841f082a24bc0d9c00b09950626520802f08ce13642f384d308ea011c03b84c715da195432984fd069613fc08d865109be0bbc176814f1516404c0c486a301ea03dc106821703662c7420f841512ca16644b141b380ee011c26380090dc5062652084670a2a1c1c0df836c813f049c085408b8632260203bc08b00ee002450f408b811601dc26c85e709a611d45208467013d01de5208515014e01dc520802f20ae132c0088a2080ef290403b815189960e1400889c6814f119c520409f8caa194c17782ed21a20004005891f123a056427687f480ef145482b40478caa193c014804700ee041404f8ac3014e06b418240a7808e06cc04f8b1900522b0c03b81051482138c26982ef05c6029c1ec81e30f061fea053c047013e29040148ac30a324074023809f148200a45618519208a29040238029013e2b0c0d98b19053a091a04fc0a7031200a417482ef005e068c03b8105008e290432a865309c613641768055013e054427f84fd03e6053c00b834f07460004265820d103e1e3401a883703e2151c1f780cb0d1201d20a8c09f00520ba4177802f0346011c32a864f15860f9c0a883ab0ac21e0a0a8c077008e00bc58880291586041452086550c9e0544182c55d0609054681884c8813f06cc03b8105008e00a452082ef05c606b40f18307013e2b0c1f381511631027e01786550ca613fc83e811b15f61b5453f8b030a1605fc04f430780ee0414177802905c6078c0dfc6550c9e0eac2ad41b380ee011c52086550c9e06cc18390d30aba06b41d58105005e195432982ef05da06fc27f84fd20fa053c57d86d514fe0d3c0bf8ae706fa13220dfc029037e2b0a183c0a7036601dc08280470052138c26982ef05c60f640f1806903e62b0c1f385e883e7195432982ef05da13fc27e802d029d029e03b81050052290427184d307b6434c0f9844b060e1b5405389f2860f00a408282ef05c6078401786550ca20c1c83e887b10fe2bec29085d48897290435587d5140507ce0148077020a0bbc17181e109c6134c1ed8047148200bc5618b110f060c1446984c083670624023829d005200bc27184d905de0ba4409800b000a004c1d381a703e606cc41841898caa194c27184df09fe11dc27e407789c6134c03b83db07b21e8c32a8653089613f427f84e30052290426f82ef05da0ba41718a17031211de0a5801306a90dee1bd868a889701dc023847715510a760178b1114820df41c2848b15d501de02380771552))) (q (q (ReplayFast.packedGroup 6 0x15740d6876b2042409c8118167004600a486983ab0e5e15b201ac0230052434c1d5872f003e01dc01a850900722b0c36a876b204e0c4c3ae8333000e26ba01cc03500ee142432a864f005215740d69024806b195432780290aba06b400f8077005e2b1428b9024805300a42c58adf005200e400c8091003e01dc011802f0c9e0bbc17480d3052a00d42b385210176022404681a3108a0dbc079408d8b162b6c00f88010cae06ec54f408980ee00bc00f80290b1600e400c8091052a02ec30786110a42159c01a82e905c60a3432782ef105e068c0d3804b00a202240198795011a1eca069c685017701dc01786ef2042408c14a80390122006429082e905c6007c014858b05de0bb454b8077005e1bbc0b140a988be0eac1bb402980ee00e400c8029012200bc377801f0caa194c0548b1d1592148405d84ff023640843b6902320f2058c0dd8ab30cae03d454740a98072006403b860d052900a601780291635023e1bc804987560dca01cc4c5149201dc31580391652162c3d24039805e01dc3158b1f003e120432a86510c1a00e404780a900922142054c02f163e007c32a865305de0ba40ba81a3220a0aea047c5950b2600bc58f80770c1a137c26c80e3217a004420f4039803e120403b808f04de09b42ca85930c5600bc58f860d0c6218bc37786550ca6194417782e90a8e15a42b580390ed6026427f90150e52046c0548215046e042455a86570222068c1c68824815316542c9802f163e01dc30689a5003e194432282ef05d2085c10785a50b42112482f84130d52003412881a70ba620aa047c5950b2600bc03b862b163e183400f84810caa194417782e3011e0844479854701a6078c433408f803e120403b862b005e2c7c306808f0152194c32882ef05c6038c2a380d303c6217c38c859b112d038e32a86530ca2263c459859b12d102a632a865309fa16540178b1f00ee008c26f84d9083e0c041ba845f1101023e01780770c562c7c15d8049871a002c2e940398ace1a42014c60d1645007e01182ef05c6007c014808f009207a40b784d90072134c2f9847902960dd2024c039004600a426c84d3079a0ddc1b98479050e052c0b84039805e2b7400f8077005e00a404786ef004619543298adf153e00e42c38ae10c1a408439b9099009213f456d85670a52149c0ba8379061d0126570808f15be195432884df09b20c8c02489b106960d0456d841f159e159c20e4049811e2b7c3b5901500922b6c09380de80930064570808f15be1954329865109be136427f84c70236107c567810b082a151c4b440398052023c56f8077005e1bbc32a86530b262b8c31580fb10de13f426380990646253c29f401f803e05cc17480290232084c0b78115011e00bc26f84d905de1f9c07e81ab0012232c0a884230092288c2c985ab15ba0bb4174823300ee038c570401f8052023c01784e309be0bbc1748295003e162c2c78039015205840b840a98052023c14a8023003e162c2c78039005e138c26c84d304260a1c08b847906ae02a201cc0770012288c513860d0da6006200fc029052a023c03b84df09b20bb4174801f0b56161c01c800d0012002c465841f046601245118a2701c7195432986510c8a183400c88ab12d225b43d386310ace15ac12a80e3089a175c3b986e1043629ea01cc01f0b0e00a414a80770ca6194426f84d905da0ba40c48191046200e400883570846045c3ad831f0606289c30681bf036625042cd81328367195432986510366166c4c7852310a906fe32a86510a4a228a01cc2ed003e161c1748029052a008c0c4819104620b8c0b8828f00ee00bc32a86530c9e138c26f84d9083e0ea41ba8373015a00e42e4831f022213fc1ae8003009204cc0d9860d144d06ce32a8651108e148c4b4403989c6136401783a90b0e137c20f82ed05d206240c8823100ee1954329865105de171418c811709fa05640018049144e04cc30689c7108e00e43db41918b0e01dc01786550ca2138c26c8013001e41741d48049144e183442389690a4624ca0c4c02f09c6137c17782e902c31f9c0d58657000a03f41ae8763022d007e2c9802902c2007c0068009045d007e047801f15be239c03b41618052023c03b800b0f690546004800d032208ba0a5c02f0fce138c26c910681e7193c2fa85ed109d034e03b80190c5614242b386910cae0e340b0408f8e5e008a03bc02f164201dc566850d0caa194c0478b030eda139c83c90832126052c58c84ff09fa046c1918313075603cc55b865701a503ce32a864f021606ec0d680f28297052c0178b2100ee2b34286876d20f200bc5908013000e2a544bc89c0829701dc566802f1642143404787751656139c844876d20f2195432884e309be136457a814b06a621b420f841505f2243c28f890c8297195432984e309be13fc27e811b06aa052c069ca95048a03d2047c02f164201dc566850d0caa194c0698b1909fa131c1918af509ce422404782fa81a72b940178b2100461cbc593856700ee2b34286858b0b1e2cac59685cd20421dac432873309e60c8c18e893f079a42fc0e08a0880ef034c58c8029004601dc1bc8373079a28241d5802f16421cbc59385072042219485f81ad038605cc55b811904262b92069c02900ee00bc59084c715ea023e1c589eb001228aa03bc02f1642008c014872f164e) (ReplayFast.packedGroup 6 0x18b628384e683fb07f4042461b83aa0a5230cc4af017a014c1fb83de8c2b346428c8d048c27075408a43cb87960dea308c1bb087d0bf619582fc8c1f07e40f44495891a12541ba436586fa0d921b6c51906d917d619485ef85fa43ec550430f82ea0c3a213c34b063d109621384d5084917b61be85e90812415a2f5c5150a3234522f4c50b06fa1eaa2f1c329087102b60ca80ac8baf06b42b145d5873600ba2e9c5d30a2e143469b45d39a2a14246864573875610c20f5c50703d504d6287813481cb03942b94249858a092206fc50701bd132628587ae820f142c083407383ee01ca122c39709910556122811882a7055417581528147097c05141f383e60bba07dc18301f517460ea85628a430a1c05b44bf8a320da224cc2af0a410b5e16b84be8213114c084409589320252099c13309f1172619a82fc8b4315d427f447d84ee134a039c3ef00e61a242d0447b88fa133423d45c7892218922e2c1f903c116ee0fd82cd022207822b9c1f707de15ca0b6c19302d916de0be88a4853b0a7430443ed8a260fb22d6c5750b5217f429944378a1e10da2d4c5750ab916961e983768b4307dc2b745858c5616ea2bec39d06e915c63a3854e8adb048c387422b8a1208aa14ec58d053915ae16d8697013915a6321858d0c811566227802e8a8f07e40d545459afa10546b9453f82fa03d2225c4ed0895149e0e981148a4b070428985508a430144182451f8406021a20dc419083600ba28ec39706e913ce0ed817289db0c7c1f9832083430ac40fc81a0862343f418844e586ea0fc41bb44e387ea160a26fc28702e112fe25f863e89b3144c27344d383ae072401444cb8a0e0262264c0f3095e0dd2071c2dd05060f6407144c7867e1402262c13f0a01130e0c380f48983143c83344b783aa157a24dc41509361ae2076c3230236140a033c0ed01ce0f3403344ab82421efc319422b8c1a08aa254c17501f1129e12f811684c7098c12d8116893f0aac156853889170cd42e682fd091613e2124c02904f20922249c0b108ab124c05041a986960c720d2c1a505ce06a20d7c37f035d11062888a42819707dc1f780ca887b1104267843c889f1154227831e893b133426b83dc833b06740cd802889371c4417e448ba1121cf2243c2f3153a160a240c585153a43121aec31d064211441ae447783fe069c179831c88d30f4c1b9446388a6178a226c4510875112e1ae831e889311241db83bb1f6911267e383b31f75111607f81148633071c0b48318884305c40b9818f03160744014441d827e098408b43fb82d22a6a18cc13f02de05c4174810303a2096c18c43e787ea069c0b7818b032643121ecc2d5059605ca1d4c2cd058a05ca071c0e30c110e9e1548170874b12ec1d1c2d10c7d0e8625d82cb0c7d0e362ad856303fe43121bdc37306ee01de18e8321095a01da1abc37f05f50d4e0c9853886330a8c014430f835a05ba183c28b01690c1624e80a0860719e43a24301866a0bea17cc07100410bce1ff858285df077c08c42bf89520afc35442ed9f6e0cac7d442e9827e045a171c18f02e10b261f883dc858719c437542bb8cd619ea152c32b05f50a7625d855883e7074c0f981f4852b05cc152816e851b071c104811484b307540b742558292045203bc45100ed091e14580b68193075412b40ad84fa05c2029c1991232014c15380ad00120322122c17303e704540b782c504ba07ca11ac17303e605ba118c2cf045f12e406e421b859e12f406e420d859203720f9c201054a00a20f8c0ed01ce074c03241e392ee1a9a0dfc5350a6e0ab40d9c49b0c49069e1fa855703fe160a0d1c32909ee0c4c0c8d0930e79062629a816187f6160a0a8c1d502e5052e25c80d8815f0b2425980af01b504ce80a9027062a16c408641098b8229aa07ec4b705a2171c31f40fb8a1a058a079c39706e5038e2c4862681a7060c53c894d02c503361a68502817b075435240bb8aea024416a855a812315d42af408d8aea14da044c147047e045a00cc019134d01de00c80cc8073006438e40358032431a017c01909c900a600c82f28047160c2be81ff003f06340b74019947a164417782ed05d20b8c00f801900462b2c2c78a968047008c01490d300321cbc36a8077006a17bc1d585ab0eae40aa00cc039003e00bc01186550c9e00a42ae88070032195c397837a80731954329801909fa0c8c011801f0c9e00a42ae88070cae01dc01a85ef035a434c1d5872f02c61adc8138039062629fa01cc6550c9e00a42ae8077006a17bc011801f100e194c00c8a7109fd006601a8077007217bc01186550c9e00a42ae81ad21a60eac397801915b62b443b59021204e408c1898163066605fc4d8800514f5006601180290e5e163c2c58077006a17bc86983ab00322bfc42b8b288033008c014872f0b1e162c01c8077006a17bc2fa826d0caa193c2ae81ad21a6194c328860d00321dac81090272046022404680bd131e1bf40b1852306de05d4253408d80ee00d42f7876b204e00a42c790d30756208418b40898b1e008c01490d307561cbc57c880d062d00e603b80350bde008c01490d307561cbc0178afb15ba11a481540358caa193c014855d035a008c86983ab0e5e007c03b802f0ca600d427e832300722b1457d851702ce22f4189403980ee142432a8653006a13f4191864f0052)) (q (ReplayFast.packedGroup 6 0x39c0ce44d381ce134a18cc0e706310dee073837a82ab039c0aa401981ce006201cc0e7007100be073802e8053039c01444db882a40f2248c38f06e50bce073839706120cfc19e833b048a0f2c28e802f092214cc29c820505e5012e025851e883f15943bf421181ae28fa075c6d512fd03a628484e681cf039c525858b1475039e0748a2d01ce084451d40e99052165427080e909b603ac20f8a0a81cf039c07480b09053004450548278a1622da412c50b0ebd208e09090cf0219208609080f6903f41fc08744eb870a06e427547c9876e07043e448198a32058a1dac5130769055e0ab8162902f06e43e848158372042a409c13b022d1f8625a843a8d93100c08c82d30051175619491008b370dfc81e454388b229aa201c11703f60462156c207010d094616f82dd0fc10886156862483473b142338ec88107100c04140a582460ca447481a30baa0c4c47683eb0dda1bdc813905b0e46420c07b84f9021a042c14b82510b36087c3648221014a150c3b545d591d2148c0d1425b84b6175237ec6fd02c5025e0ce80969023048484641cf839e050c08947e583b21f92406c28d0ab907d647b81f48ab315641ef480b84fe07440b9480787ea155c522448f891e11ea369c6d30161200e21e843b08a20c72247c479091e0dca400c1391001036e03280db00d11f7e14882530fbd082e143816a8107082c0414801838e04523ffc2cd03fe00a21eac3d513291fee2ba84978a6e14cc15884970c490dae1bf836a8bef119c28a85f68feb12d41ee47f186862a7427e47ef896602d23b4cf8303863d42187c1210c660c3c085464d879a1aaa072c64d01c9034e28680d28ebb0d7c3ae41f38a1a1da20f8c1f103e51fae0d6805c80a70e74029857c886b0b4c0f44393872611bc21a47e9818202c2293c45f016d0e4e21a846b07250b16489852703ea08d416289968fcf158c1f3c3e70ab91f960e5802889030824240471b83e21c6a3f1c33502620be21b8c37906e100de4ac803700411a463488d75000a2dca348c00f00062eea11ac1d303e21a4411a47dd8696140a3ebc3ab06e1199e0d484270696052425a86670a051f0e0a48116846b149c0e987c304691e0e3c1878a8fab15d427e45b78a2616da30ec61d0a691e2e813901506261e2c085468d86521a5484990890d191f4e0ba87d08f9b3c9c2888f228f97064c05347c78376042c27785508f87090c0ee81188b03140c10485808f7f0f4c04847bb88be15f23dccd3b0a2234aa320c5090c81186630c857c8d2b1a8c35686948f6f1edc7fa85191f211ede28b85151f111ed63da8ffd0a263e423dac5170a1e3e3a3d9ce310a2e39ba3d8d0830d291ebe785850f1e211eb679c850f1e651ea631585f68ebb1d7428a8ed88f4f144428a8fdc8f4b065c13d81708f47144c28b8e8e8f4314642888e388f3714642888f788f2b146428a8e3e8f1b15d4280478b823616e23c4c39d0a71180e0cc89190afa0e7430185388f0f06641ce85368e8b143c3a247838aca1542016c02d0aea1c723bfc1750a6d1df60d680908ef33d542878f528eeb143c5f34773832609623b7c4910a651da628b851320151d8e7cb850f1f251d7e3af85150a22402a3afd0050a1e40023aec5110a1e3b2a3adc3bf07921d5c017460b8c1614e23abc3990eab11ac1ba47538ea614542878e748ea739ec2888e8e8ea305d40d687d08e9b1f4c0b5474b8a0e401a3a4c73f0a511c4622f87108e8b1cc43b28584818f190c063849501351d060ea81548e7710547ec472f835a419a33fc67f00b91cb61eb81a88e3f098c00c471d87ae077c2af471b83a6055238cc3230ea51c5628689008e230de41ba470fa0b62562207c38b030e103a37ed0970a551bee28390be8df305fc0b146f586fa142c4a146f192861a8a377c4730af91b8e28883b720991b8683c89508dbf1444273469988e60dd234ac1230d3119562868f72805b0f5c0ef894b005a1a54034402d87ae077c4a58069005a0c7221ac3770caa0dd21a4c43506920c7a033c3cd00ce0dea1b7c0af00d901de1b780768dbb0d1c36bc435063d13d6326864b09e9181e0a4894a838b181c0e246d58cee1a8a06dc4bd01b51b4e15781708d9b10546e946c5882a3142360c45f06e91ace85083128d5f14340b2441f883e026a355c47306ed0a9619582a48d4f143428b8f428d4305fc48d404986f20124189469d86521bdc375868d8626023c346469b8a0e14247f7469981ea0c3c21f46978232097408a4695840e1a2a348c23f02311a3e3478fd30a263dda347c5070a1a3de2152ca9905491a2e08a811904ba0562343c6870a0e143c7a146879e7e14247a4468586560c4a207c4e720420264844873720b6103c17d4429882a10a2338c9590ce20bea33dc5090a1e3fe2207c40f0a5519d620a8dc28ce3148c27b4669847a0462332c1d5023119861bc87aa8cbb10ac1904657864610ac18f407380e613da1c9c393005e0efc1b942ab84ee0aac0b8465587920e4a232c51108c918661ce86190861172687185c88bd717ac69585171a11194e1e7863e8ca31594282464f86e612bc23c4645828e044a30cc4af017a186426b83de8c870aac15181708c8318342fc46398a261db231bc7930c691756162802887270e4c2ea463586560c52318c119132e045224ec4d7093a0d72317c2d301b9) (ReplayFast.packedGroup 6 0x21c29b43c387861b5a158c5370a66021e15885c6808b138c079857e804b081c1fe8045004a021a3ebc2370f8511860ba897e8847202c014433b89ae1374211833b06120fc42304395872a217a3c3c45f0fad138627083728883218422047778c5a0eec3ec45258a4a159429b464789da1ddc18f45c3907a191c41281311ecd0e8e2e183a28db3162c67b44fb8b1637e2240c4fb09010e661c5889a824f12c436c409f813e248c09343918c1a1e1a1c6c399072200ba170c38d0c2e18fc2af82e115ad1cce33187330b9a233c3ed489ba11603ea44cc415118a1ae2412c1210c8d049e09384f68eef0d1c017475f8bba05342d040cb819614aa3a5c139027600a232bc17d20f2241a1f7c33f10f104260848261108a0c7a0cfc19f0cae2372100c4151cd5075e10083ee839310cc3bb40db904a1d7c284874a803307240eb8019106e05c203dc02909a601ec06d4897838e225613b8028828b18ac0a248938a2a1db2245c1310915224609181b920cd0bc617889ba8bdf10542f7488f84ee007e00f8028911b145c04c488b850e13ca07ec0fd074a0c8237ec5170df922261d986e88a8305fc2868540910f11cc05b464b86561af22cfc6490c96167a442c8df10311bc635186ad061d0b1e1bf86f10a7d07de16381f68a630ac4298854691070ff404048818716061c07584c280d70e74234404b8b4a11a41e984f303b602bc0b7804b00d51bf68348a2e85f30cd417c418383061bf243fc23d005113962728375073200ba36bc3d1005d129e235802e867b0f3c017414b867a1b5a06cc14b01b212f4190426784ce129a0a2c507028921f616f815890970eac0d681ea8f631d1c2a84769a0f21ec22c0c1d1005113f62c084fc8db71da436d8d028ed31da40dc81c11ed104ce19981270e6604ca2bcc57909fd0d8e20a83628dfb143437e462388b2188a423c25d1095063e0c78846808f1454023421189a208423d4c50f0f511be628686f88f0f14343c343658a160d9204bc2c7012d20961af8824901b071c406487b84ee0b8a43cc3d706391a8628686a090ef071c00f48758c72197c1da447788ee0452439d0cf021521c60ac815304ba0462069c38b01a521be0be83ec8db7348c0dd8d0682af14640ab45d59e521c7c775456f8db615ba250c4150ba90ef625083bc90db0f4c355486b824205f432c4829905205f40bf8c4c906306e438f43bd877a11fc4eb445388a638e2417c4331d4d20b66a2882d1a85111e223882f106108161028582907b191c5ff8123179509e61dd883c8487030c13c80b0847f090c11f802890d3141c2878dd88ab3019c248851d048a03cc17983cb091a1562024c3290091219e62d837f09b50a0e14180289027209c1c280710dfe19cc53c46d989a21b6203cc07901b5065617281950405196632c90170f810fe640988c286ab0fe422c835490c7061c4c1422f85a608ba417c1210262362a390cd4d08663562385cd57082a352a36cc3cf0719191e5dc8f17024e3b92223cb77105e2da2160c64705821b62015c485088e1c84385802a88a706ec0e18ce68467040c007823288a3114422987d490c31c048138a6090bf0e3c0174491877e124242ec41522011dd63ba8be090b718b41dd87ec8fc30c7c3f0831c90af12f4031862e906b145441a43f78a2a0ecc41a406187ee018242acba906fa2eb2428cbbd0a222f02427c13b047e044a426c3291541212e12581390051204e44483168eff08f440942238446006235fc4dd0d7d0a8e112877e84b70a8c12d484783160f64014484588b217923c3c38b030614b2182c3b306250a9e3528787034e10c20fec0b701660a9c182406180c207f20cfc5cd033d20660be88188f8306ec3e04369876e14441bf83688ea3029c3a88256908701c41c280d28a0b201c282427b87161eaa106c0b3041a02d2101c17102de0a0413d820290830a2c27946df87621f6436f483f8d561a641d5837911d120ee1bc86988ffb424c8448313011f023c17d430788e60c1a024c76b1372409c0244037826219ac82d80368b4719b481383330ffa0c4a101c1c70051013e02785a280ff080c03f47fd80b6008201cc215007205c2311c4dd08a60c7c1ef44af895e0f721d3c62305620e9a30bc2d50c7d068629981a10a6d131e83584c704d2185c35846898ffa0c2222dc451005d07de15480288197032c34481f687df09a4014404b87fa012a135c45b04d617920fbc3ef03ed20e641d88391f1a061c64c483b9e4a321c0c18ef4907305fc0be8cba906f0a8c1638028906b119c826455b8aea156a2fdc6ab04ae11cc145829c8baf1e4c55042ad87ee0ab20b3c5fb02ce18a42eb483388b20fcc01748319ade049c6bc482f82462daa176c2ed06660cd47d2482d82422d92415ce1d086638a2414cd7b030631021dec3e106c20ef23ffced102fe3aaa0fbc1f700e908ce17382eb04651f9625783208eff0a1c0b9801909bd1b4e0be80f88ae309ec36940ab8a1e02aa0a2c5670ae21daa0a0c141028a00a21b1c7770dda1bcc81390390e261dac17f83630d711c7e840810a81cf039c38f475b81ce1f923a0c0e70ffd025e073809684b7039c12d455981ce1562364c0e70d910e4e07383928dab039c3a044e181ce1d6a03bc0e700ed0f2e07383ca8837039c20d447d81ce11f2124c0e7049110860738420833b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aca075c1b901d6329c59c8513140903ae0be886f17e603ac31947c5875601723e0c3cb1c1d1e6619587fc8af715ec1ef47838b0e32a23aec32b0c661ff4351474d835a01a238ec3bb11821f02371c17f10491b7e19587fd0de119960dc86f88cc715d40d085ac8c5306ec28990668c2706ec40d440f8a0e103a303c513037628122f4c17d102d17360ed816e838b07143ef40738a32139c84980990e46416c3358131066625e401086df0fee0c1403944f98f26276202bc3a100ad12064388664874300446a0415183aa02442d483a102a111ee0fb83318aea14d2178c5cd026213e210ec2f112b1015e198805680b31c241b5405780ae37b40768df1115237ec02c85151bf902f60e6821c80b3139c84989d90392217c02c884d1be501666fb8ce10c0e2e0a02bcde51bde37b46f888a900ae22dc3c140579bd6015c45480ed1be211ec38d858b00b23b7c67e8edb0a2a119c37184db1dae0dfc05e8c7e80b3162c6f88dfd0a2a01643328613046e046c6fc819f1be501662c5805888f737f42c588af09ce42242d983230d7a37e206cc3b71069015e454805701b10d2e429809904da416c3a64341829209541a581a9100e140206ccdf11bfa119c45c8df4810b21e438e84811295015e6f588a901da015c2c5862900b337c43ae8df9082a10e419185e880af37ec6f880ed1152162c23d83410cc6199c06c8df7078a0f8c04288af19c237a46fe8df908ce105426d83790ff602343e2879902ea016402b8156868300b41a04663915e1dac3a388af0cc637a21a0c8af1bee37a41a087c98cae18e23c1c4e70dea37d23b8c50b14a91c661d583230fe51c3631c902520f209b407b821704291abe0a487dc8cc737f43e48ce08cb7046c38c4629914e1992305c2370e8915861d8883489530c8c35e44638a22142c76744138cbe1aba1a0cd410012315a076c0ed0663163c6f5430d88ce139c84490710d7a413418686b88433085c25481be82a71d1c3c140ed9bce37ec0768153043108e619185b2843300446af4153915237946f882390b16054c6fe83310a2a1dac33180990e46419c0d68df31bf237bc10c85cd0dd210cc2ec85650b6a0eac6fb86290ac10cc60918df282a737c407688a902a600446b68b6705b70d042d941539bca08e4454858b002e054c090847b1be237f428a889308ce202483c823708c603da11ccde5115203b46f8858b0472001c11dc01116cd08e630581211bfa145444987311012419c83c8713047208ec31980f7052e07b400884670a2a35a45088a0f1ac60b6c37484330bae0eb41d7840d0662104c386460b867e17a62d98dfc8bb30ec437445af8f1a28043ea441f82421fda076cded115237c4076841e88fb119c45c441f9dbe119c28a84e70e0e0dac6b5800918fd03b60768de685ef145421984e720e20bda076c8a91be2107c076847d1d9a3b2419485ef1dba162c75c40ed9be203b423ec4670a2a1044273870706d631e40048d6288231454398871308ce10cc17bc5d7081a0bdc02340ed9be23b2475c80ed116e22bc3ae843308222ecc2c58edd10ba0d8c1918cff0f1a13cc0a6847c874b02441d285a888230c542c58edc81db10cc5378a6d09d21dac2eb90270cc60c8c1938325062e29841d583af1db21fcc76985e9082a10444ee870d0b961dc407682390bb1107e6f288a908f637c43058dfd0a2a026481c841f0b5e16cc19182fb06fa3ada20fc51501321c8c81c905b0b5e16cc19182fb06f23ad409180f5083e13da2d7c51508ce026482d85af1706145404c90390b660c8c35e846709ce1c1c1b5858b000231f22d9c8c5063916be00b81211012162c4108153046e118e10b821504da196c2d785b3101e118c402472b86fe250a305cdf11bfa1454233809920b6231c30588cb0e563adc45688c88e5737c423388c71196224c84188550e55232e45c8bac90ab145404c87ffa0b60c3a395cdf10a2a139c38384670ffe2e8442a872a8fff1cc4389809920b6162c40488210c6608dc10b87ff042a1ae413685b30cb5182e28a88c70132416c30585930b2a2e8c464c121101220843199067047208ec14b821f03da297452d90ac918f06a4462c3ab1069182e28a846709ce1c1c1b5809920b620d402383ab06f206a43058b6700122cd2305c7310ef620244108633046e085c0ba821504da182c2fc48c38756251a38cc78d0e32023245ec2d700d922ee1be8ab8916f14542858ed28107020c01848b382ea09b40df8214916305fc11548af8a2a146475743618ed61cc420a8433204e1c4c3d5840d06c20c5a456c4150bd1226e1bc889a9157046c3c648a98b2237aa451c11b114520260908808914f07541d1487183aa001c07e8115101a21c21d1c5a907460242451c3230f19228619985d6913f046c2d0489d82920d2c3c6489b82ea023232ec115022e06b411b84370e8a0eac32e488f89ce2186849885f886618d22a1c78d0a8616820c8caa10322340223ec47d04fe223a250c43309410c5619585ee81db409c80a831501da04323f9c7d50ab6172c3f944c9876e1322260c1c3098120f60dc80fa904b143450c47db8b223daa0a1c0290286092a3ecc32b0a2e175a22dc4ad08b51b5e1d884a28aff12d401743a389760e8a027c415009d138e37c907312f10aee15d805c867b0f0419e43fd87ea03ca043d0650a3a) (ReplayFast.packedGroup 6 0x46c0cf44f99c2238ec32b8c6c89d714647bb41678756059a25fc4cf07b90f8628c8be6877b0f841de414384ba050a043c397010d12b60e8889688e3133c311446d895a1f9222dc3970a710136077804c82cf145c0b340e181c215aa22ac5130f8d0ffe2648e0c87b733ec67a874519f10d066ac800918dd0b1e1bf82c714262212021c89d0681009e1eb887903b6157c034816f07fe009c021851e809b11541ed845b10da164402687f3000e01cc5c5445b8b223904026886d0b220f6c19487f30a32175c3c5404d8b22013472343db87b611562c8804d1c8e03ac3a8805687b70f6c02680eb0b221fcc7228519001a391c1ea8c5e87b70f6c436804d0b223ea47b78da10246146400487f719390f6e43685911a9238b40268e430012391c09182c718bd0f5609187f68393250c27340b98a22142c60f40a786ce2fca026c04d002202e40e483d5009a162400180a702ea095c0d6828b09e61644075800907b611542888fad17e63f6465386f1082a0dfc47844558132416c3198be916720fc61bf897087b712ac5f6404d83920f5405c859101d60134722800704ae06b414584f30b2236ac4028b6e8763144427c404d809a07241ea80b905161644075885509e636ac1b3c51100c70ec41ac404d83920f54053817504ae06b405c828b0b220f6c1f88015009a0d9c05a80b108da018c323831d0686116a1f8c4ab17d50f6e0e483d501720a2c12b894503520004031857102ad0f5636f83d4858f146416343d58fbe19641ea83db10da1fcc2c8851907e225c41be8e4887e314644b8837906fe00243318607194d0f6e2c88b8a87ab000c32c436788e2035c05943598ed64134813840b062d0d3e80a87fe83c3305c2838c1483af10cc72f41c981d6015a0abc493016d03162c68bf68173164405c8ce8817715941ac40b98176164405c80eb00ae391c06287510fe5031628c8890817702e407580570b2234647e187511f863dcc2f48ca10012369205cc0eb00ae21b42c880b90176095c0d68e490a16419c0628121020f001c5c540c58a16419c09080c517d2000c6d040c58a1617b205dc0b90b2221b405d80c5020e142c2bc86e30b1a3df2083cf77020e16347ea41078a3215e205dc0b90b2221b405d80c59a0a346c0838824817702e42c8886d01763924716866502fe1ad482d8633018a2e2a05dc58d0175031600386650d7606a400083ab0dea13ac64e40bb9f723dc40838fbe8173164443680eb00ae02e405d858d061603141458257014e1e940d681d902ea075c191858902ae156c0e48d211a3e10cc42e84ab1a2e0d3c5a941c98aea0ecc3598817019e1c0405b845f0bfe1e741b340c5818a348430a85890bae1dac19190150bc903161d98589102e1adc38080c5037214640b1889b097d03161d9830b1efa3dec0e484330dee0d8c8418f6f0bca0d3c1f88bd5035a17ea05dc59119d21634075805710da164405c857501760a2c12b80a70f4a07640eb8e4307aa0d0c1a3802f08da187c05a8533018a12620abc3f307b611c425e8246817703ac02b886d0b2202e42ba81051c5a06e40ab855f017607820abc3ab08aa078414282d30a4a05d429381568a4b15d429a8601016d11562ba85a90b5a17f42a540b981723474288876b0eda405483c84551a0a0c3c5a9800319a91156288876d0cbe06ec303881916a6000461840b9817214640dc8455140a1f745f98001194d11561db851907da0ce4810817506f2219429240b9820a16ec1458257014e1d3c3d281ad02ea07e40f482d3016e02c422f80b908aa000c2e2904d20ce0edc0908bf28b8b14446538bf30de201c433b803a8b773de44078bd5000636422bcc793039107ee2dd854283c315d42e281e10c3a07ec1758579108a1e321f8c5a9012216b431d83f107b521b607588558b223912412c58d1a411e2e2c68e4e8efb1e2c3b545e586161e343ea811b04d217943be810a902f0ecc813881706460c1240bc30b0f1a1f542ba82690bca1e2c3bec6bf0ef90fa628588ba80570fa401541538776070c0a9480f838620162888a0483af1e340eb87d48fbb14640be8a1886d30bfc81d83688ebb1f8c16183008e3f00045c540eb81d61644183c0091a91014634c830700a2029a075c5911c0603ac36fc591066f00446a4420d8a1a1db2075c0eb041a1aac34c886d0a620eac19b85910cb2000c36f8f6f0e3e2fa44358fac8e3f32cc3038b3a8dbf0de415286df0e3e2d1428985890f5610545a3471f86f20a940be83ed17e51b7e1bc82a517a919662c88d48866f083407586ab079a318c075820d0a620cdc2c880030d560f3443686df02fa1c7c09086591f751c7e1f68c0c8dbf1aac1e685911ee10cde10680eb0d560f342c88da2841b0cdc36f820d1a821644758817d00061d745d1471da0f21a72106c6df0b221c747588003041a3a8a38ec5911abd1b7e07580670fb903ae075859118bd078e0be812103c62052075c0eb0b2214c46f5420d8dbe2e8a075c0eb0fe622a42c88ce90b1a1a641bc86ab07561644239817d1c9e10cc2a4871d0dda392c33983cf007e02e410645fb82421c7a298c4730d320a2c12b80a70a6217ec16a860881d703ac45447df8b223902075c69906f21f7c2c88e43079633a46a4800301d51f7e3558473128a0f243ef87f38b2238b23efc28b04ae18bc05b47dd8b22)) (q (ReplayFast.packedGroup 6 0x441cf845b1c86028c1cf87491c82115c62f445b9f763f745f98fad1fb61f647bc44578eda1dac32b902717aa217c7be409b804a11d426a848d04ce026a1cfc1df05590e562f6861c855b046431882cf008301b403282ad022900c601881f5058a00c6018806700ae00c46a48d43005a351c03387511a9e356c233858f1aaa356432e8853106a206c066811104da0eac61e8041102e0c8217bc39f061100c66a680311a8d05267198e3d1c7e176471c4031869a052400380311a9e356c2338d5905ee352a0a4c34d0292350c0188d4f1296046c17781df16ca01cc2a08d51074a354a0a4c149069b163c6a44149806235546ac8d5b0bb2353a066c119022e06b408d870c806300c46a0407d8f621daa022c1310fed00c66a680251aaa35242c78031004a1d24066804500fa00041a64045804a162c02240cd804a355401880250e9203346a481490002354461e8d53081e352a0a4c58f0e6a0522066c0251aaa001c00680311a92163c01287490e6a1db483c87310eca1ffc0668395046e116c6ac43958e6a046408b81ad02361fdc3808e34819b3a247408b9d12f238fa018c0251aaa35242c780250e9200c40668395000201f603e8148872b00943a4834d80fa1db461e86571a8d0336012800d000e0e5c1ca834d0612115c066811b1aaa30f46ad8d470a1e1fda018c025006235521a8c1f306a23e62018cd490b1e225c39a8031000205265b28d4b0e4218da018c0250b1e005412a81490f8600c411e8a450b16191e3238500912f00946aa8735000e003401287490eda41e43aa80f5023604541ca84dd069a225a3aac8291b36061c621446b9fde145c7c1435183e614247cf402587a6077c01284688147143c2898f7e80fb143c2898e3e806313741a8807d014600c220cc41906110f462878e3e87872324235439591960f441e183950ea9232e108839506e5232626e85db069a13f213ac43304e9230628785131d5d00960348025022902ce0ce8536806b02dc01a80b290ff055440584df06f6071c073885721b215c443f469386420844401448783a617ca23bc4770412121a247c3cd0d2611b424748bb83fa0dd2424c50f10910a7e195837f053d22e619588af8ffa1f3a3a4c7491c1d225e52285008a4f149c2f947499c061d242c88896914f143c70a47498e92380c453858f0b2222bc1d588b90be606b470984371c2922e66ae8ea100062e7c18a858b1d3d22be1b9837706f2117c709843311321d32456c41504f522a62198278914f220470240cf819e148244ec58f1c05226e2f9854709bd225e70a85611c11221626a84cf08e90ff60798245010e0ff41ef487d85ba0b9c0f4829480a30144298446b88d6164a41dcb850ccf0cac33347498eba383c3a48e00903f20ec17d47499102380c28987488e9b162c70847499c0a163c5c2888f1c250a96355869907560de415246898f261a122efc17510f916161dd81c107f111ae26e834d0bbe13f222dc4330b090816446860d0e91011628e808708d60ff4022820505ce189422d45f587761522011c0231c0d04ce1438918804738246ff81331c06008c0758e14849717cc26f81d90a8e0a8c172824b21b1008e2c580230d121d342c78e0b0bea3814194881f10ba10cc709481f9e963a7c21985f3035a076440f82a30f5f08dc86c45f58a8a35cc2fa8d7e8e9b145c70046898a2e008c075874d0d12021c07984790aae17ca344c509002235ea00fc75b003d008e0118ee31dd2143c2c88eee804703ac3d7858b004511e61cb851d048a11e426a84d7092a1a22011c0eb112e224c34388850046163c44d850f1e4212847a7489b9e3612847a348979e76143c79e489391263d242898f009127145c2878efa8047021c1fe8022910b3d142878f4c8267381c7018dff0266163c7098e0b09ce424c4268e048267004444281331af122162c78d7e826704cc0038b68910300446a1487d86f208aa3aec0031a851d360088d708ccf1ff4273406f80de1d322fcc38d06e504ce099876a8b7336ec0048cb68037006c2fc408580e202120d7c37f0eb902164408187023614ac0d785650b7100b60168084884f109c33348718006311242ac5191e06206c64e482580063522163c519058d037e11c80de8d5f0dfc02345c182fa21d20b2c17d02c9109e21387c30b821aba40dc76d0fee197c442481781ae200a0c1c5670305203e288850b1fa5201660b850f1835050611f8141022d1ffe6338b3318ba31644bc8c688fcb15942a747df98361d1460b433986fe0ce23eec7951c651eb6336876a8b7716ec3d647c78122185c2ad479d8a32145c7e6478b8a32145c80447638bd23bda3a8c5190c391c0671e8e3f028a38da133c26721451aee73d85091ce51ad62848fe4897f12fc190461d8c3a1d8c28990068d670efc5334665879638ca331c15506f606b41d584368c8f211427f463b8a1e188e3e48c5e8c3f070440d461d8a2e1d8a30ac7c91ce91806201811710fa287225fc4ed097e112a2ffc77119e517f628585151fd917ee28c85151f0d17b628c85110a2a3e7a2f4c5190a2a3c022f2c5151f45171628585151e8516b61af85ac8b77144428a8f488b5b14543dc456b8a161454744455f8b96235a2a5ce890e8a3a0a249c287001e148443d84928a731b547254527835a10da0e4c37f0391149608c8115046e) (ReplayFast.packedGroup 6 0xbe02882bb005e028c05b86d5001236ac06c8da4814738b4051814f02821b547e74141828206940d786d5194d069636a8fc6829f20940a78e470a1e03640988099194219ac17c414f81b22fb2051c0a3029e1b547d6414f8daa052e0088daa8283209436a8bf28147028c06c8fa6814703640e9402f805e000405b83cb054e0a240048dab079600341538155035a0dec1d582070012369c0a78da8805f00bc41283cb02823de464a8f7517aa028c3d687e282830f2c5c581411946329c28786630b9232ac20a878282830dec1d58155035a099c723402f879611dc0a580071ede3eb47d4815506f6198c0d681d1038e0eac1df83c91f6207ac1a481411f5600bc0cb838d0c4214ea0a5c3cb029632747b78be91f5a05541bd80710a1e06b41d5867f2041052e1e5847709220b140408289034a3254652814b194d06961e5847700e20cec7bc8f751eee06940c382ee86770f2c0aa837b002206b41d58da71b5207ac6d5428987962f545f88bef05122fca15dc0511ca1099e3f18071057506862ba81a0832b0f2c19f855907861f82063c509067102261bd83c902aa071c0e886b30dba0224133802f018e00a2029c155038e07441bd83cb032a0e4c01484d5068e11c40a380530a09053e19a8131029d0ce6098833509ce1db404c908920f21c8c33842f38a1e144460d42ef8ace1e3a162c39705e641942d3849682971244006815506f607440d683ab079207ac6648c7b0cc6004466380dd1176052c253428982aa212c1bd42558a12141c61240519c06014472141838716060a028c25500a20a241838e41058e317a144c25500a2003428c881b0022311212ac255079639120cfc131033d095612a8e4500a20a2472585130c450a263778dea84ab01440ad868f20421db481190790e2a3922124cfad1f5605fc1da41838382060a123c0110d62105c19d87f4845f180408c42079f563eb40f58fa880a3390c0288e2c816f00246c840518daa163402880570516095c05b832109da215c2578246816f08bc05b846d100610ec26e84ae829f1bec0a7840480a301446f541e19cb6395c0f58e5883bf0dfc1b4406382fa05fc63440318e6a0d42016c0310b221c6c7168063005a380c0ef81e10e361e6c1638d490012329c22d863883c3019c72241df8e36077c7b780111b21077e0ef833710aa00246d041df80c6019c7d381d38022369206bc33918b102e62c88f0a80c7018c01881d305120b12036c0b903c1018e018859100c501960bf852c80c7035c01880630b1a01b47da80651ee101b620781df073e01b47b78f7b1efa17bc18a832917aa09547ba406d83be104c032c0570a32077c34b894b05de0924032806d040e0eac40e803488273e9c7e58fc90bde0c541948bed04aa3f0a1cfc00d000e0e7a207c5890061018e721840f1c961e6c031440f81ae3912100c2011ca50e567398c651ce2103c73a424983be268a11ac71d12b1035e06b8307004a1234114ce2d0a26392a106cfad0a263dba06bc02501ad04de5ef850717c102f60bf8413041901062198c6e8063010402b80670062010402b4031817a010401880090006009411a81f5045209242c781371d4e3ab47548ba1105e143c31b41378a2e0e5409b8c78872b145c2c7813709ce31fc4308b34849307d42c7802500063abc5d98ec91db2092476f42298e923a7206bc7491e0902f602080bd00ce015a05ec04100ae035c0fa8041006200440128ec3017a163c75f88c11d763a9476084330413182c06640d7806201040088eb0817b010401880111d35010611a858f0062000c00480410d260eac2438067005a0e5405e80d70292082471c8c5d1c661cac3e74209841220d46324209858e18520a4ce7b1c7e0b1c63840d7817a121c0168395001238547048c5906fe119c061c4db0e9902f6008809b106a395204dc0111cc1010601882350012000c24380c30412010404d87b71c6204dc631409b806208d400480030b1e121c04d80bd072a163c0a4813718ca1584635409b8136252c08d8e3f04522d2c6618ccf065614642eb409b872a39ec63886d71d1d010610480c3006200447298031002208d4243858f0012398421481df0082035c04d8e55171a38bc0398e568853395472d85d91cbd08260618031041208d2180cbd906023e2a156cff70602304a104c0030012163c24382090b160ab42148c6305ae38c2214c42908af2ccc637831518d910a616b8e3d17120c5471d42d78a2e04da156c025055a2e7474a83151d250ab63da8f911ffa1f2465f42498a26223a114c53f0d3e409c5ce885f1d2908260048011041206b4730822918c106461998131032108a601284871c5e145c0be81630cbe18e472d4209802239847298119004a08dc2c780111cb6397c2198744818700c40048003046a163c01882ad017b077c4a5804101ae0b5c04d868b0412157204dc2ef0482077c334894b0b1e02f40a182490452030c04d80b4855b1d2470342358e3600c40088009046a0ab4720423580ce00c40018234855b380c02cce5118be3914318845b08ce016211ac429046a10a4018800903a60ab2214c0310012115c01880110bda390c7258e0308523902318ce2d0a2e3942214c94b023638b45c58c5f065605f4214861d8b0e39322f6ce430a7a1d24051848d8eda116e716865718bd115e01880090062))) (q (q (ReplayFast.packedGroup 6 0x3e1c2fd881b0b710b2671f879510360034638426b879639ea03fc6d5006309ac017858f006201fc7348e3110ea05f4162cc63057700246a6407f841a00c4737807f1ca5061e14388be80ff00bc2c58007032a39a41d3800d101618f47368e6b18c62e3c733862b00e2061c306885900fe1e7a135c031041a09267378e6901b2398a11ac0d91cd1018e017858b032900c6017858f041a00c40318235048f105c19f86b1048e12d416484190875018e017858f006208340318234847f039c02b42359cb6398406c8e5481cf0a1c3d285f302e221dc0e880e7005208f486c4063806208340318e8d1cf2078606c8e9480c700c41068063000e00340aa802f0b1611dc3a9876d0d0641e40f0865d023603d40ba85350a6e06cc17382e502b107867408c71173a3a4c73d80710a4a0edc3f5406381b6018c0aac0111aa9018e3b690790cf2003400380630cba046c0aa84c301b231920aac0d91ce5018e6388b9d1d12218c73d4031841a018c0a281f30062055472f8e2f046a05f472d81c11cc231840a0c573086d00c60f9802f03c200c40a0823590ea396a0a0c17f1cb100c60188f851f023e1c7c1876d0cba41e408d81410012364a0aac1551cbd07ce359802f082e0cfc2c785590fc211c427e406380c605162c7802e80c70834031814503e6398472d8e5f038210dc2e083ab086231820f9c063005e38bc0f0c87f1d82055673086631cb50516106806302aa397c7308e5b1cae39640e0814482ab38bc0aa837b035a0eac0f04063846a003423b82c503e6001c031876d10ea41e45cb89591cf908d623b82c5001a08d40188c5d000e38d471b8099030e1c3c5c44235805e21fc1d0421d8a12141c747420d8b2200ba0d0c37f0012316205bc1a1016d081e86284b6840b171479c85091e61080e3538f010a123be20f5c5e90ec6145c79c402f805e380a0efccdf19ae336c2ec8cdc82a316b43dc850f1a4d053e0a78d0f0a2e34ea0a7c5130a1e3452041c50304d6020a0a0c0f5098605fc64b402f904a00ba089c1130a1613aa089c6551f89029e4078248811f1fdc40c811b035a150c089402f99d200bc04783b3015a029c5c583470d11029e05680a7005e023c1d98deb1716032419588ed0b12050428c8688828310547bd40ad866e3902053c02f066e023c05380ad02821e9c1d986888283162419583b30d12144439d88ec815b0ecc0968fac811f02b419b802f02822e2c047814f1c8a00bc6f580ad054a161c0a886310ccd054612c815102ea08d4723414f971616242c38fb31f6210cc0a78f6f0a2e0c2c2eb84e70e62052c176414f84b205440ba821d1f51023e19b814117163904722802f1bd602b40a782a5011e199c83c863110ee1e9412c81d5047e05d44a88112829f0a942c9414ba1261d941334141815a0cdc6f5802f171605047208667040d050601781410656077c2c4833b0f32161c351814f06f20bec37290270296080a0a7c32b06160dcc1ba846f07be0fcc1fa853702ea08d407a811b0a02053c7e741df8656077c72583bb0a1e23b420a8fde83bf0cac18582050d0a1bb481c881f03bd0506017830b1f4e3eb4106850f0c3214c47d940ad866e00bc05681411c92142c0f58e4082832fa45f8837d0a1615e455c8bf70dfe40e48168587082a2fd2056c337015a16247208b8b1c923944284802f0656175c2c38e4e815b00bc19b80ad1716390436a8e49065638b472686bd21121a82056c0ad066e00bc1a482bb05e2050417884e721261a1418b84330b0e3ec2178c58705e10d262c480ac84933f142838fc6815b0cdc6f5802f015a092415dc3bb1c9509265c5814109ce424c3428e408283036c0a0850f0a123f4a0a0cfb31fae05047ee40ad8616081415d80ad0d1e139c810909320461a141248f6e85772fa45fa8bed17e22fcc20a86990a0e1982056c15b015a0aec1958fa6868f1454728433b9f8e143c7e643039c92142472842f197f22fcc4548bf6840b0eac3558448825b14441ac412982fe02f42a0822b040a09bc138812d02520e2484e42ef8c8a00a215dc2bb015a3ddc3bb8f7885773f143bb8fc680cb1434032429d8a2e3092144ce750bea39e2133c4330a921c64550420789ce424c0a58e7481c70eec3f684d8815b14c4301869907361aac23980ad04ae0a2c0718627053906560ca83fc84073eb442f8fda83d70ecc195891483bf3f243258fa683a714dc046857a835f04c44bc84e30b461a7a0d2c33305e1023e19586f70dd6023c342419581e6021c2bb85750aae1a2a0a7c8af1fa1052e1dd868482831e6431640b787460462017c02f1c05028e28b8863070a183433b874300c900be0178e42810b0dfc431830301090186413842d10c501660b988bf0fd211bc3174053830e0e2c01e40518a0e3ff2017c30700b200bc028805300b200bc028879d1c8200446d2881b1889016601780511ca20c1c1e5863b1c95014e0ad8058805f33a47168053005e0aec03083070a72015c0518e4f1c8a317c0ef84150c39028e287865d0132046c0a3905b01ea05d41014089904a2e2a030c2bb00a600bc72080110d62105c36a8247085612d41ee85870fe2172c0a581351b59014e0178089016e109c0aa837b00c2014c6f54089857600bc21380511c5a0f2c0518e4b0cc600540448e4e81471acc1e5833f0d6206542ac85bf09f9) (ReplayFast.packedGroup 6 0x145c494832b172e000c6aa407d8776144c30f83810382144c1dd84d901c61db403e8681085e197c02e805f0df222d415c80d0811f0834018802b005e023c2c780bd19f6334445c8003169d023e017858f006200ac017808f017b35540018e8d172e162c18a8e8a811f00bc0158031041a0eec04780bd0866101c6ce88ed00060cac5f240bd84f238fa047c3bb011e202c2f98043035a071c23780dd0ae200a411e90d90546356421b8d5a811f023c2198d6b1dbe000c45c8bb0811f09e46fe4063842e4362021c5f30a42215c1bb4031805e163c0188ced19f208340218cf502b6053c31c865700b330b40048cd08087083467a8cfb0cc6339a018c0311cda083401880431cd2070443a817d02fe39bc63181411ccd010e017858b041a00c4734802b005e0bd473782011c62143c3d5837906e637bc1d58526806300c47468043038235640018009173631bc0be8071076a1adc33e87c506f5010e0178dfb10fe38f2018c02f00560834018858b005e010c7458e8f0a2e10546aa800918d6195c38b86eb00c5010e0ad8513038218e443a84d9019a195c0bf908920e208dc02186bd06460c7c21582090d72152c3dd8c70808713e474981411d0900c6017858b005e00ac1068031082a0164021908920e2018e35e82ff06460de418f842b0d821ae202cc02f1bee21fc71c40438f9e37f443f8e3e8063010c01886631c75010e7ce887f1da900c67d0887f1db900ae0158ceb028a00c402c802b005e083402b806300e6023c7f3804303bd023e73088891ca901ce0ea85f280c700c40158059041a01862148e6080b300ac675802f0b1e00ac018802f00b216446a580611cbe000c2198e2f00c6398428b85d702620c8c05e8e5880c7398428b8b8d1142395a030c1d50be637b202cc02b006200bc047859100b2018c72d80731cbd0166017880b03ae016476182791d7d0166151828709be17cc86c805903f208f403087a50051023e018802b005e08346da8dbb1b720eec21983f91ac216140d685f31b2501ce3c985f480c711ac289850f1f0d0186017828709be17cc2a386430ae20abc86c87ef1321010e3c581268057001c017858f0062010c0968063005e01840948191029601cc67c858b0b2200340cf84330a361db4273865f20e2023c61d89c513861ba42338047075e103401585d6833f004466b4073833e34a45b080731a5d052e67c802f025206440a5802f0866175c19180bd002233620a5c02f033e04a62c885ea80c300c4021812d00c600bc094814b00c207ec09881a4835f1bdc3b38266834b16442c5857901321c8c73b8e71034a073a030c12900c606bc0f98e7907663a1c5cd8061068107ce2bc8433005e175c19180bd1ce506be0f981df18323ffc0d7900283e715e47398b91035e39c20a5c02f0a32145c2c88e7a8263139c0a587308253018c0948e3d0af238ca094c02f0b221f72093c5e51f29018e0a2802f0b1614f4185812700c600340988191005e16442e984e9185a2d3c4f78cfb19ee04a467941918022334a031c02f0b160c2c0f98191041a018c3b6907903e6091c0cf817f1a5e25645b041918a2e16446988d3f16c6064469e42479a5a2d6c69a81911a6507ce5a88d131a1606446884127805e0c2c1238127001a04c413581f30866175c19180bd0022354a05ec76d20f205fc05e854101f209b408d8217042a140c11b855e84d738f43b684e70cf2424c2a483ab06e60de40088c4316da1d544bf4127848e00bc185859100c616442739093024e0eac2a481f2824f0ddc1b98127071e0b82123c02f061616440988213842608be28b850d1d11084e71f85091c6d04b6017858f025907ee73c81df87660d62068c76101a104c61068062808700bc2c78031061600bc09681d50b22010c2f98056825b00c409881df19f239e41d9812d1d19077e018813103f600bc2c8801103bd07ee0188131032b00bc2c887530af2139c8498288826300bc2c8830b0b16065409881f380223562098c13102ab00446684131886604c413c8154839f2e744448b90833f175c5a7833319e104c667d8e8f10b63a2206fcb57181a301c06c8c128147028c28a83e08147306c28b8bda806300c406f8cec808700bc051804281bf00c406f8ceb041a00bc2c7826b09020f2c017858f19ce33ec67c82db19dd037e0188ceb005e163c06f81f3048d037e018820d01be001c017822f046e053c2c78cf119f22d3c0cf86d881bf001c017858f01be039c67040df99ea33cc67d8cf119f22d3c331813101be33ba018c03100fe394a05bc58b1cd5028e0ea861b02e609fc10981cf05dd01fe0088d4c808700bc0ea817304fe096430d85f3001a11e40d5828d101a194c25b4031805e163c018403783f60e92018c03100fe00dc135820d054200bc1648e2f00862e346a5858b0012397463080a3008e39641bc80b685930f2c72a42a19cc209ae19f86b10fc20cfc1e283cb09aa113c22882a0806f01fc018826b059200dc28a8e2f10363184022c0091a9500de01b82e70a2a39fc0068c6f000e01145cd42e7805e0b6e23385150ed6413440d83ab001a16cc1908c67064610ac2c5873318d900de0068515008e026416d85b3064638d462e803717110b26135807f00620f2c72a8665001a145c1e5809920b639c4632800702fa25645c8426b80fe00c4106826b0592)) (q (ReplayFast.packedGroup 6 0xc5c37686f320721c4c17f87110d71021e78e8f211e063c6407490931d36021c2a440c38e9200bc2c981ad016e0eac05e811b1c261d24185802b086615240d786f30d06420c389810b0baa3b9435c805f1d2e117c06740bd879e15d42d0878d08b220cc1c6876f09c902de1bb87c7015312c42ad407389ce419c45187fc80b301f401580b703d602a4039805909ce1db4849908920e2197c21985790bae15247738f1515062a0479c8ef71e620c9c19283b913ea1ae437e8179030225ac23f898480b307ac02c40b780fa00ac05b820509ce1c1c05e8f1f1e6e0fa47a040bd840a139c8388073086615e478a8f071e6235dc20a86b904f603b422f8187191102de054807d00561d241858073086602dc78a802310ba0c541918bbd0b5e133c35f87c6816f10cc44483631e4101663a4813100b101f6015807d002235ba03ec07d00560c2c05b835f004600343a4806504061db432f80111af6310441e8d70816f01f405481eb0af200446bb40a99e6e0fdc7a7407380e63cd203ec74900560c2c03e835f004600340328593015235fc05b8ea0815300ac185807d06be008c2c98011015102de015824a81531d240328d7d015235ec2848d808153139c84985491b0235ec6ae80878756137c2ef837280fb00446bb8d7f0af214546c0407391123d32032c575010d00be04885a9079e0f6431f402b80ca00bc2c7802a80b315e42eb8f1506523cba015c07d00b200ac017820d0152381403981eb1c1238542338d43001231641bf80c28153015c03ec06500b200ac017820d00fa1d740548e011c0a385428b883a815301cc6f2407d805601641e58e0680b300ac671802b0e92381c0158e0f005600bc032805900fa02a46a180091c0a382470083b701ad02a60738e0507fe382203ec02f00b200ac2c88e0f1c2621fc70a8e01038210dc1d5837a80cb00ac440405980563792018c56b0d7500ae015802f00ca0164018820d00fa02f2042ccf900fb104467d403180ca00c4677405980ca33b4015803100ca33bc03e82c700b101f60178065041a01f40188cef0daa044203ec03100ca08340a8802b005e33bc02b807d19a600241f88c2e80fb039c2ff4065805e163c03e8085005602a405b802f06ce14641d983810b223a3473f8e9508ce0db437f87050e12416c81c873f0ef6197c032858b0f863a443258b9a80cb162c74a8e7f149e056c01b8e9100ca3a1a054c02f0b1e01f40428367016e00c474680a9005d01f6017858f016e39b401580b7010a01f4163834080fb02dc018802f00fa163c054c0a91c79021605b8031010a00ba05bc02b005e031c06f8433024e0d8c2bc8519016d037e0158031041a037c7318e6f0d5e0b1206fc02f0b1600ac1068031018e037c0938129082a14640968239087104b60a480091ab504a61638c6d0012355a093c0df0062083473d8d4f00120b5c63240df805e031c10680df0223162c018802b1c7610543ee8e3f1a8e119c004859b18b9037e0188e33018f00c401780a9018e16ac0188194818f056c018802f00fa02a6039805680fb01f4017858f0062164404281e11d1902162c78e7880fb01f4018802f010a109c054408580fa0214718802b006238e4719851109ce1cac0008c5c810b01f4018802f015200c4017823f010a00ac01785910ee2031a042c02f006208fc015800100620e5203ec031005e01f404285911c7238cc06c8e3e810b00c40178085015316441244085806200bc11f802f0056164401880a901b6031c2648b971aaa00240428c6a818f3a0c06c8e88815302a408c811703a2051c2568038815316442d582411cf639d4739865d0996046c0a1811120b603d413b817502d501f6018802b00fa38e47198e3517120edc3d0904d0812172203ec07d005e00c411f407d806200ac017807d0b2239bc06f82351fe6031c7f8407d805600c417a802f097e10ac2c8807d022e100c0ac8263011f436402b407d81b608dc2a584e70dea1f7c19c8e70806300ac01780310a7a083403e808f015202f421986d9082a17bc1938cfb0a2e223427387ab0e52424c838859f0d720c5c4f783bc817b163c67c40a999ce01cc670408f80fa0834018802b005e023c05e8129025a049c0a0832b0c961b9c37590230e6e426483c80a90816163c20a85170bc616540ad853d149e39fc6ac80651d0e15d401b8219042a09b40b2800908ad019628b817f0c821be430680f501f209bc13881b10a52019412983eb213902a620a849b01520c420a0c58f173504b62c78e948253162c2c78e90824f163c0018d58817b10cc05e8415062a049c28b84e70f56424c83883790a921e1c35c41279ab6038e0018b9c817b02f428b85d70656038c000800305ae30f2071c58b173102f62c58e92811f01f4018802b005e023c07180bd0b1e01cc6fd40e3862a1b54068cb89019b000c6a340bd8b1e38f2047c08f016f162c71d408f80e613ea03ec20d006200ac017807d011e0f2c05b408f805e023c20a802f017a145c1e58def1a9a000c5c7848b1cca0f2c00483e318c605f432b89350dd6090411e82ff00520de4121821b06e502f61e58e6e816f163c736408f879602da03ec031079600bc71883cb00e637ba018c02f0b1e00c4017802b041a023c03e8cf902b6053c3b59027086618d442683db169e1f5c678407d8b1e01f474684331d1e) (ReplayFast.packedGroup 6 0x26482d8007024e05f43198b4c824f00340088c2a80ff018403f8e5519d6077c729407f80fe01840088081003a01346ad815500220fdc6a74061815a059c0f28e5300c2163c0f581350002396c0938628826b1db483c813502fa21bc3198c01000636d209ac04d0eda420c8108865196a32dc65984330bae06ec31581350c521844191854f0b96046c3288cae83d707ac035846906f201342c58e611cb222c472e41eb88d20de41e9804d0b1639846308e5d02fa0f546f6822b1cae075c72c406180c23952048cc77196207ac6574061809a163c030809103f7000c6a54091809a397c7308b8d0dd204841d588a10a82395c72c872f012107960b380811c09059e0b3800d000e004461e80110102041441687f6839f020402b41cb8102350a0b3c0811101049e0908b8c82030fb43198bf281cb072c23d40d590d214246ee40cf8a123b62040c00f1a9216442c580808143028431785f28143133425980a101a5020606780810326137c09340cf800a0404040800f0016059c06780d501ca062e6b685091ac903966b48d65115a30fa06ac49309be17cc169822321b226442378042819f02040b3800f0202033c247804b1ada2d9c6b388b91ac5033e0408167009621ec080800f0016124c2c784df01ca17cc03380cf01aa062c11188570d5a40540e790d906e64224423826106f213fc3b582ff05f6014419486cc82cf003c005810102ce079445b8df082cf002c01881670101079610e8df082cf41a40724101800a0404093c00f1a810406040800b02ce124c26f85f305a6088c86c80130086040423790151322049c3b541678026059c0f241018be606b481a828721b204040b841e58eda420c00780811ac20396143849302e605c40d682d3021e088c3d740d3850e02d2040c20d0016162c002821b001e08d41e581fb0026356c00784250796041411e81e501a6352c6ab81bb082a08e4309862907da40843b584390f560eac1df827104de219480a820908aa020408785230f22093c07240d3879636d466d8ddb16f6313c0dc841500e2034c3c88d671bae020444184dd09c108f61e68d4b1aae08e620a87ab06f20dca11ac58f001e353400780131a9635646ab831516c9086e106858b0435088628c84e720e2105423388350d720eac215843906460c6a10dc00b001e353c00785190436355c20a8c3d0b36119c6ad421d87e230f210dc0130433003c6a54211801e3532106c00f1a8d08260dd8550840b0f4c2d287bf0ab606b425886170b7a227c085420387ae21e43de82110899080628b85191b9d07ee28b85131bb907ce6cf85151b2d07ae10887c683af075c1bb41e187a61f1a0ebc46f0f8d073e36786d106e5071e6fe81c38a2a37c20bcc51717f1049e0b3804b02f10146093804b0cf601447fd41bf84aa30842878c1e834b0874741850f1d11068673085171c5d067e3d183d11c71065676185091d79064676485091d8d061e6f88515176506061fb8e6082cf17f40b341798d363fac2878fec82d73ecc2848faa82cf1ad47f4416184fe22520acc1bf0b06058426b822106a505467dc85091f81033e2698173019e05ba0a7c54902970eac06b40e781ce3dc20a4c0111c5d051e233859a828b0cd417c82c306ad050e0d6839882831e3442285a0826300447204127824e142c28a8ffa825b17cc14381ad0fa605c2094c091097616a2093cff30a123fd2092c5f3050e06b40b88175095504460038b9081f72a8463740ed90de2e5a074c6331715039e7b983cb1ef1033e0c58281005102ae28a830c80bb1d24793402d805a00aa02cc50f0695007600e8ce2809f119c28b876d0e6220d432f877b02cd00760158dff019e25d400e88811c2a350c02381a11c09007644080e91c12384406f8e1500b2013c1e5889301ce02ac6a1841509ce42243b68683000610e417f837906e60eac3e081c30982017400e8b848157224c3b5874700563c0c78d8ef30db60fb430f80ab02ea09b411b858f042a3c7c0df862b0fc9039e1e5876d0cbe03b46a180031c1a1cc439c84150b3e183445680e715b232044e58b370c52187c05581250e4903b60158c851e323bcc36d80fa809f3ca47968ef51e263c140dc8517082a1db439890250b1e420c389873904da3cac5178237042a085c0278ad90b6217c420640e99c12037c44080591c0e03a445387c081d303a401583cb10fa38441e584e721121dac3a38e05082a0bfc1bc837306ea0eac2e385330aca383c0e1855081d30f2c34380e91e9a3c847a188ad191d03a670683cb0d0e350c3b6867901d2323478e8f0d0716000c74f8bc308c2137a074c3cb0d0e1cc439c802b10fa183407380ab046e03a44568ad91906018c63940e99e06226c74d40e7991622b478d40df8012350a02cc059019f162c70140b7817a02da043c5190b223bc202cc975113a016203ec3b32099016603e8059010e033c709820309ce41c48449093086615241d58e051c22035e35c845f06e225aa067c08700560c2c02c835f00461d2403e80cf1dda3c7c7a78eff0372145c03940cf8e9206bc8418131019e035c06f8ee10a2e3bba06fc4330e922174191878d0236205470040d79dfa145c7a640cf9e42145c77940c3943222cc812408780560c2c02c835f004601f40618e130866021c70880c7818e0eac1bb837308be0de444c40c7882a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc833815d00c200247228daf009e36aa030cca1194e013c6564055904a2fe45f6804716de0dfc0048b38803700f4029804d006e006c3b690830cbe015403781b900c21b8c50c8a2f211e20440ba817d0b1608dc136821500e600045ca839d0afa1e2424f85c680e72ccc0018c3c80df01541e5806f00e6181c0048cda80e700045a7406f80aa0f2c039806f185a21bc0018cda80e7048430387f7186d01be597886f16b901560268055037201844488a19102205f42c5806f00022e440008b9d000208840048b7c80df01bc03a807318c901d60018c5480e7231c1108cc480df2d2c59f8221168d015602a8001009a01bc5a786070b1634ec69382211a7101be3b69079009a2d3c090863320ce057467d804f19dd015602a83f119dd01560268c3b186a0884037401b807a014c01b80730012000400d83cb079a1d6411c80550242181c2a08dd68037139c84480010012013400d807d0c0e162c6ee8dcb00ea376a03ec00900022d9200dd02121321db483c84e72112013443c83230872439435e8055024220242c586331042419c2048de1144a057400d4073806e00f4029807300fa0f2c1e681a9000608e403f83d510de374203fc58b18a101f6039807d07aa21bc1f880031b961cb46e4407d80e6000c10e8c4880e701cc1e583cd047201f409086070b161fdc665407d966621bc2c58c2280e701342739089010201cc09086070b161fdc2c78057040633346658cc100eb12a42d9407396660fc45c84053815a014c006804480a700dc01e8053000e07ea029c05300e601d40be841f14322d5203acb3b140e30ca039c053171a048403987f70c0e32ca039c053171a04843fb887906460f5c0298b8d0242013404c876d0a821c8c2c79083013e0242037c58b187101562c58b7c80a7004402980550242181c3fb8c4e80ab0044598886f16f5014e0298055002201bc09087f720ce06e4615406f80221db432f8b4d00de2cc202ac01107de2ddc1f7801102421fdc625405380220f5461e403d806e00f40408067003900f6040803701be00f4020c0811c1100f601e80810392316201ec1cb010200447024037806e00f47214037808200f401b82bb0b1e162c039805300ea048402a40758fee18a465e405580aa21bc0018c0c80a7139c844815b0102014c0dc8a191122419c0ba817d1072196c65c405380a604843fb8c6280a714f481087370eda197c83c84e70cee01540be83d50fee059407c811b04da085c10a805300ea150c0018c0a80eb000c60440538716032c02940738cea311c21c827b07aa1fdc43783231b7e36f408d878d1b8101560018b3c808300f401fc0811c0d00f601b804100aa00fc01e406f82fa27d201fc3070b2a00fc6a4800300de05f43338b3880df026482d80e8807f0c1c01f817d18bd00fe04c905b2042426481180f501f2058c87a811f023a06dc148821f14721b0c85786c70d96430416082730c9217dc569403d806e0154020803f007a0024037403d807a026482d84e72112000c02f817d01d1017e654864b167100f601e805f02fa311202fca1919a900f601e8c4510de36aa01fc03700aa010403780090132416c01f8ca102fa18cc0018bec807f013402f803f195a02ac654406f8082352202fc76b202a408481184e70e0e1a0484981b914320ecc03e83051572423c5178815103205ec0bb805f08fe12941938325056a093c4ea89d30d5101560408e03008300dc02a807500fe162c004808309ce41c484490930b1e012433387fd064601cc020817d0fee286408d806f19e101066378c6d0082053a039c07302fa1fdc4378a1902362d745ac8b5f0f1a22b45ad4073965e2d040dc86e303ca01cc5a140838012000c27390712112163c333808301da02040758b4b168e2e5c5a481bb0866052c21b40838b4a117c5cd8b9908661ae203fc58b006e01542c784e721260bd438587ab06f20dcc3908f9a80df020c280403da042408c273867707a611a41bc87ab0d8a05f401e806f02c501d6040805506be00dc08280230b1601d4001800901021d2400e80eb20421dac3338737202a2f0c5e28b37040a0e445df40758e920074234837905ea15143d5405580fe015403a80090132416c632817d0c66000c5c840759a9e015601b807f0186162c02680550b1e077c04240558012015401f858f09ce424c026800301e20cac07d403f8132416c27387070cee05f43fb84a306fe00f401f836b0c6603e408e83ad00ea120c14c808b013903c65a580ab168d030e01b807f0b1601346ad80ab1aad01fe2c580811c1200dc2c880810b1e01fc7a580ab1e9d01fe1b084111e9900de01b8e41002200dc6a44061837228640789066806f049c729806100fe049c6758081003a224472b8167006e1dac50c815302fa002465940378b16020400e81551122395c2c7804d02b615d401b858b0372030a0b3c081003a33ac0aa88911cae06e46b081670ed6054c6aa41678b1e15d402681d707561df20aac6e31cb1049e03f808100c200740268011024e05544488167001a36f400381351b82311c4358b7282cf00443718dbe82ab020400e8155001a059c00381e5837228643b5906702fa04840a98b4482cf00340408167003905560268155026a00340b3c011112228640be8c4a82ab0044040800d1052286209ac58b00c9049e0088081003a) (ReplayFast.packedGroup 6 0x14060825903aa030c0b984d1079e0fec10340e590021dcc0c9816f02e20c6406581f70276040c11681588197064c0c483528187043412c81d502e60fec3f383d9031e213c31f40c180da06fa01cc0810072030406180cb0a12354a060c08701ca020401c80cb00aa00cc2848df50182354a072c0cb0a12392401cc03901020154019808700da001c01780e51c82001c040801d1cae04b46f640e5810e01b40408055007200bc019801d01ca1a3409a8df3027b033c04587a5050e17cc317800302ad04d60408033010e0074072868d00da015401c802f1c8d0396043806d0102015401c8033005e0f2c040801d1cca0f2c7218695211200bc1e5858b1cd6105417f837906e60dd46f780b78be6069c158402f805e1d7c00fc01f02e60a5403d402f805e007c0a680b6803f076400f819701ca05c2068c33d06e5033e1e582a708620e740cc83cf03a500e601c80cf17de0204067805507962fac0408033003a021c067868d0279033e01c80810066007404380cf09be17cc0ba81ad0fa22e4a067c087010200cc02a83cb00722e9c00e8bab0d1a08ec5d24039810201541e5806d010e03442c580cf00722dcc0a38ba6807304d401c8b71028e2e9201cc58f005e07640d6814b0f4a0a1c0eb875b017a097401c414b975e2ec40d785ef21060c8c455810a828f163c01781d90f4a0a1c0eb82a30eb6085412e80bc819f0204065850916f2002406740d1819614245f880d1027b2fa40088b6e81c72fec0088b7281a3020402a83cb17d6020402a808700da038c01781ad17ee06bc5d1908301a1038e0408033003a01542ba808700da161c5fa84151746022c3d28757011a18940ba853306f20e3417f85db0dd61b842d040d1821603440eb40cb80da2e7403680ca8183022c2f98287018218bc05840c38066015403680cf010e39440618dfc819f142402a8033010e39246fa80c3811617cc44d862f04850156067850f172e033c2878e4b0186021c01680cf0a1e00cc6fb800300a9033e06780330186021c016806d01c601546b640e380da36ba067c06d01c5030e03681a480ab17cc14384df0f4a24640c6843502ad00ce019806d068e00cc02a8e4480f716a4165801f029a16842ee80c280ab021c041805480eb033c767405580f601d4019805480f700cc036850f1ca101e63a48f2c80eb00cc03680750a1e2fe203ac08700962fcc019c13d006601d4043804b172d01d604380330106000c09e8d54806704f4043814703b600cc03d807900ea000c624407580da145403a407b80da021c03d85150a162d2c3528c2080f701b40438c1b167e14243528c148067021c09e814709e60a1c03681870066021c09e814709e609fc14382770b9a052c0d582eb00f5052e0438007027a051c2e6817509e609fc14381db004e00b403680030296070c6e78d8f1b0236ec6e38dd506fe15b20a5c58f0185051e03680c9028e14540018ddc828f000c6e5407989e609fc14381db00f104f6287806d01c6143c0368d5a819301b417988050a2a3092036c13d005a04f4043806d01921dfc0a0c07d1bd5032640080c8827b01b409bc78501f70204075406d81f6001403680fb02530204093c00f16d501b607d8087100201b4064c11d084101b604380fb0efe01b40648dea80db03ec09d8087000a01b40c9811f84c6040a08ec27d050503ee08e811f01f600b408040fb8a2200b407d8ee8823f04740268591104a214208ec087023a013400e81db04ae164474c411d810e164470c810d83e200aa080c5911eb503ee2c8804d1ec103163a487cc8147142c7844087818a0204051804d010e0314040886d0145029619481230d3a1ff483c90830e7a418c07a843f021a13d427b824d014a0a5c0f682bd07ca15ba068c11b0179028e05180d081e32f5c0088b6c81bf001c71740a3845e145c06280df014603c41e58c1317f2026c5d9858b184e03ec250858f185103ee04583cb182630742c781d7185207841d580bd08662d8c08d883081bf145c065c0031ab5031606580c5171214345ca40cb8196037c002802a81bf031406f80cb004a03b409b85130a1a307a062c0cb005a004c07d8005018a05e45ea40c581be04041e580cb000a03ec074858917d203145fa8beb09422fba080c0fb000a2fcc2898bd481f7164407d800501e103ee07d859101be032c2c7877f0b1600141e581410026040428b8c1d1852309c60984a1180903ee2c880cb027a03ea080cbe517ba2f645f184a117ad03ee5c48517173903c63ba85130539037e06580df01da03c42c880a281d3163407440f18a3203b45ea40df8196037c076c0050059037e06f80a281d304fc2c485a1083a050206fc59117d9032e70b851700c1023619881b30119030e094863f0b5102b628c801a813f2f4c051801b17cd02760088d5a813730140088b808123026c6ad408b879e11bc1bb408584ee09fc00f408383b613cc1e9836f0b4901fe28a814680fb1aac145825710ae221a039ce1d07963892037c04f08ce145470d886700123512030c7851c55014e2c78e28809f00446a2403d8c9e0dd201bc011000e2dfa00dc037009e0f2c00d803d00c2014c3038dab0012329a029c71f00a501860278037079600f43b69079003605f4437810100ab000c6d5405390e22ce2027c03d00a61db483c801b009a015409086070c66)) (q (ReplayFast.packedGroup 6 0xdaa052c01521e9028e00a9024813300542eb4095802a26e2048c0150f55023600a904c810b005482b407d802a1db203dc0150e6101e600a809880e30054810406d802a2292035c0150a55019600a852880bb00542a94055802a058a028c0151251012e00a9066809300543cb40418c8e07fc222403d889626d43f04039893a0d741ee84cf0afe112a018c01509cd00ae018802a8067045c0158115059a079c0cd82328063003c6684021802a1daa00fc0150091005e040804d003900560188033002a005c01688010326007c09d81710206096c08b4015802a14540108e2b00f200ce00a85190fe61e5200fc801023a01aa00bc0150a2a008471580210f09005601c85910082015400b801f002a0084038401f804a00aa00bc01500aa0084036802d0065005601c8591002a015401680211c56143c712401580aa00b400a80211bcd005602083cb007200c40428055003e005c02580cf007a00542c7843d044a1d5c0a3828709be010c86c808b00ba0b64028825f04c2117404a80b0807b00e401880410b160e5c28e803d00ca02dc0794055807200c403d800f00aa00846a2407b801e01b46ad85171a8d01c671585171c2d01563bf8070808301040368055007200840188d8904021dfc0f9807180d620040b0406d8b2200e202ac00f008300840168e1e8073391401c8041079608a201ccdeb1c8a00e404380411c86007c72082a50c610106020805500423d6a035c80102da0b8c2c04055806200b40c988010ee605bc0b881d10632032c15481f70e96047a020c039028201e201cce1900430084020804d0072145428b8e33038e01b47224039808201340108e7b01461e52010c01f008204840268031002e00e4378866f00d61e64048850f00f6396c02580cf19d63184038802106460ccc72b80550faa3904134808480f7007c01c80410de201ac3cc804d0122143c8498031002203cc12283971aaa0eac1e0831306460ccc1848d5108361fea035c039011a0104035806d1c8501ae0468dee80730234020804d0062029c05285170072422405487b51b8e34940358469002232fc1bc8fe302fa01f403d81ad0f7d02a60528039003e1e640544039803e010409080388153010402680a50a2e356c00881a0814b023451980a70082013400f80310a36067c3d98ce71a8e14f400881a10f32029435682051c69029e0468041009a1ecc0538a331a8e002400f8041009a351c00881a1065628d40908c5d00e2208c4398021057a06d4336866b0d3e1b94376863310420bf417d86850c6a06141268443090a0e1c1dc86a8814f007c020804d0a2e078c6ad800918e10236020804d0796067c053804107960232053c041009a143c051ce5100da37f2046ce4b00da37da028c0af096618bc0b940418102010407580510796229c0408e0e80a3007c00b8081003a010407580510096028a020c0a30082020428a801d011a03140ed80a700ad023602085110102007405180270119029e12b85f31e21028e0408e010a2e146470a80fb1c11023604080b90b75021e009802c80fb007c00b83010a2e0ab203dc4ab003d01e601880e5005900f61e58031003e005c1cb80f300f200f41e0857509aa12541ad82f680ab00c405e805501520dda03cc03106ea1dbc01e405d871a034202ac0310aea1e3427f80bd08b217e2028c0790a1e0172019c7790a26145c7b64031806200cc028807d0066015401680751bd50156018813700a3014401881a50066030402a808b018501d6400887b0efe108a02ac02d03aa096430d810d02e60f640c7877f051d014603d803100a20f2c04080eb006601540c8806d02a10146018808101d601d4040803101d601ec019810500a221f4043800911360c0a043c86901aa375a028c081006203ac019801f002e019c028407580ea143c2838ed280f7007c018803300aa1bc43cc808101d601ec036818b0022065203dc081006203ac0b580111b5e14246d4406d824a007a02ac081006203ac019801f002e1a1c025801c80731a8c356863302be042a019c213006614342c88e4880671fcc1094031806600c42c88112806701b436a803300aa00e2036c0310b22029a02ac03100aa01b403d850b0a22021c210877f1fa5021e018806d00f60a2c231407b83aa0434302817280db142c01987f900610156019802d00aa142c7af802d0066015428580310bce1f6a02ac02d006600e60808030806700c4040804d0b22028c783401f803e00e40368030803f007c28a806d1ca2021c06d800500aa021403d801f0a2a00cc00e803900da356c02b858f044a162c09690d91d0209742a14085810a023203dc01f01921454030401f803e032401c8e1e803f00e40408033003e021c03d817102ea05cc0d6801d0fa239c203dc087027a0a1c040803900ad007e040805501b601b4043807b003d02360b88173032e1d6a03dc08100aa036c036808705ca053403d85a10bc20994130808d02d2085409ec03901b6000c6d2407b80f605ca09ac10f042e1eba06dc0db0a2a00e45c840db80da2e72064c039010e00b406d80050ee6032206dc08700da00e436a80da821b00b412c81d502e60fec1f385d0818338ac2848e22807300e40608b87000a00cc08680c10072021c00280551c3204f46f3410d818200e471180390182142403040c1810e01b4016880101ca) (ReplayFast.packedGroup 6 0x3a404e406585ea019403f80ba80cb013420880d080bb0054040810517b22ed45ed804d0822027a012c01501e2005406f401f8036007c0038003004a36e46e68de31b8a02ac6ef858b1b5900960408591009a3c3a00fc08f16fd006e00d801f17360054001810d1b39007e00f8005001e2dfa00fc02d17a2000c6c6401b803e006c02e8065004a00b405c8bc90006360a05cc02d086602662c580c71c4d00960328025010f001409340258866009400282e9001e08dc5b78b7b0b221d145c0406580ca2f34108802c80cb000c002802d1b0d017600f801500ca01745ec80031b29017607d8083021a000c5f58c13181a18ac0388865010e0eac02e81ad0be62e9a043c37306f2032c2c58c0e80cb007c2198065021a000c0189093211241c418b83ab01ae2e642c58b8a80cb005406680151711007e00f801500ca0044003810d16d90196032801e80d7000c086406580ca04340018b8c80cb00545eb80031b25007e00f8007000600140168d84803f007c5e5802d0047003c5b8401f810e2e1a00dc1090226047408f801b003e300c5e88011002a04345f2401f86be008c00f8015024601f483c804b035a03d40ba816f1711007e5e68bcb00f61d94018909300e21cdc2198043178e26a44d58099062e0cb419783ab01e62f3c0bf854100da04ac09784ef09e201ac03280b90b6a0a6c24482be8037042408f801f00362e3a00fc01f1821047e084811306be047401180070006047c08681251b1a00546ce4125824a005400d8d94824b006c6c3411f80fa41e48418d85002a048c21f80f5035a05d40b78e2e823b00140944113805a004c0168005001e03bc3488b7f0062424c4268b70821304245c980031b32043604180208213005471080ed172503de016813f022a0c7440384c481d7010c70b40e581ca387a074c07f1f110396233806081a302f464d407f8b16351c0048e2f1c76317420a807f0b2238fa067c1cd03ba00a2057c17d00a902760678f70811f000c5cd4075835a012a031c25103d1012626f85f302ea06b403c804920b608dc03180f880b3010c3218277052a08540d68037846e0122010c0211a9e35246a080430102350c026858f1aaa162c26f85f3050e016401b8d5a80b3163c6ac403783f206b4021807b0eca1c4c0389099020a10dc1d5837306ee126422f80b10f520b4c0f480671a9a1c846ab82750b2e1032010c34d00ea010c0408d431aaa016404e8037004236846d3833f0b6500de0218075069a35540408d4300b202742b0835f011e00dc6d1408f9b62001c071403780f2416c0218081024202bc07b8237042e023a010cd55008602046a18075069a0274233805901a2010c010901500f61d9403c905b00e2426418780370c56214c3d4826d02e205d407c82170b32298c10a4037806e36e2068c09d00b216cc6a8833f0b1636da04ec0590086013404e8dba80b3010c0268021204e01646f189d91b8e02845c08001018a315202cc0430042405403c905b00e21c0c23380a700b2314c000830f16fd0166038870308ce029c03c903921321764424826d00b203446238c4b118e2cc2068c91900022dcc5bc837d11860d9202cc0430242012c0d680588143010c03c834f004101d602180811a86048c02581ad00f2416c07a817502dd010e0688d4901a202840058d41008607d4050887b00e900e6086803881a3003c050c02d008501d600780a080e735140048c5a8087010c70f8e190067164401980d080a7085c0ba806c8087010c01680750201010e02180e51c31010e70c8de701d2162c713841500c205cc0d6804300a602441bc8373075610dc03940438b16389c2c780e90616010c415845f0d721c4c03d40e9809e386a072c2871bcd010609f804081b70b7c06d40a18142124a05dc0811de102d625e84b9064102b60168dfe80df015402fd02300e100ce0378e2a802f00cc18580170dbe1644056802d001602d400280e90b12163405d80e51c82105403c80b720720cac02f837f17d903960658fb11f5a3e9c219844081773f646548fc917ea0a7c7d740ad8b2202b470c4033815a164470c80170dbe1644016800b0f9604fc074858d0b1202ec35580b5079a00ca05dc0bb001e368205dc0e501763912072c00f188902ee1bf813f000a032c7de8fd905d204540198109035a1a4c27f83ab017502d62c880170b1203ac005813f000a1b7c23986ab0d3203942978103001e098c2228837016902b62c8804d0102380a04ac825176d005e04a80ad009a164400b864d02261b7c00a8f031e0e3bc43a7810b817a320a056c591104a042c36f8f571eba2f2406084150b123d8a00bc10b0b22005c70c40958216164404a8a4d010201347824095815a042c36f85911eae3d7408e8e1f012a32440048d82823b164436f883f1ead02b608585910102013400b87491082020401180ad1de1044e0078658821b137401e409586fe0252085c591005a04060078d4881d7066c09c823281cb04fc262835509fd02d60fe80b5097a0acc29a80e50c1215542b440e5850a182416882d50231036e16e82cf0d91035600a8f7281a3162c71340cf802a3d62065c415012103265c380031a89006e1948098802b005400d40c5802a0722061c0150ccd030600a85c8817b00541f840b9802a235a05bc015087102be00a8808815300543fb40a7802a))) (q (q (ReplayFast.packedGroup 6 0x162c5b2801d9aa21c2c060401b820605d40008a9b035a01ba00cc77f0201005e2c7877f027e0ba40818241044e0104014401584320022008c58b0b1e1dfc09f8a9b05d2191c1208741033a089c081400d801a003c004400d801202046a24009815a001e00a80008007056c000c001000604c46a48003804a010c040800d0012009c00e80070002352c00180a1171900260038023004a010c00680090102019c00e84df00a6013a004c007004a010c000808100123c54050801a8013009400380430b22000404080190006008400880170032002401280030086020403e908300ae00bc11b810f035a082c28f88c500d100be86c82ab044a134c2f940219e42028404d40198042009200bc019004a001c0008017003701745fe4017803200940218081000e1644000801b002e015a00dcb551802036460240178006005a00cc025008602040234011800e00340128043000202040828011078e0c741a283430802170c03a806880230094021859109a2135c006801108ea13b404080570a42034c11890d90c86024c2e784de80230efc1bd4007804a00440038020802f010c0408105009e137c2f981f900c5001e0038025001a162c00b858f0be600642638557082d006600b80110be606b40218081020a111c025401780860204008803100ad0036000800d003e006400b8ceb0b2200040c04019803200040068e54803300040068045004a010c0408017003a0034050805900fa0064011807d20f2010c040801d09be006c0ba8781009d008e0008dec8037010c2f981ad03b20a8c01b90d8803300940218081002e00742c8800100422dc43b48db31ac200bc44d400d804a005c00880190042006c6a0805900220a1c04585f3001a18bc0ab401b8022353a00cc35f004a010c0408017003a01f483c908300ae006c26f4017802e009400f80430102006404180a10e91006600b80250086007c04080a10e9213cc14381ce8003009400c803f0002008c02180810eb9008e0248022802f163c00b402380860204011805680930004001800100860204035801d00463502018c3cb00410006000859100622e0c024804d001204cc5ba8b8108fa2de2026c04d000200c45c180491721013e021810521b20ea426f860f0be5012614380430102007408284df079605cc0ba81f900da07a410b83a921b100c602180810002007401890712112424c2c780231762007c0218081086615241d5805701ae162c5d740018086012403380008093010c0248000809b02f45994049972201240628b328093012401380090041012602180018b1e000201fc0890033009401f80a10086020400c8d430012042a01fc0250142009401f801f0086020400e8067004a006402180811e0d006602180810142007402482870be606b403e9083021e08dc10a8019044a350a024c049039e010a024c043007e007c0408067008f028400e403f865602dc195840700a100966a3800f004a380201dc0b501b60372012cd47002200ec012807f1c650096077802d006601346a3803b002200947b78f7f192a1abc06a403b9a8e000c01f803b008e019c00f4047807e030c5c4403f8292351a01dc0ef005a00cc03e908306be00fc20a803b0b162f54682812101861c9c073403b81de00b40198be3018600ea01fc07b0e2602441bc837508be103403c9039007e00ee01d801e807f0bf42198bd50b1e2f9201dc3cb0076114c025403b82422e22019ce190066013c70d803b0b1e20ac01d8099003d00ee03980eb007e387c0be80e5007601e403e80a520b6197c13686d300aa085c0d6858f0b22085407e8f65011900ee01f80e50076011c01f8e1f011a01245568aaf02fa01e405280a920b60adc0f781c50da501261d5803f1c3e153403d85b70e261dec2c58e2700c20c842fb842b0b3a103201dc03f01ca387c023808d03822abc0d881bd02fa016c03c80a501520214339905b070600ec369829304a60382023c05f015d00fe1e5817d00ce339403e865f076a3892019c0331c3d00960048d46803f084400f802d1c39007e00f80151c61007e6f78e43003e008e0248042803f00fc021401b8be605d40d6813501f1005e0008017005a032200bc001010e03bc348801b002e03b45c84017800a2e6c0008043000a004c011841117062e7400b8b95017e2e22000c01b003e0094000804700ca044404e8bfc80cb2fb40038fa6808f000400d801f004a0204023806500e2023c0038f03009a3eca047c081176e01345fc40718bce1ba42ec83ab020e3eb40ed88bd0ac501960e78591050e13cc03885d900ca00440104065850e13cc0328c0080e3023c0038070811f0ec4612407187623fba023c001008e001c0018db0808f038c000c01b003e0094023800100e2023c0048b72811f0004040805700120254026808e812b1d244458bb6811f10445c0407180122dd2023c01b003e01c45c88025011e2cf404a837f008e304a047c0810866015c0478591050e13cc20884651849023e0408bb7009a029a038c01b003e0094040808f00e210cc02b809f09e60a1c42080a7882202f4656409f88ca02f40328ca680e3025404f81a300e21c0c0538003188d02560408591009a025204fc0651f821abc64f409d80ca37c2047cdf11c8a019614384f300bb000c0104025802a009402e80011c660bd400a810500ca) (ReplayFast.packedGroup 3 0x5c1e58003000200745b240018002311200ec00f0b160072000c0011b4e36a40c18daa8007003c07b8a9b00060c8c0d68001188a0e646d44017800200140078021153606b40018b6f1b4a31144218da88007000c54d813f001e1dfc2c7858b0c8e00ec00b81ff012e29dc0588d408043003c00280210b1e00f426e835d07562d940008d4f1aa6204c61e40219b4e00045b783350042046c08a8c45028636a2010cc45028a369200dc009001a000408b8119035a03fc0108100803300040068009002a006c00c800f023206b40678d49044e008610a826d0145006e00d820f0201006e010813f00350086002800f0202)) (q (ReplayFast.packedGroup 2 0xb407780018002004c0044001801200540008101003e003c002858b16ca0cac38580b68003003400d801900120054015800f000a0004080877f0b1e004401d803d001600e42c88993110a000a005c0010202090401d877f033a004400783cb08ee083c059810300ee04e4001c0351a8100060058005001e) (ReplayFast.packedGroup 0 0xe000c01980008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29279 : (runProg 6 (evenMask 217) (s29279,get4 s29279 0) p29279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u57 := (R u121 Z2893 121)
  have good : Claims4 f s29279 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5394,Z7808,(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1238 96),Z6152,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z6844,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u121 Z3137 121),(R (R Z7308 u11 11) u75 75),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z401,Z5565,Z401,Z401⟩,⟨Z1506,Z6369,Z1506,Z1506⟩,⟨(R u48 Z2351 48),Z6947,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,(R (R Z7387 u11 11) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u66 Z926 66),Z5760,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1749,Z6596,Z1749,Z1749⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7096 u25 25),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3663,Z7511,Z3663,Z3663⟩⟩,⟨⟨Z1104,Z5860,Z1104,Z1104⟩,⟨Z1932,(R Z6763 u10 10),Z1932,Z1932⟩,⟨Z2890,(R Z7214 u10 10),Z2890,Z2890⟩,⟨Z3875,Z7647,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5423,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1333 u10 10),(R Z6216 u10 10),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2184 u105 105),Z6877,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3204,(R (R Z7326 u11 11) u75 75),Z3204,Z3204⟩⟩,⟨⟨(R Z591 u10 10),Z5618,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1535 32),Z6409,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R Z6984 u25 25),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,(R Z7409 u13 13),Z3491,Z3491⟩⟩,⟨⟨Z992,Z5784,Z992,Z992⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6688,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2749,(R Z7126 u25 25),Z2749,Z2749⟩,⟨Z3759,Z7530,Z3759,Z3759⟩⟩,⟨⟨Z1142,Z5938,Z1142,Z1142⟩,⟨Z1969,(R Z6781 u13 13),Z1969,Z1969⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7238 u10 10) u25 25),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z5001,Z7686,Z5001,Z5001⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5484,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1397,(R (R Z6264 u11 11) u75 75),Z1397,Z1397⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6903 u10 10),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3261,(R (R (R Z7343 u11 11) u25 25) u75 75),Z3261,Z3261⟩⟩,⟨⟨Z702,Z5679,Z702,Z702⟩,⟨(R u32 Z1581 32),Z6464,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2456 48),Z7012,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3536,(R Z7451 u13 13),Z3536,Z3536⟩⟩,⟨⟨Z1021,Z5814,Z1021,Z1021⟩,⟨Z1848,Z6725,Z1848,Z1848⟩,⟨Z2790,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z2790,Z2790⟩,⟨Z3813,Z7559,Z3813,Z3813⟩⟩,⟨⟨Z1164,Z6028,Z1164,Z1164⟩,⟨Z2006,Z6802,Z2006,Z2006⟩,⟨Z3035,(R Z7261 u10 10),Z3035,Z3035⟩,⟨Z5192,(R Z7704 u25 25),Z5192,Z5192⟩⟩⟩,⟨⟨⟨Z336,Z5520,Z336,Z336⟩,⟨(R u96 Z1446 96),(R Z6320 u13 13),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2300 41),(R (R Z6922 u11 11) u75 75),(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨Z3331,(R (R Z7361 u11 11) u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5726,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6524 u25 25),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7053 u11 11) u13 13) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3620,Z7489,Z3620,Z3620⟩⟩,⟨⟨(R Z1064 u17 17),Z5842,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1873,Z6746,Z1873,Z1873⟩,⟨(R Z2838 u115 115),(R (R Z7192 u10 10) u13 13),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3852,(R Z7584 u25 25),Z3852,Z3852⟩⟩,⟨⟨Z1195,Z6080,Z1195,Z1195⟩,⟨(R u48 Z2032 48),Z6825,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3093,(R Z7291 u10 10),Z3093,Z3093⟩,⟨Z5362,Z7737,Z5362,Z5362⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5405,Z7817,(R u66 (R u65 Z66 65) 66)⟩,⟨(R u96 Z1245 96),Z6168,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u41 (R u9 Z2090 9) 41),Z6850,(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,⟨(R Z3155 u117 117),(R (R Z7312 u11 11) u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u66 Z496 66),Z5574,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1510,Z6380,Z1510,Z1510⟩,⟨(R u48 Z2362 48),Z6951,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,(R (R Z7391 u11 11) u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5767,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6616,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u49 Z2686 49),Z7110,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3670,(R Z7517 u25 25),Z3670,Z3670⟩⟩,⟨⟨Z1121,Z5864,Z1121,Z1121⟩,⟨Z1940,(R (R Z6767 u11 11) u75 75),Z1940,Z1940⟩,⟨(R u121 (R u113 Z2924 113) 121),(R Z7219 u10 10),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,⟨Z3884,Z7652,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5441,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1339,(R Z6228 u10 10),Z1339,Z1339⟩,⟨Z2188,Z6883,Z2188,Z2188⟩,⟨Z3211,(R (R Z7330 u11 11) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z647,Z5631,Z647,Z647⟩,⟨(R u96 Z1549 96),Z6428,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2409 48),(R Z6989 u25 25),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3500,(R Z7430 u13 13),Z3500,Z3500⟩⟩,⟨⟨Z1001,Z5788,Z1001,Z1001⟩,⟨Z1821,Z6704,Z1821,Z1821⟩,⟨(R Z2756 u50 50),Z7150,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3764,Z7536,Z3764,Z3764⟩⟩,⟨⟨Z1146,Z5977,Z1146,Z1146⟩,⟨Z1976,(R Z6785 u13 13),Z1976,Z1976⟩,⟨(R Z2998 u114 114),(R (R Z7243 u10 10) u25 25),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z5047,(R Z7691 u25 25),Z5047,Z5047⟩⟩⟩,⟨⟨⟨Z288,Z5498,Z288,Z288⟩,⟨(R Z1409 u75 75),(R (R Z6280 u11 11) u75 75),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2254 48),(R Z6909 u10 10),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7348 u11 11) u25 25) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z720,Z5692,Z720,Z720⟩,⟨(R u96 Z1601 96),Z6484,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2467 48),Z7026,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3568,(R Z7460 u13 13),Z3568,Z3568⟩⟩,⟨⟨Z1025,Z5824,Z1025,Z1025⟩,⟨Z1853,Z6729,Z1853,Z1853⟩,⟨Z2797,(R (R (R (R Z7177 u10 10) u11 11) u25 25) u75 75),Z2797,Z2797⟩,⟨Z3821,Z7563,Z3821,Z3821⟩⟩,⟨⟨Z1177,(R Z6044 u13 13),Z1177,Z1177⟩,⟨Z2014,(R Z6807 u25 25),Z2014,Z2014⟩,⟨(R Z3050 u115 115),(R Z7266 u10 10),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z5312,(R Z7709 u25 25),Z5312,Z5312⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5541,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),(R Z6340 u13 13),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2319 u13 13),(R (R Z6927 u11 11) u75 75),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3339,(R (R Z7366 u11 11) u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5741,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z6540,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R (R (R Z7057 u11 11) u25 25) u75 75),Z2628,Z2628⟩,⟨Z3639,Z7497,Z3639,Z3639⟩⟩,⟨⟨Z1070,Z5848,Z1070,Z1070⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6750 u10 10),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2843,(R (R Z7199 u10 10) u13 13),Z2843,Z2843⟩,⟨Z3859,Z7593,Z3859,Z3859⟩⟩,⟨⟨Z1199,Z6096,Z1199,Z1199⟩,⟨(R u48 Z2041 48),(R Z6829 u25 25),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3107,(R (R (R Z7295 u11 11) u13 13) u75 75),Z3107,Z3107⟩,⟨Z5370,Z7747,Z5370,Z5370⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5410,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u121 Z1287 121),(R (R Z6175 u10 10) u13 13),(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨(R u41 Z2141 41),Z6854,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3167,(R (R Z7317 u11 11) u75 75),Z3167,Z3167⟩⟩,⟨⟨Z501,Z5580,Z501,Z501⟩,⟨(R u32 Z1520 32),Z6396,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),(R Z6960 u25 25),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,(R (R Z7395 u11 11) u75 75),Z3437,Z3437⟩⟩,⟨⟨Z967,Z5773,Z967,Z967⟩,⟨(R (R Z1787 u3 3) u33 33),Z6656,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2693 49),Z7115,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3697,(R Z7521 u25 25),Z3697,Z3697⟩⟩,⟨⟨Z1127,Z5870,Z1127,Z1127⟩,⟨Z1953,(R (R Z6771 u11 11) u75 75),Z1953,Z1953⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7227 u10 10) u25 25),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,⟨Z4819,Z7659,Z4819,Z4819⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5464,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1355,(R (R Z6244 u11 11) u75 75),Z1355,Z1355⟩,⟨(R u41 Z2201 41),(R Z6890 u25 25),(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3226,(R (R Z7334 u11 11) u75 75),Z3226,Z3226⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5645,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z6436,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),Z6996,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3514,(R (R Z7434 u13 13) u25 25),Z3514,Z3514⟩⟩,⟨⟨Z1005,Z5799,Z1005,Z1005⟩,⟨Z1827,(R Z6714 u10 10),Z1827,Z1827⟩,⟨Z2780,Z7162,Z2780,Z2780⟩,⟨Z3771,Z7541,Z3771,Z3771⟩⟩,⟨⟨Z1151,(R Z5988 u25 25),Z1151,Z1151⟩,⟨Z1989,(R Z6791 u13 13),Z1989,Z1989⟩,⟨Z3009,(R Z7248 u10 10),Z3009,Z3009⟩,⟨Z5137,(R Z7695 u25 25),Z5137,Z5137⟩⟩⟩,⟨⟨⟨Z293,Z5504,Z293,Z293⟩,⟨(R u32 Z1420 32),(R (R Z6288 u11 11) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R Z6914 u10 10),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7352 u11 11) u25 25) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5704,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1605 96),(R Z6500 u25 25),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3595,(R Z7480 u13 13),Z3595,Z3595⟩⟩,⟨⟨Z1037,Z5831,Z1037,Z1037⟩,⟨Z1863,Z6736,Z1863,Z1863⟩,⟨(R Z2810 u51 51),(R (R (R Z7182 u10 10) u11 11) u75 75),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3827,Z7568,Z3827,Z3827⟩⟩,⟨⟨Z1185,Z6056,Z1185,Z1185⟩,⟨Z2018,Z6816,Z2018,Z2018⟩,⟨Z3066,(R Z7279 u10 10),Z3066,Z3066⟩,⟨Z5335,(R Z7722 u25 25),Z5335,Z5335⟩⟩⟩,⟨⟨⟨Z354,Z5549,Z354,Z354⟩,⟨Z1481,(R Z6348 u13 13),Z1481,Z1481⟩,⟨Z2337,(R (R Z6931 u11 11) u75 75),Z2337,Z2337⟩,⟨Z3359,(R (R Z7371 u11 11) u75 75),Z3359,Z3359⟩⟩,⟨⟨Z894,Z5747,Z894,Z894⟩,⟨(R u96 Z1657 96),Z6560,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,(R (R Z7062 u11 11) u75 75),Z2648,Z2648⟩,⟨Z3645,(R Z7501 u25 25),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5852,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6754 u10 10),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2865,(R Z7203 u10 10),Z2865,Z2865⟩,⟨Z3863,(R Z7634 u25 25),Z3863,Z3863⟩⟩,⟨⟨(R u32 Z1210 32),Z6120,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),(R Z6834 u25 25),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3115,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3115,Z3115⟩,⟨Z5374,Z7770,Z5374,Z5374⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z5415,Z158,Z158⟩,⟨Z1322,(R (R Z6192 u10 10) u25 25),Z1322,Z1322⟩,⟨Z2176,Z6861,Z2176,Z2176⟩,⟨Z3182,(R (R (R Z7321 u11 11) u25 25) u75 75),Z3182,Z3182⟩⟩,⟨⟨(R u66 Z505 66),Z5585,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u32 Z1531 32),Z6404,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),Z6973,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3460,(R (R Z7400 u13 13) u25 25),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5777,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1796,Z6672,Z1796,Z1796⟩,⟨(R u49 Z2700 49),(R Z7120 u25 25),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3713,Z7526,Z3713,Z3713⟩⟩,⟨⟨Z1131,Z5906,Z1131,Z1131⟩,⟨Z1958,(R (R Z6776 u11 11) u75 75),Z1958,Z1958⟩,⟨Z2959,(R Z7232 u10 10),Z2959,Z2959⟩,⟨Z4884,Z7678,Z4884,Z4884⟩⟩⟩,⟨⟨⟨Z267,Z5478,Z267,Z267⟩,⟨Z1369,(R (R (R Z6249 u11 11) u25 25) u75 75),Z1369,Z1369⟩,⟨(R (R Z2237 u75 75) u105 105),Z6898,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3236,(R (R Z7339 u11 11) u75 75),Z3236,Z3236⟩⟩,⟨⟨Z671,Z5652,Z671,Z671⟩,⟨(R u32 Z1575 32),(R Z6450 u25 25),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),Z7003,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3521,(R (R Z7443 u13 13) u25 25),Z3521,Z3521⟩⟩,⟨⟨Z1016,Z5807,Z1016,Z1016⟩,⟨Z1844,(R Z6720 u25 25),Z1844,Z1844⟩,⟨(R (R Z2785 u114 114) u117 117),Z7167,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3794,Z7545,Z3794,Z3794⟩⟩,⟨⟨Z1160,Z6008,Z1160,Z1160⟩,⟨Z1995,Z6796,Z1995,Z1995⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7255 u10 10),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z5183,(R Z7700 u25 25),Z5183,Z5183⟩⟩⟩,⟨⟨⟨Z309,Z5508,Z309,Z309⟩,⟨(R u32 Z1432 32),(R Z6300 u13 13),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R (R Z6918 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3320,(R (R Z7357 u11 11) u75 75),Z3320,Z3320⟩⟩,⟨⟨(R Z772 u75 75),Z5715,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1636 32),(R Z6511 u25 25),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2479 112),(R Z7048 u10 10),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3616,(R Z7485 u13 13),Z3616,Z3616⟩⟩,⟨⟨Z1041,Z5837,Z1041,Z1041⟩,⟨Z1868,Z6742,Z1868,Z1868⟩,⟨Z2833,(R (R (R Z7186 u10 10) u11 11) u75 75),Z2833,Z2833⟩,⟨Z3831,(R Z7579 u25 25),Z3831,Z3831⟩⟩,⟨⟨Z1189,Z6061,Z1189,Z1189⟩,⟨Z2024,Z6820,Z2024,Z2024⟩,⟨Z3078,(R Z7286 u10 10),Z3078,Z3078⟩,⟨Z5339,(R Z7727 u25 25),Z5339,Z5339⟩⟩⟩,⟨⟨⟨Z380,Z5560,Z380,Z380⟩,⟨Z1498,(R Z6359 u25 25),Z1498,Z1498⟩,⟨(R Z2344 u105 105),(R Z6937 u13 13),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3380,(R (R Z7375 u11 11) u75 75),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5753,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6580,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7066 u11 11) u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3656,Z7507,Z3656,Z3656⟩⟩,⟨⟨Z1099,Z5856,Z1099,Z1099⟩,⟨Z1924,(R Z6759 u10 10),Z1924,Z1924⟩,⟨Z2873,(R Z7209 u10 10),Z2873,Z2873⟩,⟨Z3869,(R Z7639 u25 25),Z3869,Z3869⟩⟩,⟨⟨(R u96 Z1229 96),Z6132,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R Z6838 u25 25),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3130 u57 57),(R (R (R Z7304 u11 11) u13 13) u75 75),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z5381,Z7787,Z5381,Z5381⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5400,Z7810,(R u66 (R u65 Z63 65) 66)⟩,⟨(R u96 Z1241 96),Z6156,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6846,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3141,(R (R (R Z7309 u11 11) u25 25) u75 75),Z3141,Z3141⟩⟩,⟨⟨Z403,Z5569,Z403,Z403⟩,⟨Z1507,Z6371,Z1507,Z1507⟩,⟨(R u48 Z2352 48),(R Z6948 u25 25),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3390,(R (R Z7388 u11 11) u75 75),Z3390,Z3390⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5762,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u66 Z1751 66),Z6600,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7097,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3665,(R Z7512 u25 25),Z3665,Z3665⟩⟩,⟨⟨Z1105,Z5861,Z1105,Z1105⟩,⟨Z1933,(R (R (R Z6764 u11 11) u13 13) u75 75),Z1933,Z1933⟩,⟨Z2891,(R (R Z7216 u10 10) u25 25),Z2891,Z2891⟩,⟨Z3878,Z7648,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5427,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1335,(R Z6220 u10 10),Z1335,Z1335⟩,⟨(R Z2185 u105 105),Z6878,(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3206,(R (R Z7327 u11 11) u75 75),Z3206,Z3206⟩⟩,⟨⟨(R Z614 u75 75),Z5623,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1546 96),Z6412,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),(R Z6986 u25 25),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R (R Z7423 u13 13) u25 25),Z3495,Z3495⟩⟩,⟨⟨Z993,Z5785,Z993,Z993⟩,⟨Z1818,Z6692,Z1818,Z1818⟩,⟨Z2750,Z7133,Z2750,Z2750⟩,⟨Z3761,Z7531,Z3761,Z3761⟩⟩,⟨⟨Z1143,Z5942,Z1143,Z1143⟩,⟨Z1971,(R (R Z6782 u13 13) u25 25),Z1971,Z1971⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7239 u10 10) u25 25),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z5028,Z7687,Z5028,Z5028⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5486,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1404,(R (R Z6270 u11 11) u75 75),Z1404,Z1404⟩,⟨(R u48 Z2243 48),(R Z6905 u10 10),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3262,(R (R (R Z7344 u11 11) u25 25) u75 75),Z3262,Z3262⟩⟩,⟨⟨Z703,Z5681,Z703,Z703⟩,⟨(R u32 Z1582 32),Z6472,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),Z7015,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3563,(R Z7452 u13 13),Z3563,Z3563⟩⟩,⟨⟨Z1022,Z5815,Z1022,Z1022⟩,⟨Z1850,Z6726,Z1850,Z1850⟩,⟨Z2791,(R (R (R Z7174 u10 10) u11 11) u75 75),Z2791,Z2791⟩,⟨Z3816,Z7560,Z3816,Z3816⟩⟩,⟨⟨Z1167,Z6029,Z1167,Z1167⟩,⟨Z2007,Z6803,Z2007,Z2007⟩,⟨(R u121 Z3038 121),(R Z7262 u10 10),(R u121 Z3038 121),(R u121 Z3038 121)⟩,⟨Z5283,(R Z7706 u25 25),Z5283,Z5283⟩⟩⟩,⟨⟨⟨Z346,Z5526,Z346,Z346⟩,⟨(R u96 Z1450 96),(R Z6328 u13 13),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,(R (R Z6923 u11 11) u75 75),Z2303,Z2303⟩,⟨Z3333,(R (R Z7362 u11 11) u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5728,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),(R Z6528 u25 25),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),(R (R Z7054 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3632,(R Z7490 u25 25),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5844,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1879,Z6747,Z1879,Z1879⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7193 u10 10) u13 13),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3854,(R Z7585 u25 25),Z3854,Z3854⟩⟩,⟨⟨Z1196,Z6084,Z1196,Z1196⟩,⟨(R u48 Z2035 48),Z6826,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3099,(R Z7292 u10 10),Z3099,Z3099⟩,⟨Z5363,Z7740,Z5363,Z5363⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5407,Z7845,(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1247 96),(R (R (R Z6170 u10 10) u11 11) u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u41 (R u9 Z2096 9) 41),Z6851,(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩,⟨Z3158,(R (R Z7314 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z497,Z5576,Z497,Z497⟩,⟨Z1512,Z6384,Z1512,Z1512⟩,⟨(R u48 Z2364 48),Z6955,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R (R Z7392 u11 11) u75 75),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5768,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,⟨(R u49 Z2687 49),Z7112,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3675,(R Z7518 u25 25),Z3675,Z3675⟩⟩,⟨⟨Z1122,Z5866,Z1122,Z1122⟩,⟨Z1943,(R (R (R Z6768 u11 11) u25 25) u75 75),Z1943,Z1943⟩,⟨(R u121 (R u113 Z2928 113) 121),(R Z7221 u10 10),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,⟨Z3885,Z7654,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z185,Z5452,Z185,Z185⟩,⟨Z1343,(R Z6232 u10 10),Z1343,Z1343⟩,⟨Z2189,(R Z6884 u10 10),Z2189,Z2189⟩,⟨Z3222,(R (R Z7331 u11 11) u75 75),Z3222,Z3222⟩⟩,⟨⟨Z648,Z5636,Z648,Z648⟩,⟨(R u96 Z1556 96),Z6432,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R Z6990 u25 25),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3501,(R Z7431 u13 13),Z3501,Z3501⟩⟩,⟨⟨Z1002,Z5792,Z1002,Z1002⟩,⟨Z1822,Z6708,Z1822,Z1822⟩,⟨(R Z2757 u50 50),Z7151,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3765,Z7537,Z3765,Z3765⟩⟩,⟨⟨Z1147,Z5979,Z1147,Z1147⟩,⟨Z1977,(R Z6787 u13 13),Z1977,Z1977⟩,⟨Z2999,(R (R Z7244 u10 10) u25 25),Z2999,Z2999⟩,⟨Z5053,(R Z7692 u25 25),Z5053,Z5053⟩⟩⟩,⟨⟨⟨Z289,Z5499,Z289,Z289⟩,⟨(R Z1411 u75 75),(R (R Z6282 u11 11) u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2259 48),(R Z6911 u10 10),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7349 u11 11) u25 25) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z721,Z5697,Z721,Z721⟩,⟨(R u96 Z1602 96),Z6488,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),Z7031,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3589,(R Z7467 u13 13),Z3589,Z3589⟩⟩,⟨⟨Z1031,Z5825,Z1031,Z1031⟩,⟨Z1854,Z6730,Z1854,Z1854⟩,⟨Z2801,(R (R (R Z7178 u10 10) u11 11) u75 75),Z2801,Z2801⟩,⟨Z3823,Z7564,Z3823,Z3823⟩⟩,⟨⟨Z1178,Z6045,Z1178,Z1178⟩,⟨Z2015,Z6808,Z2015,Z2015⟩,⟨Z3052,(R Z7268 u10 10),Z3052,Z3052⟩,⟨Z5323,(R Z7710 u25 25),Z5323,Z5323⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5543,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1458 96),(R Z6344 u13 13),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2330,(R (R Z6928 u11 11) u75 75),Z2330,Z2330⟩,⟨Z3351,(R (R Z7367 u11 11) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5742,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z6548,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R (R Z7058 u11 11) u75 75),Z2645,Z2645⟩,⟨Z3641,Z7498,Z3641,Z3641⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5849,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6751 u10 10),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2844,(R (R Z7200 u10 10) u13 13),Z2844,Z2844⟩,⟨Z3860,Z7626,Z3860,Z3860⟩⟩,⟨⟨Z1200,Z6100,Z1200,Z1200⟩,⟨(R u48 Z2044 48),(R Z6830 u25 25),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3108,(R (R (R (R Z7296 u11 11) u13 13) u25 25) u75 75),Z3108,Z3108⟩,⟨Z5371,Z7759,Z5371,Z5371⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5411,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u121 Z1293 121),(R Z6177 u10 10),(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R u41 Z2142 41),Z6855,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3175,(R (R Z7318 u11 11) u75 75),Z3175,Z3175⟩⟩,⟨⟨(R u66 Z502 66),Z5581,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u32 Z1522 32),Z6398,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2378 112),Z6961,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3452,(R (R Z7396 u11 11) u75 75),Z3452,Z3452⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5774,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6660,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2694 49),Z7116,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3703,Z7522,Z3703,Z3703⟩⟩,⟨⟨Z1128,Z5871,Z1128,Z1128⟩,⟨Z1954,(R (R Z6773 u11 11) u75 75),Z1954,Z1954⟩,⟨(R u121 (R Z2942 u105 105) 121),(R Z7228 u10 10),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩,⟨Z4848,Z7663,Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z247,Z5473,Z247,Z247⟩,⟨Z1356,(R (R Z6245 u11 11) u75 75),Z1356,Z1356⟩,⟨(R u41 Z2203 41),Z6891,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3229,(R (R Z7335 u11 11) u75 75),Z3229,Z3229⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5648,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z6440,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2431 112),Z6997,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3515,(R (R Z7435 u13 13) u25 25),Z3515,Z3515⟩⟩,⟨⟨Z1009,Z5800,Z1009,Z1009⟩,⟨Z1828,(R (R Z6715 u11 11) u75 75),Z1828,Z1828⟩,⟨(R (R Z2781 u114 114) u117 117),Z7164,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3773,Z7542,Z3773,Z3773⟩⟩,⟨⟨Z1152,Z5992,Z1152,Z1152⟩,⟨Z1990,(R Z6792 u13 13),Z1990,Z1990⟩,⟨Z3018,(R Z7251 u10 10),Z3018,Z3018⟩,⟨Z5147,(R Z7696 u25 25),Z5147,Z5147⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5505,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1424 32),(R (R Z6292 u11 11) u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),(R Z6915 u10 10),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7353 u11 11) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z748 u13 13),Z5706,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1606 96),(R Z6503 u25 25),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),(R Z7041 u10 10),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3613,(R Z7482 u13 13),Z3613,Z3613⟩⟩,⟨⟨Z1038,Z5832,Z1038,Z1038⟩,⟨Z1865,(R Z6737 u25 25),Z1865,Z1865⟩,⟨(R Z2813 u51 51),(R (R (R Z7183 u10 10) u11 11) u75 75),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3828,Z7574,Z3828,Z3828⟩⟩,⟨⟨Z1186,(R Z6057 u25 25),Z1186,Z1186⟩,⟨Z2019,Z6817,Z2019,Z2019⟩,⟨Z3067,(R Z7280 u10 10),Z3067,Z3067⟩,⟨Z5336,(R Z7723 u25 25),Z5336,Z5336⟩⟩⟩,⟨⟨⟨Z377,Z5550,Z377,Z377⟩,⟨(R (R Z1489 u13 13) u25 25),Z6352,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2341,(R Z6932 u13 13),Z2341,Z2341⟩,⟨Z3372,(R (R Z7372 u11 11) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5748,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6564,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7063 u11 11) u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3647,Z7502,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5853,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6755 u10 10),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2866,(R Z7205 u10 10),Z2866,Z2866⟩,⟨Z3864,(R Z7635 u25 25),Z3864,Z3864⟩⟩,⟨⟨(R u32 Z1216 32),Z6124,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R Z6835 u25 25),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3120,(R (R (R Z7301 u11 11) u13 13) u75 75),Z3120,Z3120⟩,⟨Z5376,Z7771,Z5376,Z5376⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z5416,Z159,Z159⟩,⟨Z1325,(R Z6196 u10 10),Z1325,Z1325⟩,⟨Z2179,Z6862,Z2179,Z2179⟩,⟨Z3184,(R (R Z7322 u11 11) u75 75),Z3184,Z3184⟩⟩,⟨⟨(R Z508 u73 73),Z5586,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1532 32),(R Z6405 u25 25),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),Z6981,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3467,(R Z7401 u13 13),Z3467,Z3467⟩⟩,⟨⟨Z989,Z5778,Z989,Z989⟩,⟨(R (R Z1812 u97 97) u115 115),Z6676,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2734,(R Z7123 u25 25),Z2734,Z2734⟩,⟨Z3733,Z7527,Z3733,Z3733⟩⟩,⟨⟨Z1134,Z5914,Z1134,Z1134⟩,⟨Z1959,(R (R Z6777 u11 11) u75 75),Z1959,Z1959⟩,⟨Z2962,(R Z7233 u10 10),Z2962,Z2962⟩,⟨Z4900,Z7681,Z4900,Z4900⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5479,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1378,(R (R (R Z6250 u11 11) u25 25) u75 75),Z1378,Z1378⟩,⟨(R (R Z2238 u75 75) u105 105),Z6900,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3251,(R (R Z7340 u11 11) u75 75),Z3251,Z3251⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5668,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1576 32),(R Z6452 u25 25),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),Z7004,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,(R Z7444 u13 13),Z3524,Z3524⟩⟩,⟨⟨Z1017,Z5809,Z1017,Z1017⟩,⟨Z1845,Z6721,Z1845,Z1845⟩,⟨(R Z2786 u114 114),Z7169,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3795,Z7553,Z3795,Z3795⟩⟩,⟨⟨Z1161,Z6012,Z1161,Z1161⟩,⟨Z1996,Z6797,Z1996,Z1996⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7256 u10 10),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z5188,(R Z7701 u25 25),Z5188,Z5188⟩⟩⟩,⟨⟨⟨Z310,Z5513,Z310,Z310⟩,⟨(R u96 Z1440 96),(R (R Z6305 u13 13) u25 25),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R (R Z6919 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R (R Z7358 u11 11) u75 75),Z3322,Z3322⟩⟩,⟨⟨(R Z773 u75 75),Z5716,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1642 32),(R Z6512 u25 25),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),(R Z7049 u10 10),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3617,(R Z7486 u13 13),Z3617,Z3617⟩⟩,⟨⟨Z1042,Z5839,Z1042,Z1042⟩,⟨Z1869,Z6743,Z1869,Z1869⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7187 u10 10) u11 11) u75 75),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3832,(R Z7580 u25 25),Z3832,Z3832⟩⟩,⟨⟨Z1190,Z6062,Z1190,Z1190⟩,⟨Z2025,Z6821,Z2025,Z2025⟩,⟨Z3086,(R Z7287 u10 10),Z3086,Z3086⟩,⟨Z5353,(R Z7728 u25 25),Z5353,Z5353⟩⟩⟩,⟨⟨⟨Z385,Z5562,Z385,Z385⟩,⟨Z1500,(R Z6360 u25 25),Z1500,Z1500⟩,⟨(R Z2346 u105 105),(R Z6940 u13 13),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3382,(R (R Z7376 u11 11) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z920,Z5757,Z920,Z920⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6584,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2673,(R (R Z7067 u11 11) u75 75),Z2673,Z2673⟩,⟨Z3658,Z7508,Z3658,Z3658⟩⟩,⟨⟨Z1100,Z5857,Z1100,Z1100⟩,⟨Z1927,(R Z6760 u10 10),Z1927,Z1927⟩,⟨Z2878,(R Z7210 u10 10),Z2878,Z2878⟩,⟨Z3870,(R Z7640 u25 25),Z3870,Z3870⟩⟩,⟨⟨(R u96 Z1232 96),Z6136,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6839,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3131 u57 57),(R (R (R Z7305 u11 11) u13 13) u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z5389,Z7790,Z5389,Z5389⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5403,Z7811,(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1242 96),Z6160,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u41 Z2084 41),Z6847,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨(R u121 Z3144 121),(R (R Z7310 u11 11) u75 75),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z404,Z5570,Z404,Z404⟩,⟨Z1508,Z6372,Z1508,Z1508⟩,⟨(R u48 Z2359 48),Z6949,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R (R Z7389 u11 11) u75 75),Z3394,Z3394⟩⟩,⟨⟨Z936,Z5764,Z936,Z936⟩,⟨(R u66 Z1753 66),Z6608,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R Z2680 u114 114),(R Z7107 u25 25),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3666,(R Z7513 u25 25),Z3666,Z3666⟩⟩,⟨⟨Z1112,Z5862,Z1112,Z1112⟩,⟨Z1934,(R (R Z6765 u11 11) u75 75),Z1934,Z1934⟩,⟨Z2892,(R Z7217 u10 10),Z2892,Z2892⟩,⟨Z3881,Z7650,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5429,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1336,(R Z6221 u10 10),Z1336,Z1336⟩,⟨(R Z2186 u105 105),Z6880,(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3207,(R (R Z7328 u11 11) u75 75),Z3207,Z3207⟩⟩,⟨⟨(R Z616 u75 75),Z5624,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1547 96),Z6416,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R Z6987 u25 25),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R Z7424 u13 13),Z3496,Z3496⟩⟩,⟨⟨Z995,Z5786,Z995,Z995⟩,⟨Z1819,Z6696,Z1819,Z1819⟩,⟨Z2754,Z7144,Z2754,Z2754⟩,⟨Z3762,Z7534,Z3762,Z3762⟩⟩,⟨⟨Z1144,Z5946,Z1144,Z1144⟩,⟨Z1972,(R Z6783 u13 13),Z1972,Z1972⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7240 u10 10) u25 25),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z5035,(R Z7688 u25 25),Z5035,Z5035⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5487,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R Z1407 u75 75),(R (R Z6272 u11 11) u75 75),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u48 Z2248 48),(R (R Z6906 u10 10) u25 25),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R (R (R Z7345 u11 11) u25 25) u75 75),Z3264,Z3264⟩⟩,⟨⟨Z704,Z5684,Z704,Z704⟩,⟨(R u96 Z1599 96),Z6476,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),Z7024,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3564,(R Z7453 u13 13),Z3564,Z3564⟩⟩,⟨⟨Z1023,Z5816,Z1023,Z1023⟩,⟨Z1851,Z6727,Z1851,Z1851⟩,⟨Z2795,(R (R (R Z7175 u10 10) u11 11) u75 75),Z2795,Z2795⟩,⟨Z3817,Z7561,Z3817,Z3817⟩⟩,⟨⟨Z1173,Z6031,Z1173,Z1173⟩,⟨Z2009,Z6805,Z2009,Z2009⟩,⟨(R u121 Z3041 121),(R Z7263 u10 10),(R u121 Z3041 121),(R u121 Z3041 121)⟩,⟨Z5293,(R Z7707 u25 25),Z5293,Z5293⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5529,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),(R Z6332 u13 13),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u41 Z2306 41),(R (R Z6924 u11 11) u75 75),(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨Z3335,(R (R Z7364 u11 11) u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5738,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6532 u25 25),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),(R (R Z7055 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3633,Z7491,Z3633,Z3633⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5845,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1892 u33 33),(R (R (R Z6748 u10 10) u11 11) u75 75),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2840,(R (R Z7197 u10 10) u13 13),Z2840,Z2840⟩,⟨Z3855,Z7588,Z3855,Z3855⟩⟩,⟨⟨Z1197,Z6088,Z1197,Z1197⟩,⟨(R u48 Z2038 48),Z6827,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3101,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3101,Z3101⟩,⟨Z5368,Z7743,Z5368,Z5368⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5408,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1281,(R (R (R Z6172 u10 10) u11 11) u75 75),Z1281,Z1281⟩,⟨(R (R u41 (R Z2104 u33 33) 41) u57 57),Z6852,(R (R u41 (R Z2104 u33 33) 41) u57 57),(R (R u41 (R Z2104 u33 33) 41) u57 57)⟩,⟨Z3163,(R (R Z7315 u11 11) u75 75),Z3163,Z3163⟩⟩,⟨⟨Z498,Z5577,Z498,Z498⟩,⟨Z1514,Z6388,Z1514,Z1514⟩,⟨(R u112 Z2375 112),Z6956,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R Z7393 u11 11) u75 75),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5770,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6624,Z1770,Z1770⟩,⟨(R u49 Z2688 49),Z7113,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3677,(R Z7519 u25 25),Z3677,Z3677⟩⟩,⟨⟨Z1125,Z5867,Z1125,Z1125⟩,⟨Z1950,(R (R Z6769 u11 11) u75 75),Z1950,Z1950⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7225 u10 10),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,⟨Z4804,Z7655,Z4804,Z4804⟩⟩⟩,⟨⟨⟨Z186,Z5453,Z186,Z186⟩,⟨Z1348,(R (R (R Z6234 u11 11) u13 13) u75 75),Z1348,Z1348⟩,⟨(R u41 Z2192 41),(R (R Z6885 u11 11) u75 75),(R u41 Z2192 41),(R u41 Z2192 41)⟩,⟨Z3223,(R (R (R Z7332 u11 11) u25 25) u75 75),Z3223,Z3223⟩⟩,⟨⟨Z654,Z5641,Z654,Z654⟩,⟨(R u96 Z1558 96),Z6433,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),(R Z6991 u25 25),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3505,(R Z7432 u13 13),Z3505,Z3505⟩⟩,⟨⟨Z1003,Z5794,Z1003,Z1003⟩,⟨Z1824,Z6712,Z1824,Z1824⟩,⟨(R Z2759 u50 50),Z7158,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3767,Z7538,Z3767,Z3767⟩⟩,⟨⟨Z1148,Z5980,Z1148,Z1148⟩,⟨Z1978,(R Z6788 u13 13),Z1978,Z1978⟩,⟨Z3005,(R (R Z7246 u10 10) u25 25),Z3005,Z3005⟩,⟨Z5055,(R Z7693 u25 25),Z5055,Z5055⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5501,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u32 Z1414 32),(R (R Z6284 u11 11) u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),(R Z6912 u10 10),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7350 u11 11) u25 25) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z723,Z5698,Z723,Z723⟩,⟨(R u96 Z1603 96),Z6492,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),Z7033,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3591,(R Z7478 u13 13),Z3591,Z3591⟩⟩,⟨⟨Z1035,Z5826,Z1035,Z1035⟩,⟨Z1858,(R Z6731 u10 10),Z1858,Z1858⟩,⟨Z2807,(R (R (R Z7179 u10 10) u11 11) u75 75),Z2807,Z2807⟩,⟨Z3824,Z7565,Z3824,Z3824⟩⟩,⟨⟨Z1180,Z6048,Z1180,Z1180⟩,⟨Z2016,Z6809,Z2016,Z2016⟩,⟨Z3054,(R Z7270 u10 10),Z3054,Z3054⟩,⟨Z5330,(R Z7711 u25 25),Z5330,Z5330⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5547,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1466,(R Z6345 u13 13),Z1466,Z1466⟩,⟨Z2331,(R (R Z6929 u11 11) u75 75),Z2331,Z2331⟩,⟨Z3352,(R (R Z7368 u11 11) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5743,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z6552,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2646,(R (R Z7059 u11 11) u75 75),Z2646,Z2646⟩,⟨Z3642,Z7499,Z3642,Z3642⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5850,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6752 u10 10),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2861,(R (R Z7201 u10 10) u13 13),Z2861,Z2861⟩,⟨Z3861,Z7629,Z3861,Z3861⟩⟩,⟨⟨(R u32 Z1203 32),(R Z6104 u10 10),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),(R Z6831 u25 25),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3109,(R (R (R Z7297 u11 11) u13 13) u75 75),Z3109,Z3109⟩,⟨Z5372,Z7762,Z5372,Z5372⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5413,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z6186 u10 10),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u41 Z2144 41),Z6858,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3176,(R (R Z7319 u11 11) u75 75),Z3176,Z3176⟩⟩,⟨⟨(R u66 Z503 66),Z5582,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u32 Z1523 32),Z6400,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2385 112),(R Z6971 u25 25),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3455,(R (R Z7397 u11 11) u75 75),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5775,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6664,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2698 49),Z7117,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3704,Z7523,Z3704,Z3704⟩⟩,⟨⟨Z1129,Z5872,Z1129,Z1129⟩,⟨Z1955,(R (R Z6774 u11 11) u75 75),Z1955,Z1955⟩,⟨Z2946,(R Z7229 u10 10),Z2946,Z2946⟩,⟨Z4858,Z7665,Z4858,Z4858⟩⟩⟩,⟨⟨⟨Z261,Z5476,Z261,Z261⟩,⟨Z1359,(R (R Z6247 u11 11) u75 75),Z1359,Z1359⟩,⟨Z2223,Z6893,Z2223,Z2223⟩,⟨Z3232,(R (R Z7337 u11 11) u75 75),Z3232,Z3232⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5649,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z6444,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),Z6999,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3517,(R (R Z7438 u13 13) u25 25),Z3517,Z3517⟩⟩,⟨⟨Z1014,Z5801,Z1014,Z1014⟩,⟨Z1834,(R Z6716 u13 13),Z1834,Z1834⟩,⟨(R (R Z2782 u114 114) u117 117),Z7165,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3774,Z7543,Z3774,Z3774⟩⟩,⟨⟨Z1154,Z5996,Z1154,Z1154⟩,⟨Z1991,Z6794,Z1991,Z1991⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7253 u10 10),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z5164,(R Z7697 u25 25),Z5164,Z5164⟩⟩⟩,⟨⟨⟨Z300,Z5506,Z300,Z300⟩,⟨(R u32 Z1426 32),(R Z6293 u13 13),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),(R Z6916 u10 10),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7354 u11 11) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z764,Z5707,Z764,Z764⟩,⟨(R u96 Z1607 96),(R Z6504 u25 25),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2477 112),(R (R Z7042 u10 10) u25 25),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3614,(R Z7483 u13 13),Z3614,Z3614⟩⟩,⟨⟨Z1039,Z5833,Z1039,Z1039⟩,⟨Z1866,Z6738,Z1866,Z1866⟩,⟨Z2821,(R (R (R Z7184 u10 10) u11 11) u75 75),Z2821,Z2821⟩,⟨Z3829,Z7577,Z3829,Z3829⟩⟩,⟨⟨Z1187,(R Z6059 u25 25),Z1187,Z1187⟩,⟨Z2020,(R Z6818 u25 25),Z2020,Z2020⟩,⟨Z3075,(R Z7282 u10 10),Z3075,Z3075⟩,⟨Z5337,(R Z7725 u25 25),Z5337,Z5337⟩⟩⟩,⟨⟨⟨Z378,Z5554,Z378,Z378⟩,⟨(R Z1490 u13 13),Z6356,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2342 u105 105),(R (R Z6935 u13 13) u25 25),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3375,(R (R Z7373 u11 11) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5750,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6568,Z1712,Z1712⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7064 u11 11) u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3649,Z7503,Z3649,Z3649⟩⟩,⟨⟨Z1095,Z5854,Z1095,Z1095⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6756 u10 10),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2867,(R Z7206 u10 10),Z2867,Z2867⟩,⟨Z3866,(R Z7637 u25 25),Z3866,Z3866⟩⟩,⟨⟨(R u32 Z1219 32),(R Z6128 u25 25),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z6836 u25 25),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,(R (R (R Z7302 u11 11) u13 13) u75 75),Z3121,Z3121⟩,⟨Z5377,Z7775,Z5377,Z5377⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z5417,Z160,Z160⟩,⟨(R (R Z1328 u10 10) u25 25),(R Z6200 u10 10),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2182,Z6873,Z2182,Z2182⟩,⟨Z3189,(R (R Z7323 u11 11) u75 75),Z3189,Z3189⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5597,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1533 32),(R Z6407 u25 25),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),(R Z6982 u25 25),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,(R Z7402 u13 13),Z3488,Z3488⟩⟩,⟨⟨Z990,Z5779,Z990,Z990⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6680,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2736,(R Z7124 u25 25),Z2736,Z2736⟩,⟨Z3756,Z7528,Z3756,Z3756⟩⟩,⟨⟨Z1139,Z5922,Z1139,Z1139⟩,⟨Z1960,(R (R Z6778 u11 11) u75 75),Z1960,Z1960⟩,⟨Z2965,(R Z7236 u10 10),Z2965,Z2965⟩,⟨Z4902,Z7682,Z4902,Z4902⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5480,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1388,(R (R (R Z6252 u11 11) u25 25) u75 75),Z1388,Z1388⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R (R Z6901 u10 10) u11 11) u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3259,(R (R Z7341 u11 11) u75 75),Z3259,Z3259⟩⟩,⟨⟨(R Z695 u13 13),Z5669,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1577 32),Z6456,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),Z7005,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,(R Z7448 u13 13),Z3525,Z3525⟩⟩,⟨⟨Z1018,Z5812,Z1018,Z1018⟩,⟨Z1846,Z6722,Z1846,Z1846⟩,⟨Z2787,Z7171,Z2787,Z2787⟩,⟨Z3799,Z7556,Z3799,Z3799⟩⟩,⟨⟨Z1162,Z6016,Z1162,Z1162⟩,⟨Z2001,Z6798,Z2001,Z2001⟩,⟨(R u121 Z3026 121),(R Z7259 u10 10),(R u121 Z3026 121),(R u121 Z3026 121)⟩,⟨Z5189,(R Z7702 u25 25),Z5189,Z5189⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5514,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),(R (R Z6307 u13 13) u25 25),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2292,(R (R Z6920 u11 11) u75 75),Z2292,Z2292⟩,⟨Z3326,(R (R Z7359 u11 11) u75 75),Z3326,Z3326⟩⟩,⟨⟨(R Z775 u75 75),Z5720,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1643 96),(R Z6516 u25 25),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R Z7051 u10 10),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3618,(R Z7487 u13 13),Z3618,Z3618⟩⟩,⟨⟨Z1044,Z5840,Z1044,Z1044⟩,⟨Z1870,Z6744,Z1870,Z1870⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7188 u10 10) u13 13),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3842,(R Z7582 u25 25),Z3842,Z3842⟩⟩,⟨⟨Z1191,Z6064,Z1191,Z1191⟩,⟨Z2027,Z6823,Z2027,Z2027⟩,⟨Z3087,(R Z7289 u10 10),Z3087,Z3087⟩,⟨Z5359,(R Z7729 u25 25),Z5359,Z5359⟩⟩⟩,⟨⟨⟨Z386,Z5563,Z386,Z386⟩,⟨Z1501,Z6364,Z1501,Z1501⟩,⟨(R Z2347 u105 105),(R Z6943 u13 13),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3384,(R (R Z7384 u11 11) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u66 Z921 66),Z5758,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6588,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7080 u13 13),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3660,Z7509,Z3660,Z3660⟩⟩,⟨⟨Z1101,Z5858,Z1101,Z1101⟩,⟨Z1930,(R Z6761 u10 10),Z1930,Z1930⟩,⟨Z2887,(R Z7212 u10 10),Z2887,Z2887⟩,⟨Z3873,(R Z7641 u25 25),Z3873,Z3873⟩⟩,⟨⟨(R u96 Z1235 96),Z6140,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6840,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3132 121),(R (R (R Z7306 u11 11) u13 13) u75 75),(R u121 Z3132 121),(R u121 Z3132 121)⟩,⟨Z5391,Z7793,Z5391,Z5391⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5404,Z7814,(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1244 96),Z6164,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u41 (R u9 Z2087 9) 41),Z6848,(R u41 (R u9 Z2087 9) 41),(R u41 (R u9 Z2087 9) 41)⟩,⟨(R u121 Z3150 121),(R (R Z7311 u11 11) u75 75),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z405,Z5571,Z405,Z405⟩,⟨Z1509,Z6377,Z1509,Z1509⟩,⟨(R u48 Z2360 48),Z6950,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z7390 u11 11) u75 75),Z3395,Z3395⟩⟩,⟨⟨Z941,Z5765,Z941,Z941⟩,⟨(R u66 Z1756 66),Z6612,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u49 Z2682 49),Z7108,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3668,(R Z7514 u25 25),Z3668,Z3668⟩⟩,⟨⟨Z1114,Z5863,Z1114,Z1114⟩,⟨Z1937,(R (R Z6766 u11 11) u75 75),Z1937,Z1937⟩,⟨(R u121 (R u113 Z2921 113) 121),(R Z7218 u10 10),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,⟨Z3882,Z7651,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5430,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1338,(R Z6224 u10 10),Z1338,Z1338⟩,⟨(R Z2187 u105 105),Z6882,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3210,(R (R Z7329 u11 11) u75 75),Z3210,Z3210⟩⟩,⟨⟨Z617,Z5628,Z617,Z617⟩,⟨(R u96 Z1548 96),Z6420,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),(R Z6988 u25 25),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3498,(R Z7425 u13 13),Z3498,Z3498⟩⟩,⟨⟨Z999,Z5787,Z999,Z999⟩,⟨Z1820,Z6700,Z1820,Z1820⟩,⟨(R Z2755 u50 50),Z7148,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3763,Z7535,Z3763,Z3763⟩⟩,⟨⟨Z1145,(R Z5964 u10 10),Z1145,Z1145⟩,⟨Z1974,(R Z6784 u13 13),Z1974,Z1974⟩,⟨(R u121 Z2978 121),(R (R Z7242 u10 10) u25 25),(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨Z5040,(R Z7689 u25 25),Z5040,Z5040⟩⟩⟩,⟨⟨⟨Z287,Z5492,Z287,Z287⟩,⟨Z1408,(R (R Z6276 u11 11) u75 75),Z1408,Z1408⟩,⟨(R u48 Z2253 48),(R Z6908 u10 10),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7347 u11 11) u25 25) u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z716,Z5690,Z716,Z716⟩,⟨(R u96 Z1600 96),Z6480,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2465 48),Z7025,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3566,(R Z7456 u13 13),Z3566,Z3566⟩⟩,⟨⟨Z1024,Z5823,Z1024,Z1024⟩,⟨Z1852,Z6728,Z1852,Z1852⟩,⟨Z2796,(R (R (R Z7176 u10 10) u11 11) u75 75),Z2796,Z2796⟩,⟨Z3820,Z7562,Z3820,Z3820⟩⟩,⟨⟨Z1175,(R Z6036 u10 10),Z1175,Z1175⟩,⟨Z2010,Z6806,Z2010,Z2010⟩,⟨Z3044,(R Z7264 u10 10),Z3044,Z3044⟩,⟨Z5308,(R Z7708 u25 25),Z5308,Z5308⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5540,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),(R Z6336 u13 13),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u41 Z2312 41),(R (R Z6926 u11 11) u75 75),(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3337,(R (R Z7365 u11 11) u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5740,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z6536,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7056 u11 11) u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3635,Z7493,Z3635,Z3635⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5847,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6749 u10 10) u13 13),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2841,(R (R Z7198 u10 10) u13 13),Z2841,Z2841⟩,⟨Z3857,Z7591,Z3857,Z3857⟩⟩,⟨⟨Z1198,Z6092,Z1198,Z1198⟩,⟨(R u48 Z2039 48),Z6828,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3105,(R (R (R Z7294 u11 11) u13 13) u75 75),Z3105,Z3105⟩,⟨Z5369,Z7746,Z5369,Z5369⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5409,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u121 Z1284 121),(R (R Z6173 u10 10) u13 13),(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2136,Z6853,Z2136,Z2136⟩,⟨Z3166,(R (R Z7316 u11 11) u75 75),Z3166,Z3166⟩⟩,⟨⟨(R u66 Z499 66),Z5578,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1515,Z6392,Z1515,Z1515⟩,⟨(R u112 Z2376 112),Z6958,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R (R Z7394 u11 11) u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5772,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6628,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2692 49),Z7114,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3684,(R Z7520 u25 25),Z3684,Z3684⟩⟩,⟨⟨Z1126,Z5869,Z1126,Z1126⟩,⟨Z1951,(R (R Z6770 u11 11) u75 75),Z1951,Z1951⟩,⟨(R u121 (R u113 Z2934 113) 121),(R Z7226 u10 10),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,⟨Z4809,Z7656,Z4809,Z4809⟩⟩⟩,⟨⟨⟨Z187,Z5463,Z187,Z187⟩,⟨Z1354,(R (R (R Z6236 u11 11) u13 13) u75 75),Z1354,Z1354⟩,⟨(R u41 Z2200 41),Z6889,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3225,(R (R Z7333 u11 11) u75 75),Z3225,Z3225⟩⟩,⟨⟨Z660,Z5643,Z660,Z660⟩,⟨(R u96 Z1559 96),Z6435,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),Z6995,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3506,(R Z7433 u13 13),Z3506,Z3506⟩⟩,⟨⟨Z1004,Z5797,Z1004,Z1004⟩,⟨Z1826,Z6713,Z1826,Z1826⟩,⟨Z2776,Z7161,Z2776,Z2776⟩,⟨Z3769,Z7540,Z3769,Z3769⟩⟩,⟨⟨Z1149,Z5984,Z1149,Z1149⟩,⟨Z1988,(R Z6790 u13 13),Z1988,Z1988⟩,⟨Z3006,(R (R Z7247 u10 10) u25 25),Z3006,Z3006⟩,⟨Z5056,(R Z7694 u25 25),Z5056,Z5056⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5502,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u32 Z1418 32),(R (R Z6285 u11 11) u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2269 112),(R Z6913 u10 10),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7351 u11 11) u25 25) u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z724,Z5702,Z724,Z724⟩,⟨(R u96 Z1604 96),(R Z6496 u25 25),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),Z7036,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3593,(R Z7479 u13 13),Z3593,Z3593⟩⟩,⟨⟨Z1036,Z5827,Z1036,Z1036⟩,⟨Z1860,(R (R Z6732 u11 11) u75 75),Z1860,Z1860⟩,⟨(R Z2809 u51 51),(R (R (R Z7180 u10 10) u11 11) u75 75),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3826,Z7566,Z3826,Z3826⟩⟩,⟨⟨Z1181,Z6052,Z1181,Z1181⟩,⟨Z2017,Z6813,Z2017,Z2017⟩,⟨Z3061,(R Z7271 u10 10),Z3061,Z3061⟩,⟨Z5331,(R Z7719 u25 25),Z5331,Z5331⟩⟩⟩,⟨⟨⟨Z353,Z5548,Z353,Z353⟩,⟨Z1475,(R Z6347 u13 13),Z1475,Z1475⟩,⟨Z2336,(R (R Z6930 u11 11) u75 75),Z2336,Z2336⟩,⟨Z3357,(R (R Z7369 u11 11) u75 75),Z3357,Z3357⟩⟩,⟨⟨Z883,Z5744,Z883,Z883⟩,⟨(R u96 Z1656 96),Z6556,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R (R Z7060 u11 11) u75 75),Z2647,Z2647⟩,⟨Z3644,Z7500,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5851,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1899,(R (R Z6753 u10 10) u25 25),Z1899,Z1899⟩,⟨Z2864,(R Z7202 u10 10),Z2864,Z2864⟩,⟨Z3862,(R Z7633 u25 25),Z3862,Z3862⟩⟩,⟨⟨(R u32 Z1206 32),(R (R Z6105 u11 11) u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),(R Z6833 u25 25),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3114,(R (R (R Z7298 u11 11) u13 13) u75 75),Z3114,Z3114⟩,⟨Z5373,Z7765,Z5373,Z5373⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z5414,Z141,Z141⟩,⟨Z1307,(R Z6188 u10 10),Z1307,Z1307⟩,⟨(R Z2162 u10 10),Z6859,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3181,(R (R Z7320 u11 11) u75 75),Z3181,Z3181⟩⟩,⟨⟨Z504,Z5584,Z504,Z504⟩,⟨(R u32 Z1530 32),Z6402,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2386 112),Z6972,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,(R Z7398 u13 13),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5776,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6668,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2699 49),(R Z7118 u25 25),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3706,Z7525,Z3706,Z3706⟩⟩,⟨⟨Z1130,Z5874,Z1130,Z1130⟩,⟨Z1956,(R (R Z6775 u11 11) u75 75),Z1956,Z1956⟩,⟨Z2958,(R Z7230 u10 10),Z2958,Z2958⟩,⟨Z4875,Z7666,Z4875,Z4875⟩⟩⟩,⟨⟨⟨Z263,Z5477,Z263,Z263⟩,⟨Z1360,(R (R Z6248 u11 11) u75 75),Z1360,Z1360⟩,⟨(R Z2236 u105 105),Z6897,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3235,(R (R Z7338 u11 11) u75 75),Z3235,Z3235⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5651,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z6448,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),Z7000,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3519,(R (R Z7439 u13 13) u25 25),Z3519,Z3519⟩⟩,⟨⟨Z1015,Z5805,Z1015,Z1015⟩,⟨Z1840,Z6717,Z1840,Z1840⟩,⟨(R (R Z2783 u114 114) u117 117),Z7166,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3793,Z7544,Z3793,Z3793⟩⟩,⟨⟨Z1159,Z6000,Z1159,Z1159⟩,⟨Z1993,(R Z6795 u25 25),Z1993,Z1993⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7254 u10 10),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z5176,(R Z7699 u25 25),Z5176,Z5176⟩⟩⟩,⟨⟨⟨Z308,Z5507,Z308,Z308⟩,⟨(R u32 Z1431 32),(R Z6296 u13 13),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z6917 u11 11) u13 13) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,(R (R Z7356 u11 11) u75 75),Z3318,Z3318⟩⟩,⟨⟨Z765,Z5713,Z765,Z765⟩,⟨(R u96 Z1608 96),(R Z6509 u25 25),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2478 112),(R Z7045 u10 10),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3615,(R Z7484 u13 13),Z3615,Z3615⟩⟩,⟨⟨Z1040,Z5836,Z1040,Z1040⟩,⟨Z1867,Z6739,Z1867,Z1867⟩,⟨Z2823,(R (R (R Z7185 u10 10) u11 11) u75 75),Z2823,Z2823⟩,⟨Z3830,(R Z7578 u25 25),Z3830,Z3830⟩⟩,⟨⟨Z1188,(R Z6060 u25 25),Z1188,Z1188⟩,⟨Z2022,Z6819,Z2022,Z2022⟩,⟨Z3077,(R Z7283 u10 10),Z3077,Z3077⟩,⟨Z5338,(R Z7726 u25 25),Z5338,Z5338⟩⟩⟩,⟨⟨⟨Z379,Z5557,Z379,Z379⟩,⟨Z1497,(R Z6357 u25 25),Z1497,Z1497⟩,⟨(R Z2343 u105 105),(R Z6936 u13 13),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3378,(R (R Z7374 u11 11) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5751,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z6572,Z1723,Z1723⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7065 u11 11) u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3651,Z7504,Z3651,Z3651⟩⟩,⟨⟨Z1096,Z5855,Z1096,Z1096⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6758 u10 10),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2870,(R Z7207 u10 10),Z2870,Z2870⟩,⟨Z3868,(R Z7638 u25 25),Z3868,Z3868⟩⟩,⟨⟨(R u32 Z1221 32),Z6130,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z6837 u25 25),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3126 u57 57),(R (R (R Z7303 u11 11) u13 13) u75 75),(R Z3126 u57 57),(R Z3126 u57 57)⟩,⟨Z5378,Z7786,Z5378,Z5378⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z5422,Z161,Z161⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z6212 u10 10),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2183 u105 105),Z6874,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3192,(R (R Z7324 u11 11) u75 75),Z3192,Z3192⟩⟩,⟨⟨(R Z590 u11 11),Z5608,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1534 32),(R Z6408 u25 25),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2390 112),(R Z6983 u25 25),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,(R Z7408 u13 13),Z3489,Z3489⟩⟩,⟨⟨Z991,Z5780,Z991,Z991⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6684,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2748,(R Z7125 u25 25),Z2748,Z2748⟩,⟨Z3758,Z7529,Z3758,Z3758⟩⟩,⟨⟨Z1140,Z5930,Z1140,Z1140⟩,⟨Z1967,(R Z6779 u13 13),Z1967,Z1967⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7237 u10 10),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z4903,Z7684,Z4903,Z4903⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5482,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1395,(R (R Z6260 u11 11) u75 75),Z1395,Z1395⟩,⟨(R Z2240 u75 75),(R (R Z6902 u10 10) u13 13),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3260,(R (R Z7342 u11 11) u75 75),Z3260,Z3260⟩⟩,⟨⟨(R Z697 u10 10),Z5671,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1579 32),Z6460,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),Z7008,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3533,(R Z7449 u13 13),Z3533,Z3533⟩⟩,⟨⟨Z1019,Z5813,Z1019,Z1019⟩,⟨Z1847,Z6723,Z1847,Z1847⟩,⟨Z2789,Z7172,Z2789,Z2789⟩,⟨Z3810,Z7557,Z3810,Z3810⟩⟩,⟨⟨Z1163,Z6020,Z1163,Z1163⟩,⟨Z2004,Z6801,Z2004,Z2004⟩,⟨(R u121 Z3028 121),(R Z7260 u10 10),(R u121 Z3028 121),(R u121 Z3028 121)⟩,⟨Z5191,(R Z7703 u25 25),Z5191,Z5191⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5519,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),(R (R Z6308 u13 13) u25 25),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,(R (R (R Z6921 u11 11) u25 25) u75 75),Z2295,Z2295⟩,⟨Z3328,(R (R Z7360 u11 11) u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5723,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),(R Z6520 u25 25),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R Z7052 u10 10),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3619,(R Z7488 u13 13),Z3619,Z3619⟩⟩,⟨⟨Z1046,Z5841,Z1046,Z1046⟩,⟨Z1871,Z6745,Z1871,Z1871⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7191 u10 10) u13 13) u25 25),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3847,(R Z7583 u25 25),Z3847,Z3847⟩⟩,⟨⟨Z1193,Z6068,Z1193,Z1193⟩,⟨Z2028,Z6824,Z2028,Z2028⟩,⟨Z3092,(R Z7290 u10 10),Z3092,Z3092⟩,⟨Z5360,(R Z7731 u25 25),Z5360,Z5360⟩⟩⟩,⟨⟨⟨Z400,Z5564,Z400,Z400⟩,⟨Z1503,Z6368,Z1503,Z1503⟩,⟨(R u48 Z2350 48),(R Z6944 u13 13),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R (R Z7386 u11 11) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u66 Z923 66),Z5759,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6592,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7081 u13 13),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3661,Z7510,Z3661,Z3661⟩⟩,⟨⟨Z1102,Z5859,Z1102,Z1102⟩,⟨Z1931,(R Z6762 u10 10),Z1931,Z1931⟩,⟨Z2888,(R Z7213 u10 10),Z2888,Z2888⟩,⟨Z3874,(R Z7642 u25 25),Z3874,Z3874⟩⟩,⟨⟨(R u96 Z1236 96),Z6148,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z6842,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3134,(R (R Z7307 u11 11) u75 75),Z3134,Z3134⟩,⟨Z5393,Z7806,Z5393,Z5393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29279 ok29279)
