import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34977 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3350935) (lf 9224480056511715786868) (lf 1138823)) (node (lf 101716168335525) (lf 8855364983772758523934) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 765688907970199564) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 9076545766473557393434) (lf 14967070927) (lf 14967070927))) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 8043699252721969889338) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 891790797048430606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 7305676356389798494246) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136316053) (lf 9297933711458680799248) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 1044923634571608090) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965201) (lf 8560090972305744085012) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 1062942977796227114) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 6641602571436743295004) (lf 121506572181645) (lf 121506572181645)) (node (lf 7010609527555859234970) (lf 747672310437429256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885015) (lf 1071950177184858134) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 1126007667170099268) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432583) (lf 3408201) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034123400) (lf 7379481348182792060968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117661167575174) (lf 8781541968785162420236) (lf 117661167575174) (lf 117661167575174)) (node (lf 1827033) (lf 9076680874462378754074) (lf 1827033) (lf 1827033))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 88519813021704) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 9076842997451894620174) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991730552880) (lf 8560172046994641551398) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253401) (lf 9298140877041540218896) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 93469293559850) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 9076861015148939018260) (lf 1744981) (lf 1744981)) (node (lf 68727731871803) (lf 9076680887656518287410) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 105014032031887) (lf 9297996768450533867548) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091067) (lf 9076689871766028861448) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 107757643005974) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 1126008766681727046) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11476770955) (lf 3277139) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 8043591158634331406380) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 8559955861018387841038) (lf 128106595147913) (lf 128106595147913)) (node (lf 909351) (lf 9224480007033692536858) (lf 909351) (lf 909351))) (node (node (lf 82209907429036952849072140) (lf 6420169578360718196752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702673) (lf 88520216166414) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 1098959680723664916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056371) (lf 1098969576328806438) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 9297870665461944008728) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1044946175029739594) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716052) (lf 1125984577425457174) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727732019293) (lf 9224281861844227407922) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1351717) (lf 7600833264370896437278) (lf 1351717) (lf 1351717)) (node (lf 1564859) (lf 666609716167868428) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029609626) (lf 1044946171204288534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 1062960569982271562) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1207006484530069517) (lf 3539297) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 103915460010125) (lf 8043699245025388494892) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813212455051) (lf 693632413443768334) (lf 113813212455051) (lf 113813212455051)) (node (lf 132506789159081) (lf 882795692421578788) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 679957) (lf 8855148803294062952464) (lf 679957) (lf 679957)) (node (lf 1482805) (lf 107762944606230) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 7305658332095684329492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664330421) (lf 9224173771055123808298) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952629915) (lf 9150539907251877609496) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67623924883483) (lf 6567707497755597504520) (lf 67623924883483) (lf 67623924883483)) (node (lf 135254830153943) (lf 891803990382395414) (lf 135254830153943) (lf 135254830153943)) (node (lf 16846282943) (lf 9076870038840868192306) (lf 16846282943) (lf 16846282943))) (node (node (lf 96218610196615) (lf 8043600158137004769310) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564857) (lf 1107962482066112524) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 1071986461069115414) (lf 16980353243) (lf 16980353243)) (node (lf 3506473) (lf 1099008059235991634) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 9298113863140357341214) (lf 128104984289447) (lf 128104984289447)) (node (lf 14228717765) (lf 801717704989229068) (lf 14228717765) (lf 14228717765)) (node (lf 1827031) (lf 7305676349792728727578) (lf 1827031) (lf 1827031))) (node (node (lf 1216014782356914191) (lf 3424633) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 131403519221931) (lf 8043735281518988918842) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323595) (lf 9076689875064563744782) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554371571884) (lf 8781415882289246978086) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 954862087519273109) (lf 7896026197850478526480) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9002839869819446395028) (lf 1107974029354909722) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448465) (lf 9076599806370551054356) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 1125993373518938154) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 8043555121041219354652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224218816401005428890) (lf 7305712368694143107080) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 882803388063301654) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 9076897070334237114436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3539273) (lf 110511187370119) (lf 110511187370119)) (node (lf 163830319906859) (lf 6641611587432091074604) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535120437257) (lf 1044912086343893004) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810641) (lf 8560181047596826542106) (lf 1810641) (lf 1810641))) (node (node (lf 7600770206283894702214) (lf 3539325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 1071945231127920648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 693635708220522516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107185) (lf 7453376409769309945894) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054144109948558278664) (lf 6715317487938654404632) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825655849) (lf 909824989921361970) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 747682203089190934) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072827) (lf 8560181060790966075442) (lf 2072827) (lf 2072827))) (node (node (lf 999903581619609754) (lf 8043699236229295472668) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12684992669) (lf 1044909887320637448) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 1098986069003108374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522833) (lf 9076843028238220197958) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 7379535393577343860780) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 801718802353143822) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 7822122127965194256400) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686381) (lf 693635715132768276) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 6567734525950431543316) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867061) (lf 8781695105466144456742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959660571) (lf 6641602569237720039448) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 134151224066130) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 891802890870751254) (lf 1761367) (lf 1761367)) (node (lf 139105067245757) (lf 1098976173398573106) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99517413531813) (lf 7379481342685233922078) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 738667307118805004) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 1107996566926999574) (lf 6241869909) (lf 6241869909)) (node (lf 3473695) (lf 1126010965704982602) (lf 3473695) (lf 3473695)))) (node (node (node (lf 95118293049483) (lf 3342701) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 9298122878036193493036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981897982156300426) (lf 747675608972312590) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131957033337000) (lf 8707755005684329529380) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 417819) (lf 7600815242275805528080) (lf 417819) (lf 417819)) (node (lf 93091568025198314593337364) (lf 134151224066070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125265038) (lf 9076545763175022510100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 8781532978078582079530) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 6346391615862070296604) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 765686706262425608) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401685) (lf 1062940778772611094) (lf 5973401685) (lf 5973401685)) (node (lf 16040845503) (lf 9224480020227832070194) (lf 16040845503) (lf 16040845503))) (node (node (lf 95668787273862) (lf 7896044219945569435678) (lf 95668787273862) (lf 95668787273862)) (node (lf 1548465) (lf 7305649320498383061004) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1126030756914511894) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 1108016358136594514) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 891803995215036551) (lf 3178821) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 97318121808009) (lf 9298140884738121613342) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 9002812825677532119052) (lf 5302198343) (lf 5302198343)) (node (lf 1826975) (lf 7453286331179692605466) (lf 1826975) (lf 1826975))) (node (node (lf 96216999387275) (lf 3539321) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904807) (lf 9298140900131284402234) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 9076707889463073259534) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 801731998640390182) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 9297996761853464100880) (lf 3691192343) (lf 3691192343)) (node (lf 30239992635415) (lf 801731996492808225) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 891794095583313940) (lf 16174948553) (lf 16174948553)) (node (lf 136905775456441) (lf 9224480015829785559082) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696870935) (lf 7600842270470639566876) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094124061) (lf 8781451894593591590920) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 1044932977064558614) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178765) (lf 9002920943954426413126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261243017) (lf 3260747) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654346) (lf 8043564137036567134252) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99135754527527676485861384) (lf 1107962482066604044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 909811792627712026) (lf 1712289) (lf 1712289))) (node (node (lf 7600842271574514024582) (lf 6346364587667236257808) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719377) (lf 765700456734605324) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 801722100888027156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919390896) (lf 8781541983078813581350) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 101715094446217) (lf 7895909108658213191704) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 107762944720964) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 891797393312530454) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 9076689894855773044786) (lf 2056411) (lf 2056411))) (node (node (lf 270367) (lf 8855419025868775440412) (lf 270367) (lf 270367)) (node (lf 4228341807) (lf 1125974681821265928) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139035) (lf 108857154650134) (lf 138003542139035) (lf 138003542139035)) (node (lf 3473689) (lf 9076861042636729712710) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 8855274919476792344620) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 78070828679182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032745) (lf 765702102109732900) (lf 8121032745) (lf 8121032745))) (node (node (lf 6493974569610265067656) (lf 6420178585559972954128) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466419) (lf 88520618819604) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 9076491719979493965844) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 7305712387385840779306) (lf 16980582645) (lf 16980582645))) (node (node (lf 6107160603) (lf 8043555118842196099096) (lf 6107160603) (lf 6107160603)) (node (lf 67624059232283) (lf 6567671468958578475016) (lf 67624059232283) (lf 67624059232283)) (node (lf 47834326425623) (lf 1062939679260966934) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664395965) (lf 8781695112063214223410) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12080971941) (lf 9150368773764572102686) (lf 12080971941) (lf 12080971941)) (node (lf 516153) (lf 882782497342144524) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 130849266352150) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 9076870052035007725642) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 8043618181331607306286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 7231925395697705566222) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1062939679261343780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946361877) (lf 6862963493724590800912) (lf 1946361877) (lf 1946361877)) (node (lf 103915996995733) (lf 765700457674129434) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465225) (lf 7453250299084138692628) (lf 5436465225) (lf 5436465225)) (node (lf 16712130775) (lf 8560181056392919564330) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 7526983236581629083676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911276715) (lf 74772293795848) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 1125991174495322134) (lf 5973385289) (lf 5973385289)) (node (lf 135255903944894) (lf 9224263857341322543172) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 22542605918217) (lf 9297996769550045495326) (lf 22542605918217) (lf 22542605918217)) (node (lf 1450145) (lf 7305658327697637818380) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 738675006787321882) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8781713156148537688168) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 6641602578033813061672) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211393167559) (lf 9076680866765797359628) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 8781451904489196240922) (lf 761937) (lf 761937))) (node (node (lf 113809185431687) (lf 3277179) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746027) (lf 88520082333708) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323589) (lf 1098956382189273102) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 9076599816266155704358) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 8855355968876922372112) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 91270270304294) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 1071938082557280276) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 8560172053591711318066) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 52231030431771) (lf 7600896313666168111132) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107741) (lf 9076680864566774104072) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 1107983372787269654) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 1062958370959016006) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900812294652502150) (lf 3490125) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102266259726474) (lf 7527082324569524437036) (lf 102266259726474) (lf 102266259726474)) (node (lf 110514274869385) (lf 9076870017950147264524) (lf 110514274869385) (lf 110514274869385)) (node (lf 860231) (lf 1107970178647998490) (lf 860231) (lf 860231))) (node (node (lf 44531361898509) (lf 7822104113566684741648) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703081) (lf 88520215674894) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534031) (lf 81369363562516) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056437) (lf 9224281855247157641254) (lf 2056437) (lf 2056437))) (node (node (lf 972865490711117960) (lf 7526983234382605828120) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12416639157) (lf 108860308865094) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206549) (lf 1062934181702746134) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 8707773027779420438578) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 6420241643651337650206) (lf 1319071) (lf 1319071)) (node (lf 4228243487) (lf 639588118403596300) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 1098987168514752534) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 9224444002425929318470) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 8855337969871575646252) (lf 130303739125901) (lf 130303739125901)) (node (lf 181424653697099) (lf 1107963581577740302) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129453998121) (lf 7305712384087305895972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674638256168252833928) (lf 7526983229984559317008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282405043) (lf 93469293232150) (lf 12282405043) (lf 12282405043)) (node (lf 131406606491847) (lf 8560027921910960783380) (lf 131406606491847) (lf 131406606491847)) (node (lf 16443416757) (lf 8707664936990316838954) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407194820747) (lf 7527091320773662916632) (lf 120407194820747) (lf 120407194820747)) (node (lf 67624193450011) (lf 639585919380340744) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215052822) (lf 1125990074983677974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1139548160517701820) (lf 8781713126461723738162) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3691323431) (lf 8043591150937750011934) (lf 3691323431) (lf 3691323431)) (node (lf 1056825) (lf 1044912086343401484) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 1071984262045827094) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 1071984262045827154) (lf 3326245) (lf 3326245)))) (node (node (node (lf 918828892453707914) (lf 3178869) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 25841409253391) (lf 9298113875234985246772) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 8781451897892126474254) (lf 51132458688525) (lf 51132458688525)) (node (lf 1639378441399271468) (lf 1125990074984054820) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46731190542357) (lf 7895981161854204739600) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 891797397272313882) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965261) (lf 9076563777573532024852) (lf 7583965261) (lf 7583965261)) (node (lf 136905775308983) (lf 9224263843047671382058) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121506572230805) (lf 8043492070646436053020) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001528610971) (lf 693629114908885000) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 909820588183601174) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 1062957271447388228) (lf 3187075) (lf 3187075))) (node (node (lf 57727112224777) (lf 7896125284738862252062) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459212463857270853) (lf 8781397853597086302220) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054863) (lf 7453232287984164061210) (lf 6376054863) (lf 6376054863)) (node (lf 3522869) (lf 9224480049914646020200) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 1130630) (lf 3375425) (lf 1130630) (lf 1130630)) (node (lf 92919941079177) (lf 9150512888952648220702) (lf 92919941079177) (lf 92919941079177)) (node (lf 116561924391109) (lf 7231925394598193938444) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827035) (lf 9224119719063502241818) (lf 1827035) (lf 1827035))) (node (node (lf 43433863553039) (lf 3277175) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 7896134307331279798330) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 8560181040999756775438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554573168844) (lf 765703201621360678) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 117110136348821) (lf 7379481334988652527632) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 1062938033081122842) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027448525) (lf 8707664924895688933396) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 1071950177185185834) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730837) (lf 6862963500321660567580) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029098) (lf 9076545756577952743432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384921) (lf 1098971775351734294) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 9076843027138708570180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034107016) (lf 9297942731852075089960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117661570228358) (lf 9076689873965052117004) (lf 117661570228358) (lf 117661570228358)) (node (lf 1827025) (lf 9224254827052323602458) (lf 1827025) (lf 1827025))) (node (node (lf 113810124955783) (lf 3441021) (lf 113810124955783) (lf 113810124955783)) (node (lf 131404458745999) (lf 725164211529007112) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 9076870019049658892302) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279994892218925104) (lf 8707745999584586399782) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13745439023113) (lf 9298275985030361579536) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974287311026) (lf 1062942981353209898) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 64327135158341) (lf 9076897043945958047764) (lf 64327135158341) (lf 64327135158341)) (node (lf 207816020156506) (lf 9224254840246463135794) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 122606218076303) (lf 7527172387765978988572) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058221) (lf 9224263824355973709832) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 1044942872669356054) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375377) (lf 8707908146763358076998) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624254603) (lf 3293523) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 8855247897879028072492) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 9076464695083194810382) (lf 128107132035269) (lf 128107132035269)) (node (lf 974919) (lf 6272640672762163413028) (lf 974919) (lf 974919))) (node (node (lf 82209907429036952849072136) (lf 6862891436130552741904) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686383) (lf 1062938032275816462) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 1107966880112623636) (lf 114912858300615) (lf 114912858300615)) (node (lf 137455464251570) (lf 1107976775717765158) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 2080612379) (lf 6420223625954293252120) (lf 2080612379) (lf 2080612379)) (node (lf 12416622745) (lf 1062960573539254346) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070629994644) (lf 747687700647411734) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 114852675792889672658288700) (lf 1044932977064820786) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 160531650773029) (lf 8043555122140730982430) (lf 160531650773029) (lf 160531650773029)) (node (lf 12819292335) (lf 9002677717688710758412) (lf 12819292335) (lf 12819292335)) (node (lf 1126020867820175514) (lf 1062960569982205974) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3359007) (lf 1071967769371230282) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530167821) (lf 3178861) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 130304812884133) (lf 9298077842039919706156) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410282221707) (lf 9224065669270903930894) (lf 120410282221707) (lf 120410282221707)) (node (lf 136904835670185) (lf 8781532974780047196196) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 221207) (lf 9150296708473952649232) (lf 221207) (lf 221207)) (node (lf 64324987412517) (lf 108862456250390) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 747678907507195924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982617780) (lf 7305793452179133595690) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 981886983818403978) (lf 9298113859841822457880) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 94905178124558541550665754) (lf 666607517144612872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135254427492550) (lf 909818389160312854) (lf 135254427492550) (lf 135254427492550)) (node (lf 16577847519) (lf 9224443991430813040690) (lf 16577847519) (lf 16577847519))) (node (node (lf 100617059360903) (lf 8855256897381701435422) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564849) (lf 1125976880844029964) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 1108015258624950294) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 1108015258624950354) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 8043744273325080887326) (lf 101716168335497) (lf 101716168335497)) (node (lf 14228750533) (lf 8560090967907697573900) (lf 14228750533) (lf 14228750533)) (node (lf 14967038111) (lf 765696604551594010) (lf 14967038111) (lf 14967038111))) (node (node (lf 1216014783430656015) (lf 3449251) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 97318524477583) (lf 8043744288718243676218) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 9224263827654508593166) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 9076563787469136674854) (lf 1957999) (lf 1957999))) (node (node (lf 116560313385109) (lf 9297978747454954586128) (lf 116560313385109) (lf 116560313385109)) (node (lf 9002857884217955877012) (lf 1125988427864424474) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 9224173758960495902740) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955257345633878072) (lf 8781695107665167712298) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615890572) (lf 6715398554930970476572) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 801715505965973512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 891810587452260374) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 9224480030123436720196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 92919001391241) (lf 92919001391241)) (node (lf 163831125213227) (lf 6862972516317008347180) (lf 163831125213227) (lf 163831125213227)) (node (lf 57729259970569) (lf 1062926485121810444) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 8781541976481743814682) (lf 1810593) (lf 1810593))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 666609719321985036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 738671705165316116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192074449) (lf 891803991187963942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84628054252200188107210772) (lf 6862891440528599253016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655833) (lf 97862038208545) (lf 3825655833) (lf 3825655833)) (node (lf 102762089264516544363790356) (lf 765696601867108374) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599003) (lf 8707755013380910923826) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104910) (lf 7896134290838605381660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091053) (lf 1062924286098554888) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 1107993268392067094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375385) (lf 9224416980828165046342) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 882783596853772302) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121098345) (lf 9076545771971115532324) (lf 8121098345) (lf 8121098345))) (node (node (lf 114908697059469) (lf 8043483056850111528976) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879653521) (lf 738678859507204116) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 7231817312605183361044) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329169461) (lf 9076843010646034153510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107144219) (lf 6862963498122637312024) (lf 6107144219) (lf 6107144219)) (node (lf 16711622809) (lf 137449758998610) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470535) (lf 909817289648668694) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067180221) (lf 1107983372787531826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 98967590600869) (lf 7600842271570151194654) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564847) (lf 747674506507763724) (lf 1564847) (lf 1564847)) (node (lf 6241869901) (lf 1126010965704917014) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 8781695125257353756746) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112710479093899) (lf 3285391) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709976289488486564) (lf 8855419034664868462636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113263389532298) (lf 8560036925811680657422) (lf 113263389532298) (lf 113263389532298)) (node (lf 136355079848104) (lf 9076689887159191650340) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 679963) (lf 6420241635954756255760) (lf 679963) (lf 679963)) (node (lf 101716973740197) (lf 135247849332758) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092016033906830) (lf 9224119715764967358484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440148023) (lf 9002893906963499352106) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 6420178592157042720796) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 801715503818260488) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401673) (lf 1071947978161569814) (lf 5973401673) (lf 5973401673)) (node (lf 137455464202462) (lf 891820483862380612) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 100066833784966) (lf 8043618172535514284062) (lf 100066833784966) (lf 100066833784966)) (node (lf 1548449) (lf 738667310205927436) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1108019656671526934) (lf 16980353229) (lf 16980353229)) (node (lf 3260715) (lf 1126030756914511954) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 9150666011339979096094) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839069255) (lf 9076599801972504543244) (lf 5839069255) (lf 5839069255)) (node (lf 778333) (lf 801725401570623514) (lf 778333) (lf 778333))) (node (node (lf 113809185431691) (lf 3187075) (lf 113809185431691) (lf 113809185431691)) (node (lf 96218744414351) (lf 9298113886230101524552) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629963) (lf 1044913185855520782) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507191861423) (lf 8560090982201348735014) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5838675991) (lf 7527172381168909221904) (lf 5838675991) (lf 5838675991)) (node (lf 65424633258023) (lf 801732001794506790) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027399313) (lf 9076689878363098628116) (lf 14027399313) (lf 14027399313)) (node (lf 136905641238745) (lf 7305793456577180106802) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52228882915351) (lf 8043564128240474112028) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107771) (lf 9002812823478508863496) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1062947375842476054) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 9076707920249398837318) (lf 3195149) (lf 3195149)))) (node (node (node (lf 756688309946753158) (lf 3293515) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 102266259734699) (lf 6715425585324827770924) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912455614661) (lf 1125976880844521484) (lf 114912455614661) (lf 114912455614661)) (node (lf 999920078052524192) (lf 1044919782925287450) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 1187857) (lf 6420151563962208682000) (lf 1187857) (lf 1187857)) (node (lf 7583703087) (lf 882782501436162060) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 882786895388655636) (lf 1695823) (lf 1695823)) (node (lf 1085498367650955440) (lf 9076689888258703278118) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 119307280490633) (lf 8043483061248158040088) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 909835987185123398) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771093) (lf 909811792090447894) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 9224263847445717893170) (lf 2056379) (lf 2056379))) (node (node (lf 270365) (lf 9150566931048665137180) (lf 270365) (lf 270365)) (node (lf 4228341791) (lf 9076842994153359736840) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 1044943972181000214) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490073) (lf 9224434995226674561094) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1044913185855029262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 8560054952304818077732) (lf 7047028777) (lf 7047028777))) (node (node (lf 7674566190327676371080) (lf 6641539514444890226704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3691421747) (lf 88521021014038) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491851) (lf 6272631656766815633428) (lf 131406606491851) (lf 131406606491851)) (node (lf 16712114357) (lf 7453286339975785627690) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738740763) (lf 7379481339386699038744) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624193450035) (lf 630578720125583368) (lf 67624193450035) (lf 67624193450035)) (node (lf 65426781003799) (lf 1071946878649925654) (lf 65426781003799) (lf 65426781003799)) (node (lf 1139548161054703836) (lf 9003056040948131495986) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12081004709) (lf 9297942726354516951070) (lf 12081004709) (lf 12081004709)) (node (lf 516145) (lf 891789696731103244) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 134148203888662) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 9076897073632771997770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 774704907479523466) (lf 3482023) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488437388) (lf 7600959373956556062766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162635) (lf 7305712371992677990414) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639378441600868428) (lf 1071946878650302500) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 5704491029) (lf 7379472327789397770256) (lf 5704491029) (lf 5704491029)) (node (lf 99517816152213) (lf 801729254693158938) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965263) (lf 765693306016710676) (lf 7583965263) (lf 7583965263)) (node (lf 16712130743) (lf 8707755008982864412714) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 7600770212876601507868) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911276699) (lf 1044909887320145928) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 801734195516096534) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 909834882371895364) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241189) (lf 7600959365160463040542) (lf 57727112241189) (lf 57727112241189)) (node (lf 855787295642878112) (lf 747674509460684812) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6376087639) (lf 6272640667264605274138) (lf 6376087639) (lf 6376087639)) (node (lf 3506477) (lf 9076870068527682142312) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 6862963506918730334248) (lf 128105521160329) (lf 128105521160329)) (node (lf 113812943986823) (lf 891789697536802828) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056857) (lf 9076599809669085937690) (lf 1056857) (lf 1056857))) (node (node (lf 96217938927759) (lf 3309947) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 10805583894) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 1107963581578231822) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 9224173768856100552742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 8043735258429244735504) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 1071947981584711718) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107603027) (lf 1107966880113115156) (lf 6107603027) (lf 6107603027)) (node (lf 1121531562716496056) (lf 8707746006181656166450) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 86441664234464075638292494) (lf 8043618171436002656284) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685107381) (lf 891787498513547272) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 1125997771565187094) (lf 67626341195859) (lf 67626341195859)) (node (lf 3162383) (lf 1071965570347974726) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900812294652559497) (lf 3359055) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1417261) (lf 7600869300864496861228) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 666610811652964366) (lf 128107132035271) (lf 128107132035271)) (node (lf 860199) (lf 8781695098869074690074) (lf 860199) (lf 860199))) (node (node (lf 44531361898505) (lf 7895891089861657165840) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703057) (lf 725164211931660302) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556239) (lf 1044916484389912596) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007219) (lf 1044926379995054118) (lf 2007219) (lf 2007219))) (node (node (lf 972878685320454292) (lf 7600770210677578252312) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12416639145) (lf 1071965573770756166) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 1071941381091704854) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084845) (lf 8781560004074392862770) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319069) (lf 6641602572536254922782) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 666609712141336588) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051466) (lf 1107994367903711254) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3440925) (lf 9076897071433748742214) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 9150485875051465343020) (lf 97318390243469) (lf 97318390243469)) (node (lf 181425459003467) (lf 1125977980355657742) (lf 181425459003467) (lf 181425459003467)) (node (lf 66527500509225) (lf 801730899128762404) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 188437) (lf 7600770206279531741200) (lf 188437) (lf 188437)) (node (lf 12550840499) (lf 97859890585622) (lf 12550840499) (lf 12550840499)) (node (lf 122609439662223) (lf 6272640663966070390804) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028053) (lf 8781451913285289263146) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073901723) (lf 8043618169236979400728) (lf 120409073901723) (lf 120409073901723)) (node (lf 32439015923739) (lf 8781289765007005958152) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415303) (lf 765703198936973334) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139544861982818492) (lf 9076861031641613434930) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 3691372583) (lf 8855247890182446678046) (lf 3691372583) (lf 3691372583)) (node (lf 1056817) (lf 1062926485121318924) (lf 1056817) (lf 1056817)) (node (lf 8389369885) (lf 1099005860212703254) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 1099005860212703314) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918828892453732493) (lf 3277173) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026049810471) (lf 9298140896832749518900) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 9076599803072016171022) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 8781695104366632828964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 8043555114444149587984) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 909815645750247450) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 7231925398996240449556) (lf 5436448785) (lf 5436448785)) (node (lf 2023639) (lf 909820588720734250) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 8855148809891132719132) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816351084699) (lf 6125057697579801018376) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901657) (lf 93463991631894) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 1071964470836346948) (lf 3252619) (lf 3252619))) (node (node (lf 89464347826477860678582280) (lf 8043699237328807100446) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178125984563269) (lf 9076545758776975998988) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054815) (lf 747682206042079258) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 9076897092324469669996) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 9298086841542593069086) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561924391109) (lf 7305712370893166362636) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070879) (lf 6567806586843004485658) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863667727) (lf 3375481) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 8043708259921224646714) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 8781541969884674048014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554573168812) (lf 8560054953404329705510) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 98966516727957) (lf 7527055287578597376016) (lf 98966516727957) (lf 98966516727957)) (node (lf 9002857885867424759972) (lf 1071945232335880218) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 8781451901190661357588) (lf 14027448521) (lf 14027448521)) (node (lf 66528440393833) (lf 1098971775352061994) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117288054694580748428) (lf 7379472334386467536924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 765686708946944008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 1107978974740693014) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 9003074065242245660740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3457353) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 8043618178033072422952) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9224263826554996965388) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 7453376403172240179226) (lf 1826977) (lf 1826977))) (node (node (lf 113811198828687) (lf 3473789) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 909815644542287880) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 9076897040647423164430) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192107241) (lf 8781532975879558823974) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346057) (lf 5829873772398985314328) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974287311014) (lf 882803394304573490) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 46734814781461) (lf 9224480003735157653524) (lf 46734814781461) (lf 46734814781461)) (node (lf 1702428837122097210) (lf 7453376416366379712562) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 855771900802187406) (lf 8043681221830785957916) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12685058205) (lf 909801897023062024) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 1062957271447273494) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457297) (lf 8781695123058330501190) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403045515) (lf 3342675) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 9150395803058917769260) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 693632409685639182) (lf 114912455598217) (lf 114912455598217)) (node (lf 974887) (lf 6567788577942053109796) (lf 974887) (lf 974887))) (node (node (lf 82209907429036952849055752) (lf 7379400270195359711248) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686313) (lf 88520618328084) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 1125981278890541076) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 1125991174495682598) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 7600815246673852039192) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 1071967772794011722) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653250196) (lf 801730896981164054) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672121417788) (lf 1062947375842738226) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 160532187643941) (lf 6641611579735509680158) (lf 160532187643941) (lf 160532187643941)) (node (lf 12819292319) (lf 9224038646573628030988) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967331803290) (lf 1071967769371164694) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408159) (lf 1098989367538106442) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95117487743115) (lf 3244397) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 8043708252224643252268) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416439435) (lf 738668409717555214) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880520) (lf 891802891676336164) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 417815) (lf 9297870661063897497616) (lf 417815) (lf 417815)) (node (lf 64325524299813) (lf 111061479538710) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781587041621250719886) (lf 8560036929110215540756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023543) (lf 7453367404769078444074) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952621706) (lf 9150548914451132366872) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94905178124558541550600218) (lf 9076464691784659927048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135254830145734) (lf 91264968343574) (lf 135254830145734) (lf 135254830145734)) (node (lf 16577847487) (lf 9076897060438632464434) (lf 16577847487) (lf 16577847487))) (node (node (lf 819750800968704134) (lf 9297978755151535980574) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1564833) (lf 693631313932140556) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 1099009158747635734) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 1126029657402867794) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 8855419026968287068190) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 8707664920497642422284) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 7231925402294775332890) (lf 1827023) (lf 1827023))) (node (node (lf 1216014783430770703) (lf 3473785) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403519221927) (lf 8855419042361449857082) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849541) (lf 909805195557945358) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 7231925408891845099558) (lf 7584210991) (lf 7584210991))) (node (node (lf 116560313417877) (lf 7896044212248988041232) (lf 116560313417877) (lf 116560313417877)) (node (lf 9002857885867424645268) (lf 909817295487451172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 882786896328556564) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554793) (lf 9076843012845057409066) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 6862972507520915324956) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8560090965708674318344) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 909824986230177814) (lf 14564270233) (lf 14564270233)) (node (lf 3293449) (lf 909835981883523142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110511187435657) (lf 3195211) (lf 110511187435657) (lf 110511187435657)) (node (lf 163831125229611) (lf 7527055302971760164908) (lf 163831125229611) (lf 163831125229611)) (node (lf 99135164195684672269221896) (lf 1071933684510769164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777873) (lf 9076689881661633511450) (lf 1777873) (lf 1777873))) (node (node (lf 7600842271574581174410) (lf 5756068777307456864272) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959233624260750) (lf 88520081457164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 747678904554274836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074417) (lf 8560181054193896308774) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84628054252200188107210760) (lf 7526974227183351070744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639543) (lf 97867340070962) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 801725399422943254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980599003) (lf 8781541989675883348018) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581619609742) (lf 8043708243428550230044) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 16980091037) (lf 1071931485487513608) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 1126007667169984534) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408153) (lf 8781713137456840015942) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624369291) (lf 3359067) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577771) (lf 7600896322462261133356) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 891790796242731022) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584161865) (lf 7231889378995314442276) (lf 7584161865) (lf 7584161865))) (node (node (lf 97316510998665) (lf 6198817656675055681552) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686377) (lf 765700457271476244) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 693635711978651668) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675405039931916340) (lf 9076870032243798425638) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50031738724379) (lf 7527046284777389129752) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1099008062255956076) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 90165456699414) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067049149) (lf 1125997771565449266) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 98967590600869) (lf 8043564129339985739806) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564831) (lf 765688905285681164) (lf 1564831) (lf 1564831)) (node (lf 8389369947) (lf 127550328815638) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 9076843030437243453514) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552835723) (lf 3375473) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 9150666019036560490540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119860459298954) (lf 9076545759876487626766) (lf 119860459298954) (lf 119860459298954)) (node (lf 1117024664621220008) (lf 909817290185850916) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 679987) (lf 6641602564839673528336) (lf 679987) (lf 679987)) (node (lf 101716973740181) (lf 738678859909857306) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 6567806583544469602324) (lf 1712209) (lf 1712209)) (node (lf 1684412239320891446) (lf 9224254835848416624682) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85835946946058649289785356) (lf 6641539521041959993372) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 882780298318888968) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901719) (lf 1098969576328445974) (lf 8120901719) (lf 8120901719)) (node (lf 137455464071358) (lf 8560181070686570725444) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 100067236438150) (lf 8855274911780210950174) (lf 100067236438150) (lf 100067236438150)) (node (lf 1515697) (lf 6272640659568023879692) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 1126035154961088534) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 1108019656671526994) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 9298239963929923944478) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839118407) (lf 9224173754562449391628) (lf 5839118407) (lf 5839118407)) (node (lf 1056863) (lf 8560090975604278968346) (lf 1056863) (lf 1056863))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971431) (lf 9298140910026889052236) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 1062927584633438222) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 8707664934791293583398) (lf 16040714415) (lf 16040714415))) (node (node (lf 30238650343447) (lf 7600959357463881646096) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 891803996489564198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948497) (lf 1044916484390404116) (lf 16174948497) (lf 16174948497)) (node (lf 136905641238713) (lf 7453367409167124955186) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 34636696870927) (lf 6862999529118679597084) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074909) (lf 9076599799773481287688) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 1071954575231434774) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 9224281872839343685702) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900803498022609030) (lf 3342667) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 95669055742090) (lf 6862999537914772619308) (lf 95669055742090) (lf 95669055742090)) (node (lf 119310502125765) (lf 8781695091172493295628) (lf 119310502125765) (lf 119310502125765)) (node (lf 909417) (lf 1062934181703204890) (lf 909417) (lf 909417))) (node (node (lf 9346855575561) (lf 7526956208386795044880) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288703017) (lf 88520081948684) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556295) (lf 891794094777614356) (lf 61028197556295) (lf 61028197556295)) (node (lf 1085497268139327664) (lf 909818389697478694) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 119309428007061) (lf 6420178589958019465240) (lf 119309428007061) (lf 119309428007061)) (node (lf 8120639529) (lf 108857154650145) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 84667898478614) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846119099) (lf 909824986767245362) (lf 16846119099) (lf 16846119099))) (node (node (lf 270361) (lf 9298140883638609985564) (lf 270361) (lf 270361)) (node (lf 4228309039) (lf 9224479997138087886856) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 1062958370958917654) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 9003083073541012045894) (lf 3522841) (lf 3522841)))) (node (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 7896107278036934131756) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 1071934784021905422) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 8781415881189735350308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674638256168252850316) (lf 6862900443329807499280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1378133375436881971) (lf 90170758299670) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439694991) (lf 7231862348601457147924) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980549845) (lf 801734197663645738) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107389979) (lf 7600842268271616311320) (lf 6107389979) (lf 6107389979)) (node (lf 34638576050203) (lf 9076428662987640897544) (lf 34638576050203) (lf 34638576050203)) (node (lf 65427317907527) (lf 1098968476816801814) (lf 65427317907527) (lf 65427317907527)) (node (lf 1139548161054703804) (lf 9076843017243103920178) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368103) (lf 6862999530218191224862) (lf 1368103) (lf 1368103)) (node (lf 1056831) (lf 909804095509020684) (lf 1056831) (lf 1056831)) (node (lf 6241820701) (lf 135247849734166) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 9224480033421971603530) (lf 3260709) (lf 3260709)))) (node (node (node (lf 918820095555379338) (lf 3506545) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 801718804500856846) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868396) (lf 1098968476817178660) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 5704687637) (lf 7527046280379342618640) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573461) (lf 882794047985975322) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465169) (lf 8560054943508725055508) (lf 5436465169) (lf 5436465169)) (node (lf 16712130775) (lf 8781541985277836836906) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 7822131141761518780444) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 1071931485487022088) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 882798990016725014) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 9076707919149887209540) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241161) (lf 8043681222930297585694) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 8560036924712169029644) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 6567788572444494970906) (lf 6376087631) (lf 6376087631)) (node (lf 3359023) (lf 9224444021117626990696) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1188989885655154697) (lf 3162439) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 6789194545579406164104) (lf 8043555127638289121320) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661570236615) (lf 8560181039900245147660) (lf 117661570236615) (lf 117661570236615)) (node (lf 106390194915959185433296928) (lf 9224173762259030786074) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124972175) (lf 3342715) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 88521021857818) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 1125977980356149262) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991999184976) (lf 7305793449980110340134) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838725143) (lf 9298113855443775946768) (lf 5838725143) (lf 5838725143)) (node (lf 135802505322663) (lf 882798996258062378) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107619411) (lf 9076843000750429503508) (lf 6107619411) (lf 6107619411)) (node (lf 1121530463204868280) (lf 8781532982476628590642) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86441664369572614550798358) (lf 8855274910680699322396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107373) (lf 8781541966586139164680) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 891820483057057814) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211535) (lf 1098987168514850886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597722763) (lf 3162451) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 7822230229749414133804) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 6567707501054132387854) (lf 114912455614601) (lf 114912455614601)) (node (lf 974959) (lf 9076843004048964386842) (lf 974959) (lf 974959))) (node (node (lf 26939175837705) (lf 9297843639466133225488) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702701) (lf 738678859104550926) (lf 11879702701) (lf 11879702701)) (node (lf 61028197523471) (lf 1062930883167830036) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056439) (lf 1062940778772971558) (lf 2056439) (lf 2056439))) (node (node (lf 972878685320454280) (lf 8043492068447412797464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416639129) (lf 1098987168514752545) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269854716100) (lf 1098962979258581014) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084829) (lf 9002920932959310135346) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319065) (lf 6862963501421172195358) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 6124985642184786214924) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 1126008766681628694) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473693) (lf 9224480031222948347974) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1206988891270283277) (lf 3490145) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 130304007577765) (lf 9298059827641410191404) (lf 130304007577765) (lf 130304007577765)) (node (lf 181425459019851) (lf 6272586617472006963214) (lf 181425459019851) (lf 181425459019851)) (node (lf 136905372803273) (lf 8560090981101837107236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 221205) (lf 7895918111459421437968) (lf 221205) (lf 221205)) (node (lf 12550856883) (lf 97867339808790) (lf 12550856883) (lf 12550856883)) (node (lf 131405532684431) (lf 6567788569145960087572) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028021) (lf 9002812842170206535722) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 837756402579759242) (lf 7896125281440327368728) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 67623924949035) (lf 9076437670186895654920) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804653068487) (lf 801731996492808214) (lf 135804653068487) (lf 135804653068487)) (node (lf 16846348527) (lf 9224434984231558283314) (lf 16846348527) (lf 16846348527))) (node (node (lf 1324087980348211239) (lf 9297969747952281223198) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 96718788214909369626001440) (lf 1071933684510277644) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 1108013059601661974) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 1108013059601662034) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 34637770743823) (lf 8043618185729653817398) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458639373) (lf 882783597793673230) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091565) (lf 9076843009546522525732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 8855211853688846254096) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 909811795781828634) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965257) (lf 7453286327881157722132) (lf 7583965257) (lf 7583965257)) (node (lf 2023607) (lf 9076707904856236048426) (lf 2023607) (lf 2023607))) (node (node (lf 121508719730843) (lf 9150296715071022415900) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260109979) (lf 738665111182671880) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384981) (lf 1044928579017981974) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1098986069003223108) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678565896) (lf 8855355976573503766558) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 178126521434181) (lf 6567806579146423091212) (lf 178126521434181) (lf 178126521434181)) (node (lf 6375989279) (lf 8560036932408750424090) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 9224480052113669275756) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 8043735266125826129950) (lf 97318121824393) (lf 97318121824393)) (node (lf 13691846853) (lf 7453286323483111211020) (lf 13691846853) (lf 13691846853)) (node (lf 14967038159) (lf 7231889373497756303386) (lf 14967038159) (lf 14967038159))) (node (node (lf 1215997190170869775) (lf 3408249) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 97318524510351) (lf 9150512904345811009594) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 9002902898769591320590) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957301805228) (lf 8707628905994274553894) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 116558702772373) (lf 6862999522521609830416) (lf 116558702772373) (lf 116558702772373)) (node (lf 9002857885867424759956) (lf 1098966830100152346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948559) (lf 9002812830075578630164) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 1107978974741020714) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939732) (lf 7527046286976412385308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 7231925392399170682888) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 1125993373518610454) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 9076861041537218084932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325703) (lf 3490121) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342104577880981547) (lf 7600959370658021179432) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 40136939708425) (lf 909804096046317580) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 891797394118197274) (lf 1810649) (lf 1810649))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 88519813513224) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 9224480000436622770190) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107217) (lf 9224254833649393369126) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48932092846101) (lf 6346382606463792283672) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515577) (lf 909824986230177825) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 738675003700232214) (lf 64327135158293) (lf 64327135158293)) (node (lf 207815952777274) (lf 891810588257730610) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 999887088878043278) (lf 7600977378459460927516) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 16980091061) (lf 9076707886164538376200) (lf 16980091061) (lf 16980091061)) (node (lf 104575551798932480008470554) (lf 1071964470836232214) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3490065) (lf 9003056051943247773766) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 9297969755648862617644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906181) (lf 747675606019391502) (lf 128107668906181) (lf 128107668906181)) (node (lf 581671) (lf 747687703600218148) (lf 581671) (lf 581671))) (node (node (lf 79724190736521) (lf 7600761199080276983824) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 725164212334313492) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 6272586620770541846548) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 8707908129171172032550) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 6420241640352802766872) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 129753177489490) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834291348) (lf 882795691481792534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139105067245805) (lf 1071954575231696946) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 160532187676709) (lf 6862972508620426952734) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564855) (lf 693631310174011404) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 1098989367538040854) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 1107996566927065162) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112709673787531) (lf 3309933) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884109) (lf 9298086849239174463532) (lf 130304812884109) (lf 130304812884109)) (node (lf 119860593524939) (lf 6567788565847425204238) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549880488) (lf 8560181053094384680996) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 679959) (lf 6420223621556246741008) (lf 679959) (lf 679959)) (node (lf 64324987297813) (lf 10805198870) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297806) (lf 9002758786880050085908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 882798990956462122) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 9298275989428408090648) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 747672307484508168) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 1044926379994693654) (lf 1777753) (lf 1777753)) (node (lf 16577716415) (lf 9224471013028577312818) (lf 16577716415) (lf 16577716415))) (node (node (lf 100067236446375) (lf 7600896314765679738910) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 8559982881516640485388) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1108016358136594454) (lf 16980353237) (lf 16980353237)) (node (lf 3195179) (lf 1099009158747635794) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9150566932148176764958) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834058006599) (lf 8781451896792614846476) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 7305712378589747757082) (lf 14966972575) (lf 14966972575))) (node (node (lf 87420906365067) (lf 3506553) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 9150566947541339553850) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 8560199055398266290190) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 7305712385186817523750) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080579607) (lf 8043618164838932889616) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 90170758676516) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 8707745989688981749780) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456473) (lf 9076870034442821681194) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 17044242358287) (lf 7527055294175667142684) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094124085) (lf 8707664918298619166728) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 97862038208534) (lf 16711884953) (lf 16711884953)) (node (lf 3326217) (lf 8560199086184591867974) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816082665643) (lf 7600842279266732589100) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485877768) (lf 1098955282677645324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 9224263834251578359834) (lf 1777825) (lf 1777825))) (node (node (lf 7600842271574581174406) (lf 5829855753602429288464) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719401) (lf 725164211797442572) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 765693303332192276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 8707755006783841157158) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84628054252200188107194376) (lf 7600761203478323494936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825639465) (lf 97865192587314) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 882790193923571734) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980598971) (lf 9002902918560800620594) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 8043744272225569259548) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 1107960283043348488) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 909835981346619414) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 9003074066341757288518) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059301) (lf 8043618180232095678508) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 909805195020648462) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161833) (lf 7305676355290286866468) (lf 7584161833) (lf 7584161833))) (node (node (lf 114908697043081) (lf 6346391609265000529936) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686353) (lf 909815645347594260) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717255) (lf 8781343814799604269076) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407238955171892) (lf 7231925411090868355114) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 3959676955) (lf 7822194189957278826520) (lf 3959676955) (lf 3959676955)) (node (lf 67624059232299) (lf 630578716099051528) (lf 67624059232299) (lf 67624059232299)) (node (lf 65426781003847) (lf 1044925280483049494) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664527037) (lf 8707908135768241799218) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11544101029) (lf 8855220868584682405918) (lf 11544101029) (lf 11544101029)) (node (lf 516157) (lf 801717702841516044) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 129749620506646) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 9076861044835752968266) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 9297978763947629002798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119860593516682) (lf 765690007481827342) (lf 119860593516682) (lf 119860593516682)) (node (lf 1941613) (lf 1044925280483426340) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 6715389541134645952528) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 747686059164614682) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465229) (lf 7231889370199221420052) (lf 5436465229) (lf 5436465229)) (node (lf 2040055) (lf 891806190211219498) (lf 2040055) (lf 2040055))) (node (node (lf 85837127663781805736280084) (lf 6862900449926877265948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 891787497707847688) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 1107976775717404694) (lf 5973401625) (lf 5973401625)) (node (lf 137454927200446) (lf 9076689904751377694788) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 1384489) (lf 9150422816960100646942) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 6567788564747913576460) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 6567779565245240213530) (lf 16980353181) (lf 16980353181)) (node (lf 3326251) (lf 1126035154961088594) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 40133852274697) (lf 3260741) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 9298275992726942973982) (lf 128105521160357) (lf 128105521160357)) (node (lf 1468220762757857351) (lf 882782498282045452) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 8707664928194223816730) (lf 761945) (lf 761945))) (node (node (lf 96216999387271) (lf 3244411) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105904783) (lf 9298276037806919712880) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871693) (lf 1071934784022396942) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436039342) (lf 8781451911086266007590) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 47830836387863) (lf 7600977371862391160848) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 909818394999078950) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 1062930883168321556) (lf 50033618231379) (lf 50033618231379)) (node (lf 1121531563521933496) (lf 882803389002973234) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915343) (lf 8043591149838238384156) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107765) (lf 882780299258789896) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 1098976173398310934) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293453) (lf 1044943972181098566) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294115631238) (lf 3457357) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 102266125508746) (lf 7379508371979579588652) (lf 102266125508746) (lf 102266125508746)) (node (lf 128106595147973) (lf 9076842996352382992396) (lf 128106595147973) (lf 128106595147973)) (node (lf 974953) (lf 1071941381092163610) (lf 974953) (lf 974953))) (node (node (lf 26939175854093) (lf 7600743184681767469072) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 725160913396727822) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 909808493555531796) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023669) (lf 8781559997477323096102) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635262088) (lf 6862900447727854010392) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639513) (lf 108862456348742) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 1044919782924828694) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 8560199075189475590194) (lf 16846119099) (lf 16846119099))) (node (node (lf 270353) (lf 8043537107742221467678) (lf 270353) (lf 270353)) (node (lf 4228309023) (lf 639588114377064460) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 1071965570347876374) (lf 138003676356763) (lf 138003676356763)) (node (lf 3375389) (lf 9076870049835984470086) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884139) (lf 8043681230626878980140) (lf 130304812884139) (lf 130304812884139)) (node (lf 50033081294923) (lf 1098956382188781582) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 7231925407792333471780) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850312) (lf 7379409277394614468624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 102816619602099) (lf 91270269943830) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717199) (lf 738671708252438548) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549813) (lf 8560090984400371990570) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073885339) (lf 7822230218754297856024) (lf 120409073885339) (lf 120409073885339)) (node (lf 67624193450027) (lf 639585915353808904) (lf 67624193450027) (lf 67624193450027)) (node (lf 65426780905495) (lf 1107975676205760534) (lf 65426780905495) (lf 65426780905495)) (node (lf 1139548161054572732) (lf 9224416969833048768562) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3154452519) (lf 7600869293167915466782) (lf 3154452519) (lf 3154452519)) (node (lf 466993) (lf 76971317051404) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 137447141425174) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 1062977062656868434) (lf 3309861) (lf 3309861)))) (node (node (node (lf 918828891648401546) (lf 3539313) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189349391) (lf 8043618184630142189620) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 8560090969007209201678) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329504812) (lf 1107975676206137380) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 29139004497941) (lf 7600833256674315042832) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 891801247240732698) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 9002776801278559600660) (lf 5436448841) (lf 5436448841)) (node (lf 16712130743) (lf 9076689890457726533674) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 7895918118056491204636) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001528610987) (lf 1107960283042856968) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 891806189405683734) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 1044942872669470788) (lf 1056881) (lf 1056881))) (node (node (lf 31338833158153) (lf 7600977379558972555294) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 8707610877302113878028) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 7305658335394219212826) (lf 6376087583) (lf 6376087583)) (node (lf 3326259) (lf 9076897090125446414440) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1188989886728896521) (lf 3211591) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118009301034123428) (lf 8855211866882985787432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113263121064070) (lf 8707754992490189996044) (lf 113263121064070) (lf 113263121064070)) (node (lf 1827037) (lf 882790194863439898) (lf 1827037) (lf 1827037))) (node (node (lf 113811198713999) (lf 3391869) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 137449759055994) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 8781695092272004923406) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991998988336) (lf 882796791933206566) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47832447049751) (lf 9298122862643030704144) (lf 47832447049751) (lf 47832447049751)) (node (lf 855785096552530086) (lf 909820594022334506) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1522266157846528083) (lf 9003074038853966594068) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2056315) (lf 9002893911361545863218) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798350) (lf 9150422815860589019164) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685107357) (lf 9002902895471056437256) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 909834881834975254) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260687) (lf 1107994367903809606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 7896017206044386557996) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906183) (lf 7305577264003856629774) (lf 128107668906183) (lf 128107668906183)) (node (lf 909383) (lf 9076870025646728658970) (lf 909383) (lf 909383))) (node (node (lf 44531361882121) (lf 5829873768000938803216) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702697) (lf 909815644944941070) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330831) (lf 1071938082556788756) (lf 61029271330831) (lf 61029271330831)) (node (lf 2023603) (lf 1071947978161930278) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161560200) (lf 8855148807692109463576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 1098987169387544646) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573102740) (lf 1107970178647539734) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 68727732084797) (lf 9076707909254282559538) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319057) (lf 7527046288075924013086) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 6567707499954620760076) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051418) (lf 111056177938454) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3490077) (lf 1044946171204354122) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006483456327693) (lf 3514795) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 130304007577741) (lf 7600977387255553949740) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416455883) (lf 6567734522651896659982) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 8781451909986754379812) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 417813) (lf 8043492064049366286352) (lf 417813) (lf 417813)) (node (lf 102266796671155) (lf 97865192325142) (lf 102266796671155) (lf 102266796671155)) (node (lf 131406606491791) (lf 7231871355800711905300) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905641074869) (lf 9076599818465178959914) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981871590655615114) (lf 8043699234030272217112) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 67623924949019) (lf 666607513118081032) (lf 67623924949019) (lf 67623924949019)) (node (lf 122060287959238) (lf 882796790993436694) (lf 122060287959238) (lf 122060287959238)) (node (lf 16846282975) (lf 9003083062545895768114) (lf 16846282975) (lf 16846282975))) (node (node (lf 100617059377319) (lf 7527091324072197799966) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564861) (lf 1098955282677153804) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 1126027458379579414) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 1071986461069115474) (lf 3457321) (lf 3457321)))) (node (node (node (lf 25840603766799) (lf 3228023) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810447) (lf 8043681238323460374586) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 9076680867865308987406) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 6567806593440074252326) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525703317) (lf 9150359758868735950864) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460773) (lf 88521021472794) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436416017) (lf 801722103035740180) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 1044928579018309674) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386137229) (lf 9297870667660967264284) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001260044443) (lf 7305658325498614562824) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384969) (lf 1062942977795899414) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 1107993268392181828) (lf 3449251) (lf 3449251))) (node (node (lf 97318121824421) (lf 8043708244528061857822) (lf 97318121824421) (lf 97318121824421)) (node (lf 178126521466949) (lf 7305676342096147333132) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070935) (lf 8781397861293667696666) (lf 14967070935) (lf 14967070935)) (node (lf 3506491) (lf 9224480053213180903534) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p34977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208e4458822909f2284427484d91562132432c86b10f5218644088648f2b22043ca4789912a1e2242dc89310f11876430861c90b3216c30e485790b2187242ac8570c39202e42a861c87bb202c1ee480990120f720cdc1b1033506760d8819c833f06c40cf40c3836e030a88ac60b2229446e0df911aa22706fc88950fd837a43f2877c1b721dd435e2e790d6a15f1ddc857508d8b0a4232375c3410dd541a61a0906881b306fc06c40d3837e034a068c1bf01a1035e0df80d6830f06ec0c340d5837e03520c2c1bb030906260dd8188835b06e40d641a9837206a232cc7770cb104fe0de813e827306f409c413b837a04ea0d3c1b9034d06ae0dc81aa93d301044f45119837e446242ec3a910b944de027846e900f07ec1ee88070fbb222c3ee50798d3212cc34b480d87ba187483c880c90070f741b187fd100544d60738d44a267200c1ee513187ba203c40644eb89ba003421144e5807a031c03b42ad89d6188c27242a7854e0f8c156512f88ea0fea896c2d702091fd645587f4a257011c149800b016143ee02390faa093012c541c37b047120ce824883293d3096411b490d93d22a0c040890ca2530a4c00581eca24f0a4c00582dd03d9449629183fc8f43214c3d0488390d6220a44cc86b1131448e0048002a24308fc115489d8b4a11723f7c7ef0e4e200444e511f828e293a482c905122e021446c511d8102020c4e650f3836603e4199812e8f6b04bc21790f30f69446e16380d4827b009c09e51198a2a0b3c06b51178a16177c31946a18eee1a8288ac1bd0359444e28980d48dc31b84888c5e70ead062e0dd818aa21f0b1c137510d87e60bac134510b87321d12884c61f0c4612b2883c57f0c0e44162828632890b0fdc27b8484a1af06cc1c8814d02dd1f360ce85a921ae1f32881c681081544062b78117025543fe0db80570bb205ca86cc3370af6187486c812aa1fb160c09d50fb852608e23dcc7b907f943e60208002a1ef124487ac04300e91ea62bd8501057606dc32a8017018a10c43d490f3901e20a2878c0f90baa43423d3c85f0f4d43be15d8501018143b629d8408a1d716ec2318002a1d310e420347bf90be1efa873c40109611e163c287cca1cb0d8411550e3887200d280ac04520291eb60d987aca1c315cc0d9833701f21eb609787ad02dd437e02480028fbf21cc3ef50d1836a43423d7c88b0f5d437640383dc8ff722ac3fd50db911e1ece42f87b2a177012485d50d98f5e222c42c47a58a42041a3c0c7810f49435e3c288508f8722ac3e150d58052412a869c04f0005434609787ad02e5433e10181d080cb019400150cd8086000a81ad03507f9432e1808105004e0742864c53b0815430e86183faa18f112c20350c587fe430e81a81c4a183011c80550bf8f0a1ea2186c3030d760c3285ec007000542ee0058002a1730fec3dcd03503851eb63dc88a10f5921c63c08870a16f026400150b5911a209643988248fc71e143f150b38432073a858c04d000520761fe8811103942be15d85010d45227e450889ea15b0ffc855c81b205a071a81ac7d71033214c40c47d98fb240d41ff50a98f0a1ed2853c047000542961bd82dea147012c00150a186fa057284fc03f0005407e23b901e8f0f224c3c3509d808a000a84dc2e7038d42663068632a12f197c38e50958b9e17cc83b46eb858a072410e43b58ada1dd419683b50dd60f74384877f100d4236285908ca0ef41dc0b95093807e01da845c1bb0bc6422a444c3c303be41f444450918106020449a508f857a09ba846c401089d422e3008632a11316142a049f38a0a180484089f30c66117c843c5850815421628886b4a10718941f950818bba177c2054a73927601fc4aa4805900a0f724f9c505210218ca4e4c9f3010602044e449f393e601fc5395081886a138a83fc41b000541f635f8324a0f700fc03950798f0a2182444c1df063d1dfe3bf8888a0ef18743dc88a110ad41d6830816c8fe322843f8485d837617b403881888f071e0c42e861ca0e71884271483990be20e2838c35f1d9d41be331871ca0db0b141d181c904d141ae251826aa0d30724833c3a3060941961d182c507e504de0de8136834b06e40d250638b0a142c2008452a0c31efc1ee87831015417e0078002a0bb0bdc82dc20103a1415e0829057021941661a390578b12412a82ac2f30209414e56683f2a0a31164827d01b045541360de858d0279412e0de813c8f3b1e7444a882ca093214c44d47fd91561ff2823c8a10f7141163bb86a107ba21c44398808a0871dcc3bb8674912f220444b5041886e107281fc04104a201ca424c8ab109120ee455883aa07b1f94431c89310c51de63f2877910c619e23f4c30103a51dee3bd87e8a07709e41165039800a02a23bec77d0fdd40de3f783fb206b1df440d503388ba40c680d822ca05f22543ce482f910220ba816c77d0fb140ae248840aa053071c813c7cf0fc920f6408883c9087214c421484190d62102812c4370cc9408e24786828f9f224c3e7479191261e42810d01908b9407e22d901da01e0fea80dc7ed2033214c4195017807a40560068002a02711d4808c45b07fe403e415881191262042806c03d201700140015009807a000a803c47507fd207e44a881e8fd31fa4115500591021fa23edc8950fb5400e13d822c8cb313f415c86590d41) (ReplayFast.packedGroup 6 0x39ba120c23f048210a47bd84750c863e6c00791f5228608a42598275083e07a42e4c42503de42e2214c2410c6e3f6411f86431f36003c89f42419fb609048b386430c920754214800f0b9110a611f8b39166a3dac23a919922b61f4c40a81c703860ffc21486cb0ef1172611f913b22ba08fc2e487e50f9e071c17186c11e2d172611f822904ea07a40f781c30fa6218483c8c171b42038c84f8e1e84833f6c8b386430482003c35c8f9c8483192411f81d50e3e47f459c8b351ed611d48a1915b227646643e9881508b6109427881c703860ffc2fa81ef085217242b887830cd21f94453869910c609028fec23f0d7245747be51678c863f6c31b823f1f2e3ddc007915c9fb7190c3608fdb22ce47ee79391f981ca36c28b3c23f001e18dc8b3913f886e107c259913f08e2101a8b3cf43001e459a7edc6b91f3a2d247ed91f7801e475421b841f099213648d3477b8ef61f4a8e5ce3301c637328b3c2e322ce30a484f80e91c653f6e35c86371fb541e6121847b20f11f362fb87cc885315c41978475047e08ac114838f0762472c157882b100e116422d84290bea172440651f58fda454e40c901907f6454c22c51f3857219146b286c123e3039474851ef86921c628f6c21b0e3147ae32186451d5547a632186371d59479e31b8ebaa3cb146c1ff51e1819201ca8a5c03f02ea41dc0af8107021a0dbc1bc81b9229545c60738d2685730ae48b84cd581c233528efc50d0d61468628386b0a3270c8c0f3516181ce3522886c5810ac10ae631e82b8a1c3039c6264d9d81ce362215cd1df0c860ae48e1823f0d72220c23a915b102a0ffc07385231b71220e0738d9c8a330a3410481e8857343848b091df0a32192411f800f23c244ec22d84590b2a12cc20f8425057244348c942b9847e44ec22c84b322aa0c3c38f915b0fa6070c0e381ef03d209d411487e510c619dc33c8699057213cc1cb88830d421b248d051e188ea11ec87091df01d6003c073800317a200fc697514982be06ec0bd86328a33154c2a7823f229247846ce85191b6d47868a48549047e003c8f08422a29311d42a9854f047e45246ce51e38f421fb28efd0e122c2477c360864323ae08fc0078437083e4786259913ea3bf43848b084710d82190c8ed91d6a3bb039c6c551d781ce475a8edc437080d476607580ed1c1d475e0768d8aa3ab003c8d442418cee19cc1208742a3a718f40738d6aa3a30fec8e7c061239b1e6440d51cb87621f3c4088863038e070c1fd8677071e0cbc15784fd208947263be8228a38f10cc20f51c5886e107a8e1c0e71b6d47060f881c2a37f039c62a51bd81ce35828ddc27f045146e6321863d1d6146de0768e96a36b039c6a351b3812a06b28d8c0ed14e514668ad88150a320ffa8d7c0ed235b039c6ae51ab81da35723ffc0e701da35123e5c7cb0ffd46a621b8420a34f1024203857d0bca18ca8d2c5810e31468e0738d42a3431d0c44f886ea33f03b4746519d85c6071a8cdc6c101da3a3a8ccc47507f6456c40a50e18c8a43828cbd0050451465613c8228a327039c6d3519188b212cc20f8425225d463e22986230ac1333e0708ccea31b1c14366518b81da3c4a8c3c36f230d416e17c905aa313143c06b518786f20fca8c2c2fd03a5460e0738d36a3030a348bfc1ff03d145f6250840aa2f703b46055179878a06b28bbc47b22eb02d4030517381ce354a8b8c0ed01ce1b046a2516f81da39628b6c0e716dd45ae0fc81c2a2c3458431b80e71bb144361fd881510364014816910ca2c3458431b864322d3039c6d95167847e11ec8ad87d3038d458631b80ed22c218dc07380eb1a6d45868b0916701ce08fc007915d1b4545868b0916781ce353a8b0c0e7047e003c89d916108f6456c22c87d30966070c20f81ef087207a43608b8d04ea0a8463b80b50452459603091638f2e1fb28b0c00f213e2f628afc2a103d1457623a914322b612cc40a841f084a0fea8add005105e218483cc22908b219dc13a9078a2b30eac3ad51578afa15828aac1ed03d609d40f79150a2a71094259841ea2a308a48a7d0270385220e34b827504521bb444187eaa29b1f5c3f6910ca2970d0c1f951498a92003c21184b30a3a451e89d845ca28b11d480ed01d08b1450e11f914188ea44fe89d8458a27b20544308678a27720ac41a87cf22731df4886c1c3221708a4880c1ef04ea07a2879c0eb21e3039c69450eb873a09ba870c0ed01ce29ca86cc0e71ad94256121847b0cf1424641e83fea0ef00fc0ba8162a0eb10e40048034a0cb11ec22c4a738d823572455c175021922862ef90ea8f6b15e43da47cd83621f3244ac3a32219224e0d99076911706cc83a488983664252440c1b521b121ee19d888890f315d487848738baa4382435d09114e5217e2ba90f2827b0d1c09e4853836a4402242c5d10909209e3b9910a901f0d04832470b8eea1c2a384c7750e1105c60d9817082df06cc0b7416d836605b20b9c1b302e51c1e3ba8706818b06dc06240c1836e030234ec7770d391a8e3bb86a2825f06d40974129836a04a2095c1b5025504b60da812c8e871dcc3a147458ee61d1234fc7770d3d1fe640787f88f83203c3e0480190be209a3e5c85f0f951fde40087f68f3320043cc478f90021e3a3cbc8530f2d1e36429878c906f21cc41b484b9116212a423c88b108d)) (q (ReplayFast.packedGroup 6 0x1344235534188324d0420385e50811472698f91c90d65421684291c90d694dde0079323084615fc229537585864b4c98f9322a2bf002c8af5103a2061b8a9b9c4d708d54dc628980d6a6df1804274536d8a1a48ba9b5c1eb07860ce490d536988a610829b3c5e10eb14d76124935ca6cb08bc98a5363846e08e4127824926c30a441f9535f840a0d140e8535d849e081411781e70776074419c83f2a6b309449ac535b84a61a1a9acc235046e4ab492f53498bd64d229abc2c1013e03529aac25104a612c29a9c3cb078249929a8c58b0b0e10229a7c3c3077649929a6c3cb24654d2e027932b03a6073c11b839b26694d264c28759268f0e8411b45a7901621342d353458c1a4d0e1e3876ca683441c30384090afa18ca882c40b08da101c2c286010bba441299fc79b226e4cf620f8423260b17fc982533b8d3619da998c47707f54c961298688a4bf094492f93252662074a99cc04b046d4cce0008237046a073c0e9932b07364cca998c39b26614cde1bf8162a66b499c11a9333877a4cc615f83f2a65f17b40c5532d8bd2062a995c1d30682073a3ccc79910d14ca610a81d0a64f10ac1fd532584a2497c1a081d2a647003c20f5321816a007a98fc5110d654c761019316a637002c15081eca6331e3c00f52b385fa4aca98bc1cf0746074298ac205039d4c4e00784228f37013c23544af8a06139a255c4af0c5212aa3c7c78f10351e1e3c3879aa623109c1fd52338c1a48ca97dc0470526002c97d90faa61f08e41ce8234a61b0a1416682c9261707a40008234a6130a5411a5307841e48d2982c57f222d4c0e025837f02c94c0614a9240a5f3003c97c436d86da08da97cc1e925f208e203bc25900ed4bfe24684350c654bf6027800f24ca4bee0f492f9846a0eec97bc33b25d54bd61e292f38c1606b2978c3c525df183c0d652cd8c224b34976c3bf03594b3614a8611259a08e41e2804b03554bae162839d07e54ba619d83f2a5cf14a41fe52e5840a19aa971c51108a14b7e0df81bd000e4b7a970c1b903760dec0ae52df840600ca96ec1bf03724b7282ac1bb037a415296ec293014d4b6e29e87e90a7d4b660dd81bd020d1b861d3867b0dc2102a96bc6850d0e0e9c96ac5eb0ead4b4e283869305861aca968c685259f143435952cd852a08e400081eca597182c0d3479380c2007c3c48792a59311d422c52c7877e18140ad81a8a4ef036406982c124ed4b16024846ca5871be4214506f869241ba960c5db113e411c3f8874502e20d8412352bd8c124af295fc0af0156182c1e2923ca57b0f1c380876ca577123c235498587561a043ac48c5918a015c02d88f2918b261402c88c4a5730b3c06c52b78b1e04ea95ac6b90eb54ace0bf8104a563090c89f916304514abe2518406a55b010411a83bd046d4aae1e592a98d4a1a5a953c07900ea0b1c06b52a5821a041c1a1904aa5471294950c6a50d0d4a7e021849508d50e2e106831903d50e266c785231b110c2e1c483df07150c2618583e706114a761268234a5374a140b852998b2612cc2375297a4fe28424d0c14713414a563bd81c690fb206443e52938922431a940c4b3250126a64d489fb028a2a024dec969138605344de4a7b85c629ea948c08100fe3f6a947c0c700694a361bf8236a517036c0b7528982e24a1e87792858f021ef2941c3370af61c24350887111194a0613a8fdaa4ff2a440a289b4a4fb012c0b2527b90c620aa03bc04100ed49e680c87d6a4ef011c11a52758efe215a939c00f03d549c640c83fca4df00fc0ba8078a4db0b84455526b90c219da934c0052139478e11691e30119499e0278236a4cb013c11c5263808612442355261801e108292fc251039d4976006841ea4b70d741165259a062116292bc2e70389495640887e4a4a70dfc4f44fdb9fb61162928c471203942ae85583faa49f1fbc116524d91321faa925c47107f54926291851ea48f0024210524584b2010411a514fa29e08aa921c03f2245408681087eca483012c1bf8238a47f117c2dd523d808a06a291dc00b201148e61019234a46f010c24b846aa46b001c0f452338d2a1dc20c2c18503120e940855231875209ba917c2c30d6148b600781eca45700c41a3813ea45316142be841ca44f1094334522585820362911c4b508b102c60d0829d016148863cc8834a43f038c6ca521d835202c290dc3a3057a0fca90cc203039d30be5e08529185d485e1218228a42b2bfc1f952138a461b3a908d167059a101c907c50d0d69339e2918ce6a41b06f431581bb0c5e14f4083520b9abe148c6b652098b1204ea903c2c90d6148160728dd0a4070bcc900c21903a147fe0748c08a3fb12dc22c51f781da3ca2620c0e1188130fe0708c3ea3e703a470f51c98a0e107a8ccc20503d146461a08220a2cf421416682c9039d4576287911aa2b714a4803513f84860182897c219088219a283cc24322e93f6e8e48834848318f41204e75801e00346344b398896102259ac4c9238d21fe31b8fa48d8f0e9c3ad4429867e1c6215cc4c90876107a120d1f30572090473982b9085239843218e650d7239d4363824317d6003c84f8df10ddb038c6a646c78c863994007847522b6205443f9191001e11d4415883510c61df433c822904ea07b4187912f07fe109436384210a921bb2214c2b9161e190c31b8e6523ee) (q (ReplayFast.packedGroup 6 0x176c0de895b03fa2a3c2bd8337062a18c41f886b1037e243c0dc89eb035e16743478a71150a0ac42fe84f5101906461f5862b032105a60de814912b607f454783150376266c0df890f037227ac0d783eb0c5605a493f8191a56a1d620b4c2bb0af60cdc1cc81690332065c0c983dd0f4e1ecc3fd41698732176c28082bb0af60cdc406861d032a064485f90ef02d222020fec315029206f44ad81fd0656230a18ac149037227ac18a81bb07d618ac3b98a9f256a49fa0fec149076e1b7444281bd12b606ec4cd81bf121e06e44f583150c5e0fbc0d783eb0c560fc41ee880521ba1e9c3d98597113e1f7453f8891144a005442f8a890e861d6c38e927f0c9219742ed882703fa2a340e085010ce20314527805304e522460a483b70dba22140df890f062a4fb4448850115190ede0dc89eb076e230e37b8a7c8dbb06ec0a4899b037227ac1f5862b072a0e6453b86dd24fd22460de895b0376266c0df890f037227ac31781af07ba20143d9889f0b2e29fc8378743151217542ba80f9101a064c09545978f661e9c2bc85968e871b1436d927f0bb61d0a442c1bf121e0adc15d8a2527da2a3239fc62f0c4a0fbc1f286f50e7b4f5c38c43d583720ebc37b89e087a70ccc15b801507ba0f543d383d28dbb1b743ad46f78c5e18941f286f727ae10a2190c62507de0f943b686c106411c1e3b886bd0edd167631883f10d221ac22cbc01709fe04bc1e9c169018905260a483d287ab005415b93a3025d0f4e0dc81bb06a3053c4bc43158c4a0f9438f876d0dde18ac1f5871f0eb206e40dd831506a2054c0a6872112fd0d4638f862507ca1db4372876f037e06ec448835107a60f540a388c30a0213d44ce868f13310f4e1e9857b066e18ac1f5871f0eb222143b9859d0b2e06fc0d781bb0c620fc493a87830c92223c35a87070e7e203439e814711860aec4ce473d837e06e446a82bb13d90d4631583eb0e3e1d6444283d30c4a0f943b7868b0eda1b9439e8350912306e40dd89ef028e267a442c1b90376268239ec1bf03760f540a383b911862634280869113390f560df81b911aa140427a89ed0d1e279a1e9c1b9037606f44958147126d0d461e983d107aa16742cb81b9035e06ec31883f10af649d43c18649111e21d435a87070e761a7c4f6814713390c5638f862507ca1dbc345876d0dca18ac1f58759037e06e40d7863107e206f418a86b5110a0d444f5890f1522256c5478a8d0ee60e6419b857b0576140439e90bf215244c40ca81910ff743bc0b4812a86a306fc0dc81af06a20d6449e8145141e284446f87fb141922160df81af037606f44cd89b51366232c49989b106a20d643fdc773066e15ec15d850122621cf644888770e0e1cec34f43158e3e18941f2876d0dca1dbc31583eb0eb206e40dd864927de0d7c1a883590e7a0c543a0c9b3028a283a18ac93d0dca06fc0d781bb0eea0cdc2bd8709110a223444887fb10e244c43a09275169a05142fe85fb0326232c4d689af062a0ac434a870113152d3634581bf0372237c2b282b1141a1a444e647418d1606fc0dc8741028a237c2b284f5141a1a3c4ff47418d1606fc0dd88cb0aca13d44d8868f13591cf631583eb0e3e1d640dc81bb27e226d439e87410d6e2d329f8c1450bb6284249ec1b9037606f449e8145126549d63ba83370af649d438453ef8d1606fc0dc81af037606f44f5890f1522266c4ad8a8f0ee6176c19b857b0e12223444788710aca2a343478a850bfa13d43c153ed8c620fc432fc65f0d6926864d089f0a7d706fc0dd83eb07e209ac139804100e94fa657d8aaf08f62c0a9f3d3830c654f9607e83fea7c70af413953e1847a070a9efc6410c8e18ec7d25369a78e4da20dbc1b3036e01729eec3430202162409f53db852607a29ecc5e303114f5e35c876ca7ab15ac2fc861ca7a70d1436f871ca7a30b1c06c53cf8b1214f29e6c52f0a6a18ca9e5c48f08d94f2614d8238a78f10842828422a78b0eac15e8268903b207420b53c388da140c23752e984ca4e4c25186e18d0e1b8434452478872491a541c37b00960bcc16f8a83046e074415e83c3049e4ba29e0c52102194efe1bd9266852f18443b64287852e0a1c1f9446588be119488252f78776074c97b81d0a77b10d420453bba576180423653b9886e19a29dbc2050cd14ed612281c2a76706fc0dd8074a763190459d53af852a1a5a41ec523107a492281cc1bf037240e29d6c1bf0372003426880a8843f002431781bf0c6206f4226821f00754eae39d852905ce1b3a9d4c1f121714e9e57b84271545413e827845aa74b05bc0ce87c30f6d087e1f783f10446001c10f53a38f5e43729d0cac501ce2b429cfc70d0cd54e7611d81c6a7370ec41ee5399867a07aa9abc50926ad4e5e1a0833903d54e561d183a70d114e4e13281d2815f0bcc0e840ad815a0004057539187e60da4191538f82ba178c0c5538d8882002420f46d38cce19a42c583450da61c6435f830684e300cc01c8513223509b613683e904e1474623b91d0a7170ce40e85389807200cc2bf85130c65159615d85010d41158e2b286210ac54e1e19d82bf03be08829c2c61103594e0e2c2857d08414e062f185bea6ff098c12e83f2a6fb096c13083f2907b20f41fe537b891e101c20586830d0e10d421985e70daa098c3198757099a1cb423353798092) (ReplayFast.packedGroup 6 0x19e42e985710b4d089e22a807d0ce24eb457b9311102a401443082270cf219dc2d590ef217e21421c9c149037206ec0b0819915462c0c0df816907e20fac230826f21ee2bd4093806d00a62bc407d862f0c620e4c55d93ad15ee4e9c2279311134a205443086790cee176c944839114fd0e4e0dd81bd00fe08a43f6881907fe0fec2908017020e24cc0798ac6833306e40dd816102922c0c0b483f107d61184137812700da014c1358af101f60f9400992df15de113455d82a500fe46543f288630cf219dc15d8501018a06644c98a710726176c94d4199837206ec0b08149160605a457883f107d61184137826b25be2bbc093806d089a2aec8ca87e510c619e4009805301f6066432e444d837606fc87b862f0c6206f49d68005251e00cc10c844c8cbb2bbc57881bb07e20f9455d82a500fe40ec4c687e50b9e218c33c867707320aec2808171250a0312230c127037206ec0b08149160605a457880fb0c6218ac1f883e50dae2abc25886dd0cba1c1455d807f016a02045158aa308c22932382c22b0fca218c0de894b009219c49d68a2b15ee1c1455180150c8e1c2c50d4743802e292236ecaf10dae2abc36e867104521f944318049275a2bdc51881bd12a21c1455180150c8e2874385caef03c2000a382c049037e06f40029039006a135c33b844b160a1a6c58046dd87e20f9455d807f016a02045188aa314ca1186152846121791b5e0df81bb008601ca32ec0fb0bee0ecc22a81b9037605840a48b0302d22bc432e8abb033e1f1442785ab0ce21de41144671809206fc0dc8275015a029c26b800b160a09ec57745ab8b9a1c842d5465d829206e40dd816102d22bc407d8b0300fe08a43f288630cf2066639081b9037605840cc8b0a824f05240dc81bb02c205a457880fb153a06bc1f583f1037a1974557826f130e25345308a4b0b9e17dc1d983910ce22bec36b871f258a16ac55d8851109e02dc05c87c122622154093816e8daf0fac315875916161c845314671a522067c3e2904701e205ba32ecaf1276600f40218abb25222bea1dcc70d0cc90d4e386866682d306e40dd816102920ee41a98afb16060fbc0df83eb0c6218ac1f883e502d21af435b86bf0eb22c2c5838af3242a1cec2cf8a95095a40fc576830514f505a60dc81bb02c205241f783eb07e20f942ce86c102d1167631283e50ed90ee60dc81bb02c205241f783eb07e20f941dc859d0d7e05a22cec1b9037605840a48b050c7a2c221dcd265226e06e40dd81610292133c14a83b795ee191c5774353837e06ec23893e900f640fc9f54321897609fc7ed40fb81f60c560dc81bb02c205240ccc6c1032f0f941f583ef07e205a690a80ed15e503ee0dc81bb02c205245858b03062a06e40dd816102922c2c31583eb0eb205a407d8a9d0c4a0f9450889f10b9e0e443b7876d0d16065c0cc83530d7e2bca0ccc1b9037e239428082bb037a250431781af208a0f7432487bf02de03e407b8a0913ba4f4c3258a16832f06f40dc894106560cdc4f286f7142d064613a81bf037212cc0cb4169829206e40dd8161037e0fac318862b07e205a43ac8b0b03321ac419088e50b3a1a3c0c8819713a50c860dc8169029206ec0b08b0b16060c5631283e50e762c1c0fec6b70ed906664f68a0d0e4228520b4c1b907ca06640b4859d1402065635e923282d306640dc8169139606544e74169833203ec0a481b9037605841f5862b037a05a418a8191127e28540fe875a832306e4347819114090c563ae81b90376058454e862f07de06fc0d783eb037a176c1cc86c10d721c6458383210d1e279c49d88db14060ec415883370d920f7418a89d686430e642ed83ef037e06e40d783eb037a24fc4f688e114260ec415883370d920f744ed83158f7e0c520b4c62507ca05a20ccc0fb029206e40dd8161033212cc0df81b9064216740568abb076e239404189d2876f0fac31592b4832f02b40cb43218c560fac0dc8a150eb606f449f81bb03fb1b5c36a89db021203dc56341998c4a0f940b484b30e3e05240dc81bb02c218bc1f781bf0eba2c2436086b915e61c640cc8abb015a16741508aef06420c4c4f14199837206ec0b08149160e03ec54e81bf03fa066446a89ed010616744e341fd837e06e446f8a0d0b3a44720ccc3990bb60fbc0dc81af07d606f42fa819903fa13d41dc859d126a27442bd86c910aa0edc4e243b98732176c1f781b9035e0fac0de893f142615ec364885513b60ede8238315860e03bc0b741fd837e06e4468859d11c106661cc83ef037e06e40d783eb037a0ec404188e3115e0cdc36488d3060e03bc86b87b70f7e1ff41ee827706c903ee0a481b9037605840df863107e222fc07d897b0d621674347819881f706e40dd897912de05840a4862507ca03ec0c8897f0e422c2c0b4c6bd0ee103ee0dd81b9029205840b480fb12fd06664b580ad12e6065e0418aba81f718ac1f5875b037606e40de89250dae1b544b68975021203ec56341698d3206e40dd897912de05840a48b030c5e0fbc3908671161625a43ae8b090d821ae438c8b0712fa1b24382896d160241a4333414982d205540a441958c620fc434786b082d305240dc81bb02d2052c4b74193911e1c2a0b4c151029306e40a489eb02d22a340c983b90b3a29c20c9c1bb0292266c0dc89eb02d22a340c8927f0732)))) (q (q (ReplayFast.packedGroup 6 0x54c18a4147932a29dc0a389d493630ef491649af81ca31ca4d4c3bd03d9269601f8162933b0fcc18c899c8a8f187c3108546934318a43168546933f001c0f5499d841607aa09cc13912ad265e1e481ac9327264c31e8637193d264e65086351945263626486a70d2d262e0de81bb0209261e16080d6930b036c55b497f92fe03940748c4492ff31240718c5e86db01041b6497d81ca037c61d497b8d56142c33649798bc21d4a4bac295261d25be4b78c890c6e320a4b7c6430c7232824b5c26704be0fca4a8c10b020a060429e494b81ca31d24a0c0ed01c230f249fcc75127b0394628493b852a07a249bc4cf08de4cf4235493586c2400a499c42707f924ae13d8c6e922303b463c48e5a1c23202402c80518d1238e2ee85e508d904f626482b908761aac9c6813d20960d2c33648e187fa403c22e48db80861314245846a91a7039c62c48d18012110421048cb81ce315a2a2c0eb01ce31122a1c5450c4e150a461cc7701ca314a454c0e718a5229e2cf9012914b0d7444f48a386ba08aa44fc23f20524482448c0e71891221607380ed18910db612a836c91031254319486f8b7e02ea428d30508dd213e914853c9073412c82688278b061072404c861102920160738c468ff7092c14482348fe70eec9c847f1807e45223dac1b50f691f760da92748f4f13c49ea47a3809e4cd23adc3bd24bd1d1621992fe8e834be4916473fa20a11aa397c77511010ede28183b68e170cec9c54705891e4eea37bd3d124ed1b7697e922c848f0d2412340c18af6030236bc00b27b51a8e12993328d3f4bec98d46818bfe455a338c04725b919761bd927c8c2719148dc45d38c8a47a209ec1bd0279173602393c8879b01249d64297879a0a5a2e2c3cd2709170e02592e08b57162c83745a78b024b0a2cec5152571165e025928c89730d2c95b44838bd62612226c58d24550f5621583fc87a707ac0f6820103fe4d821e8c04f08d90f3e3528666876f141420343598b8a187c2e143558aee195438443518bc21d5a195c2bd0549091e2c39096844f0e84397875682d709940e7416985661a820a5cc83193e12d46474149857e0f0c0ef82a481830cdc38440bb82d202ec0aa80bb02d2052c0b480bb037206ec0a8896e817706ec05d899b02d206e41a840bb82d202ec33781b9089a24f40a283d30b3a05ac1e8835907aa089c2bd80c1076e4fc441388a30f5e0524071812c829305a42268145037206fc46f893d07a616740b583d1017619bc1ac80c127e20edc41388a70b2e27d44528871076227341d789e1002600544db93870c92198485783ce818305a4226893d028a0f4c2ce816b07aa089c2bd81b903760ec44e683af13c20d540df88df072202ec3378625035e18c419583cf0a02091c4de868113f6015c2ec814910ea1e9c41c87830182120c25c807d08aa27fc34a84e6829306fc0dc88df0a0218941f285a70291091e2808055048e1fcc3f887a710de03143518013002a19249c389b6865718941f2832a8b3b06fc0dc8169089a051446f80bb03761ddc3b983cf142219ec33e89fb00f6015c54c43d3837e06e40b4844d028a237c31283e505620aec4e683cf06571a44383416b837205a42268145127a05ac2b7857b14161cfc113416b837205a42268145127a05ac195833713c21bdc113416b837e06e40b4844d028a237c1c8893d035e202440283dd10e2165c2ce83d302d605a42268145037226dc4fa81bf11be02ec337863107e216ac34f83cf0cc21acc3478691223a27fa2d5c62507ca169e345870682d706bc2268391100a167489888a9101221c43c081bf037205a40a288df017619bc31281bb07ca05ac060861300aa015c4de89a90d0219fc1db83cf0e8a052438f868b0edd16760df81b902d211340a288df072202ec33781bb09f614044d483cf0cf619fc1db89bd00aa4b020b5c809101a1e040b580c088c31a4c273444d82d206e40a189ea879f06e40dd89b1028a2832113c169044e2a3a1dbc169037206ec94b439384a608ca18ac145132d089e0dc81bb0e81066e021846c83231a94394868282d306443608168832306442ce41998d7e1c620cbc4d708dd064635f8169837206ec0b0819682930aec34f41278086125c23641258d761d5a05dc315029206e40dd8161161618ac1f58759017605a45788b030c4a0f943b681bf0d7e1adc5798b0706ba1cec48840fb822a4e9205dc149037206ec0b08169160606fc0de80bb08e203ec57d81270002010c0928aaf154611fc57a90c721c62c0431c8af6824f11c423641258086012455780b5157503ee23881bf03760fac1f8845527d201ec07d826a817706e40dd816102922c0c0b48af1017608fc57680fb95a6039406d8af320aa2b1a05dc149037206ec0b0816915e203ec58181bf0c6218ac09380bb15f612b49488053157600f40928aa3000a40e494080a6824b2bc49488abb037e06e4092845b106a1df41148275014e003400583b6824b2bc40c89291153a17dc33c86770b9a04920c8c86710d240643be8459032208a2092c1af037606f428090ef0f461e043e188590336067c09283cf07664a2449540bb824e06e40dd816102922c0c0b48af101f62a740df81af07d60fc422a846104de014c03690f715ea066455183930bee089c55d807f017608a43f687e51032218c1ff83fb23ca) (ReplayFast.packedGroup 6 0x40f41145425820a042c2f48188a847110c33454218bba180c319541f851a08240f353db820204ea893c29927b543ee89390faa7cf4f9c274541d809e0dc414882389d73013c9b14df99bf23b146fd85a51d6937e675c85a30b3e37e275cceb91c0548be2838693245d506e0278234a82b50541ac4b0380962c0c0ae4ce7a836339c671541b8a5214947605419a10216faa0bc5630ac215fc20f54158b7e177c3cd5413849e08da985c1ff26152c260538b090155504616780d4a6170924142930a85870f0c16183f2a81f01d42848099254d5036352940b8d0e1a0c1d59110a81317742be85ff0c65501e31c8e84a80b11dc22d5403870650061df815ea7ff181c27353fd9cfe03946ad53fb8922101a9fcc27904fe3afa885c52322154fde18081d0a66705d44f249ed807e27b2234c50508d14a160269284a427001c909413d8c5a04f297fc647266533de31c8cf689b7003426d4a778c7229da4d8c04113611fee02087fa9c5701347154a7b809a29ea34fc04b25fd19c634f800b0ce14fd61a0821ca7e7209c08349ff87920aaa4f6c9ff0b6a27b2413c58d104d4fc621f9116a7df05d40ae53ed86860c124ffc9ed0b5e27fa9f5c00b214d4fa60218936a7b70a241f95003801e455c8af900327af0b34842514d801e19c4023914ca7ab133c20f53d3885607e499053c984a61fa29ddc4cf08454ece220866aa75b1444903510da71a2344220820f0c0e4434335499f841e267a8c4c04123114eae82586270311214602484d1001a21429d3c4d124b93bb60068eec98db012463647478e8e1a229d2c6a50cc94e8e3a38684a7231cc423747398e7208ec344538b840a07aa368c6d10d094e160e881d304024df29bcc31d053a07b29acc50d26b14dae2cf8475209d4d863359359859a1ac299ec4d725514cd63098eb3266719043228fb69b6f36ec31e8db6a60b168c7ca52ff84ae4bf61b58236a5f708ec8aa52f984ca1fa2973c2cb01ad4b86304876aa5bb18dc7b0500389ba13ac1509003083e15fc4c68452a58b1a9433452c39cee18dc73752c1887e19aa10ac2150d4a455a95cd24b20ba0fca95bcdd90c7a377295ac6371bcd4a6e1299308a52f0964951413981de004c0918138a51f0994951528d8bc21a0a942c4c3099a18cc24985af08d94a062cf835d20652126424855890df0f9431583eb070a21ba93fc4930b5e0f4275cc5a11d712f6e23b8bdaa4fb4b5c0e952778c6e3f6293ad2750c82191478752759d1218f4745526b8c8a19047f44e3f9c7e190431e8e009c7f38fc3228dfe90a3107c4288422a4bf0b8c45249b7936e060c4718108a497093c8c244698c52188c28585bf08d148e62cf835d209d484e96f9212a4670a543a04851879a1344428937882f705ec953522b84a2074a90ac5a508b5484e98e9239040648640f581d1057a0f0c9cb83f2a3d313749c651e5a33208140e8936b039d47362859376a3734e5c90d5189a6b209444ec515789ba0a8434b514d85261d028a4c425249542d638490b5085d40f681e8676a2630a7c18e922ca2434414531511d847e08a2885c52919e5441623a9152860726dc9cb8302a1c72fb40e344db8aba136c21150dda2a61f5a85fc5b9024d42be31a8ebea12f1574841c4d9084538ae2dc846c933b0a14148899c9c5338a431a8e2aa0df3b6c31a8ed6a0c3418431d86351bfd418671d86411bf940e681c863b0c6a3a5a81ccf510c823a4a641cc830c6a3212807c9ed0b6616b44ff421589d61374150931b22be400c10a92bea00713ac26e82a12636457c95f802f083d27b623789ed08d93f86152869698db0f346364eed89a20f3499f4e23a0c243fa68fc46f08be11aa67bc6350c763ac2651c35f1df1117e22f9323260a4c4a650c43f191f156c2104c6da6f213449918851262531ae6ae915f1891317e2cf8d58988b18840d64bed8f2e1f5a5e1c24304552d368e680629613183c0d44b0788fe09140314b05855e201a581c3a9046d2a7e2928a9e960314942918d1e95ef0b2435a4aef8a4a148c5e14abb8b2611b255bc23d22164f82551ce87048a2fb254fc52319ed2a7611f8ebc953318fc31c8fd8951314f40844a7b8b7211ba53bc6470c7e3b22538c0b3006d298e11f914c94c33bb4711835b1e4529360f6833b03d1085616582228397085417b81ca94971cec9094a498c723a4a111c1e903da0cec1114a31885607e485c45c9806a172401947b98a461ee2515c53108921012512c42725cd28762948fe09437191c31c8e489417282c0194a17a4d6205250ac1f303f22e02509c2c107e528461e481a8941f0c5c0f64a0d852a07b2505c1370276163401b4a0987e6420c317855e940b2814322863b19412816635863718d9280e4548c92940305d408349ff8086220431984c308d527d60708c4293e318a42f292a693df11bc23585ff0bbe16fa4f6c4cd11012796039918900f1278e1d1826a93c30c141d2810693bb44ec22d49db8686160c82549d9837606fc03949d7851a079a4eac87d2755274e43286ce93a3134c3b6478d8f1a1f5a4e7c46b0c0216fa4e6c20d03cd271661f8c80936f0e8c1cd92668e4b1cec39249b5838e26ce33c84a590c21f4a0c0c4a5030201e24d8c17f04aa01ca4cac4a7254d25b61dd83f29103122c4404315877626c20a3c147062a25b40a689d8862b)) (q (ReplayFast.packedGroup 6 0x277c0878958823700cc0dc81bd0236044449c454b837e06ec87a41298fda219c90b80b98d1a19da036c1bf03765162019c03315d21aec529403387de06fc0dd83eb0d8a2c3c0198aad00da40fc18285c3274101b60198aad00da00fc021838080db06fc0dd806d13b22b5c570403380662ae458780b915aa04a49d482db14a504a65698a2d158d02e60198ab9161e0b8436283ef07d6070418280b9274103c64b88055137d02e602280f08067014c58782e10d8a0fbc0df81b907d60fc401980b902522b541828ae701d62b4c2e18ad904d208f40e388cf0fa602148cb41298a96235a05cc0b902521b14315862f0a8116560dc81bb009a21bc0af41298252152e82a8a5282532c3c17086c507de0fac56a83052742170c0788ad9009a08f45728b45038d03c60dc81bb0b86057456c834d047a4a5205cc03325b22b140df81bd025202e407888b8835f20d422c4129806606fc0dd81bd1192041c05ccac50a4e2b9a019c1bb037a235c0838033016a2a84362862f037e18ac0de90750a7900ce5718033016a2a849d0804d217a268a019c8d7161e03bc05a8aa1017201f4170862507de06fc1f5863107e20f940de8ae5006641d457184e315ce282425b93a1028204a402a805708b220ac3e780ed15ba41540e38ad482532b9c5728a9b0c4a06e40d781bb0c5606f44b9892f1356152c2b781290f561ebc3e18857033a16541d989ad13321cd42dd53a195ce03ac569403395ca235c5878521016a2a8403e805305c218940df81b9037618c431581bd15c212a423b83ff102a4014417946f15a651c49d090c500aa07bc4b880330102002427189a6a8e32b54516d055145951be05a8aa1037206ec22c84b70102020c571897122460154025822915b1516603a935513b14ec639d89b4a75306e40dd93a8961f2c3c57353a9808a0572364c6c912c52c3e4c580e115892b5e87b8b2494a72b740768ae6945b03a456e4a2181ce038c57f49f784a6073a4d1c64715ad263e587905515a1250e0f881c4922706e40dd946e920b08f482848e79442239c00b8942918306fc0dc81bb118224144898a2d00aa263a489c07f010627da437c5b910dd01b60df81bb13b201b403a48c5837e06ec46289a3122601545294b1b891e101a4c8c04b275123de206863f27622c6a475c437081121be43781b903760fac1f294590706231e026815c90df189443748c1837e06e446388f71182016c467808511d523060df81b90376230404288be91ef06e40dd80590102015c4b448c7918e015c4c848c7837e06ec47b805b118d51be022815ea8db0394596c0e7165951ae10281e6a8d311c48274acd959a2b62a33c01b003222ca4c8c1b90376264403f8972a8cb1f9c3ed81dca8bb18941f5862b07ca5172592cb2528c2518e82a88d6959b036c5665461a8be03b40738adca8bf2b9c0728b2ca8bb0e1c2e080baa8b318941f5862b07ca0e0c2dd80ba86fb189431585bd06fa16ea592cb2507e20fac13481bf0376255603a803f0703189431589550b7a0e02810d02104512d163eb87d3203240145a2845c95eb2bd40718ae0964b0fc41f5826912aa4d541f883eb04d209ac2518b2501da2cc29d4c625037206ec315815f02ba0dfc2dd47d9a13614a43ec4aed958e4e84a2c8aeca74306ec0de93a0a6ab08ec23881bb037a4d5446b93a19316041c170852121592b1e9d48ac501c62b1a9aac3f50c6218ac9d0935515aa039c587545b809e000c0ea80108f4b1e941ff545781c6515aa2cc0e315a9515e0758ae6a8ab0b844da53b18c8e4ec2544ca8911ad514e0738ab4a8a3039c5604a898c5e06ec31581bd0d760b6c54453d59542039c55353a187d60fc403693a104d14ea606d80dd15a501b603693a187ea235c31781bb0c5606f44c58107060214f24e5c00f27a9235e9d088d701c22b9a46bc0e701b62b4210fc903010a235a036c06d139611c41f583f104d6125c33f821e93970fd4318862b08aa129c254825900da272a5a2c22b0b260d3405d49cb88aa25541c08625037206ec31585bd0b761cdc0ae43818c5e18940dc83eb0c620f9405d87f107012556317862503720fac318862b07ca1b042dd80bb0fe20e1a2e4d0272329087e1fa823b0c4a06e431883e5037a2c3458f93a915ca17240038009000a087c58b8b3306562afc27192a904f22d1425e8955021e272a2e4c1bf037a17229d4cb0d2752417c55283f50c5e18c42278b33084e42e40f781f928a14ea65528b0d07de0fc410e8b172752109421594518cd22d028c6c87d22fa4ef4319487d8a6214dc31943d587aa21f48c6544f858a088286fc00521bd51362f28540a897080417581d0a893181c2b05447a87e07b41e483f2a88b11dc808544383a24bac0e954418b0e1c62214c58b085150fe0f582bf03d950f6007828d03d20b3434b53db8b124f6aa1dc20503a150e616580d8a86f15f42f38632861b0f841ef830ca86b0e9c3ab5433880e14fa982c503095212ac2f586849c4b50cc71293051f1950cea198fa10b4a389aa19c5a10b3e38ba260c40f0981284e1d482688b530f0c50945178a2e16a2a18c6030b7550be1e183bb047150b61608234a0fb41f418f54118a2a5042a15c249042308440e75231858a48c2a14c5e90a81509e010800292db0ce44b6517f801645fa354c6a925ad45fe145917ea07b) (q (ReplayFast.packedGroup 6 0x203e019937c8fe700cc3f947ab80664d8a3d2c03326fd1a8e01986a28f4700cc9c4428780660a1a232c03308c91d6e01992f68e8f00cc9a0474580664d723a0c03326f51cfe01987a28e6b00cc97546dd80661d6a319c033269518c601987448c5f00cc99f462b80661b72312c0330e81170e019873e8b2b00cc90d454b8066461a25ac033222d113e019910687e700cc44a43f1806627ca1f7c03321310fae019880e87cb00cc31943cd80660fca1c0c52320210df601981bf08d611bc2009409083906f601981bf238a410400081bc837f10cc2438406837b502423741bb891e000495d907f080d06e6247840a832f01240cb411d80de4f42078c1cf080e19fc33440bb84ba0b340e740a780921c1202cc0d5223650b2019c1bb037e016405d803321ee00fc03983e5164900cea30803301b6039c05d80f1008a012c000892f014e11c402c81bf037606f446b898f16422b040828107047a0b842008035154e04560e3810f97da45d2078c92f014e11c405d8059006606e40dd81bd01ce036c0af815d28c20dec85088d706fa263c5a58105091e03c417082f5168e26d439d8b48814f24bc053862f0c4a06fc0dc81bb0abe043c08a811d13f225dc02b88dc822b06fc0dc81bb037a2302087c1bf037a043c08a88bb037606f4498805712b9043e0878032814f1034053411d822600ca08ac11d0065029e01989ad07de02ec1c0804d00b206ec0df90f7006606f483a83cd1412113c9ea80a7016a048c2ca80bb006606fc0dc81bb07d60fc40de90a10e6a23245908ad1131e041482a823d05ae09a44778115119d113e02c81bb037e43dc49740a7879a282405a844f0066029c07381bb037a06fc456805921ee2c844d588b10486016c5a3848f1169113e05d82d10b290fbe05d83e58066170ca364381817626441c080bb008a000c00689d887031eac4ec8059037e06f483a8b25017600cc0df81b9037606f483d88c916422b0455a8aa7016a517c4c7823d1162043c4674125896a227208dc59f08b503c611e82451645016602c81b9037602ec026946121422a2439a40a7965a00ca036c2270d090166315863100b212a4078806d037601040df935520f60e0202cc0f1014e016471580bb944200ca02cc1bf0376515c02c80bb155e01ec1f28b24817701644c88b25037e06ec03d892e80b3046c4c888d728ae00cc57d847701ca2bcc82a8aed047602ec02c411b80662c9408d81250177043c05d4125964a235c053847708fe2d0c3a3920c8237016409240bb837606f449681bf037a253402a88b480b306fc0dc81bb00b225c402a88d880b306fc0dc81bb00b6016445f40a7a8ae02ec2a580bb089e029ca30811b0b862abc1f2c04100d9046e0df81bb12aa2ac205dc6250c56231405d85c1089e515c57d8b0b08ee046c2cf8afe823700cc0dc81bd13f6043c4af40bba8c2029c46285c3163e113c23b80bb0b26029c46294610b86014c3d240bb8b8600cc1f781bb07d60fc41f281bd0176036c08d912d20a523160539461006623142e180e7164123260738032918f01249b948c5814e1894315945715e216fc1e848c1927222bc02b8924889f51840538b1d0b862bd2092c1bf037206ec4df896900ae233a053c0a701e300cc0738b30814f0894463946112e6029c592945d01e2049455f909d0c5e18c400680051666113c4ef8aa4824b0894a2e8b2508ee23144648125118123260df81b90966232448980ad0b2609d48189404919308f40198abd20aa2612462c033037206f44a6810f137d23060df81bb122e297c02a89a6824b0894a2e8b25006612cc4829051048604949d480db02360b5c4c581d3159504961f5862b024a2b0a078c0a728c208945928973118e1894318807d119209d413c88c109c603c41128b250c5e18c458b800f03d207bc3bd8b0d25be46645528b4108a610ac462477b847a1dec9f048c980660894592805311ee036c25980f1159e415458689a3119103c60dc81bb08ee03c247bc033037606f411691e30fce043c817808b11ee01644ac48f7837606f449380571299029e4b98053044a231ca30803307e20f940de80a711ee08b43f3902f133212cc51691e3011626ac08780b501ce036c54d804d131e2a9c11e90bd054a251a4ccc46b08ce01344cc48f784ea029c4b9946111ee014c01980e71356230456048f792e6014ca3080330c5e18c447b84cf145a09e44d58a5301ce2cdc54d804d217a113c4ef8aa6953708941f583e5070e266405d4125824a1a22529c03301ce2c62516c0a71413514401949df884e23124d5c22507d60fc44ef48f78c4a0f943b740a792e6014c11288c728c218bc0df81b907d618c41f88049079a26ac13a80ad014e135c0058005089e23dc13d8aa91676109c46289dfa8c609a247bc8f71629276601989ad81ce2cda4d5c22d0fca1f3c01980e701b6235c4c7823d038e268e170898a9333189431585be92e700cc11281bf0376039c2a58b2500f62ad22a5c54b125f514c01940f1925e03c44978033037606f4087929112b30154496492f806606fc0dc81bd11b2043c45a47a5837606f458e8ab1163e11dc22d882b10221e9456648c987d60fc40e0823d04d2071c46087d304ea465a463c34d0e6921be81491948f57036c0194735817618940dc81bb0c5616fc46385ba823700cc0dc81bd0236) (ReplayFast.packedGroup 6 0x140c51b88ed148628ec32a8081033e1f2443885650d161cac3b7444f89da0eac1d083a7146a0eb44c081450eea06cc1f3838d089e1f143e19047101605bc2b6857b01de13cc51f444f89da18a451a83b3028a1dd40d9819f0ab2411c42a85770ada28dc51f844f0a2628ec04088ec8ab328d41d98145033a0e34945416d87560e841d38a3507660eb44c081450eea06cc1c683e902da28fc32d88210f6e411c3e1819f00fa020447680d70026156451e857310e621544a484f1005a28da32dc3a7075605b451f83ad1302175432d857d147920861d383ab02da28fc1d08a35075a26040a283e7071a05bc0778821104b43f407b4821874e0eac0b6880d947e1566304893089e743f44a444b98cf61ac20b6c3ab07420e9c51a83b3075a26040a2877503660f9c1c683e90ada05b43e287c30f0a411c2ac81710f4e202c0298a3709ea13cc27788ed148628e406c84b90cf617ac873455987d20e341f383a707560eb44c083a1146a05141d9816d0f8e212c2b683df0baa173c51e8a410cb618842c48585129228dc08b840f0ab21b94395876c8cb70eac1d383ad1302173c52085c70c060f920b6c56d0eea06cc0cf819d00fa020408b88ed1292035406b802b00a6004c0168a19146e196c278840f085e2084412904710b205b42ea80ef241228f219ac6db0e3106ae0a2814d1376290430281aa81fb0e343e2904702e2014c3c287c307560e9c07e852101ee03bc1f383e9066a04ea25cc5eb0cf6483c59c84b0866b18b42c7858d0b0603645228a37147e00ac3ba8a190f4e0cd451d913326ae0abc514411f946a0ecc0a281b107ce0e341f4819d033e01f409d8137097243f431685670b1a291451f8a370eea047c519880d11da00ac06a8a1900a60cd432d81710f761efc3e0877f07ba1e9c38482af14761b949a68a28901b1dd451a83b3028a06c41c6807f09fe28a442a904702e202dc406833510f6286207cc4f710aa411c0b8805300ae035447640f781ee252407c8a3c81ef03f407b894e94db01fc15880c286970d2c2c7904a94d700a48264a658bca142c1f2411d8a1e047252fc58f06961c62260c5f9098106d60da857b0f05056649285dd0a1a16fc2dd815908d5296e20781190ab1296637a91a48e7b1bd42c086090e7923ce28088f28e37296438d8ef3048a2ffa52cce6917d2090c727471b847e08f460f412d822e04b22d5c6630b561adc38d472d8e5a0d4252bcc6927f23a0a52ac39b077a0f324d4c1d303a20b7c4d4873494a738dc528c0e71a75293e07680eb1c2128be26e92bf09d528b600781e924e607440e78a21878600ca50fc04b1191282695d93cb07e22c6a4fdca7b032a49024fcd30b079a0dd4496472184864254390822a8837106c282845093e7000423583f108d927b624885c293bf1424a1c49d98b1614141f249c38aba108a4e0cd991aae0b8c6f549bf9ac235bc2a78d649373467c74f49ad90fa1022264c4c907c926ae0768ede934f128c20549a5a06a071a4d1ccab01ce335a4ced255200d26660758cc69323442c773852719dd263e54f8eea9317343c5808d16930b08f45fb48ffa35a3a4247dc22b0fca1f3c8ce48f1a2f630a2444c63b0c8239ea3a1c0ed1ca11cbe1ee87bf02dd155606b8555013a027c4dc45559382026c51743d985664e6a198c5670c4218b40da8549066203dc07c8a41146a28f451b8a430be605342c387770c3a215c52287c121521dfc41183370caa05c41aa80530e5e04b42ab842e8663159c31685550662004c1ec8a6b13161ddc06b80d900a6224c2fd85f91386027453243d98026159c31681b50be60f64444861d00a61f0406c90d70e8623c21ecc0130c5a04843bb8a5114da29640a685870036005c0848a1f11fa2b244d294388663159c0da88fb0be60cc430e877707b229440a687ac86631f0485490d7025e0cc451a48fb8ace18840da8a4f1482295c53583310eee1eb40978141028a1ec485489bd0f021e9c0d58a6500fa027447d88f38576030a2aac567036a1dd419b88f3025e1ecc3d7888f10ae17cc52b8a6b0caa0d542aa87b491e71dd438185490ace188431680130e5e014c44988890bf617e44e1898b14ca027406b472f836a004c06c898511e6262c2e785f311fe1dd442a90470e5e03dc51b801711d91cbe397811702de05040d489bc91ff296c00b88fe9317295c00b88fa91e7262c52c850111e5262e00b84fd11f9261652a801711f125de1f483ed060d25ce1a1813692e3206c8168815200a000455b496d8c02108a4b5d313278e18041f248e1884e12dc470496986f649942ca93be92bf08f40e3439f82be0e7c1c1495d86d62c0a105c361249d081e103820b0799061e2f783ad030d256628189558886101a4a6c23d22e9019600490b3043201944a3c441001200da1a0c3e706825092019c033237116a601985a8927300cc89349378066469a43ec03310f924c60199436858700cc161492f80664632496c0331d71249e0199420924b00cca044917806625b2489c0332885241601993e691ef00cca2348ef80664fc246ec03313d92366019938491af00cc95c48cf80664792464c03324652316019928488bf00cc22f48c18066347a45fc033133922ee019900e910300cc44048b580664fa2458c033126d22b6019896a913b00cc9e643d380660f4a44ac0331505))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc1d08a3507ce0fa41ef80f9148a15dc08c868b0d221a3c1198a29147613c407e811f0d6a192407d8a3f025a29042fa861d0f82435c0778824825b1784395876d0d6e1d4a07dc4f1081e17e442b880b104620ec21784c1002601f404180fa823f0eac1d38a3d147628dc1d08a3507be1d2c33d876d1472100c35f83f70df628fc20e840f1e263dc41ae8ee281fb0eac1d3802d146e02f408c868f147613c407c8a450aee04241d6898103660fa41ef85e712620f9451f8589129203f435a85f90e96215c3b6884b0dca1bf452d8a3282330fa41ef876f0e961ac207ec5e70d221a3c95486d50e521d4a07dd11911d903e607d80bd07be03f407c4109874e0eac1ef87770eea290c52280f901f603f638787290ed903ee1f483e70d6a1d3c377871681f30f7c1f2874d01871bbc3b640bd87560e9c0168a37075a26041d08a35071a0fa430f8621032602f451c80f9018618441f78603147629040b0845708ce2bf207cc6210c3e0eac1d383e70ae215dc2bc8a3d148a252436d871d2096431c29e40c389ee064c2f881b301f2187403e8785023102f61d383ab074228d41d68981032618842f8861f005a28dc0d980bd11da18444dd80c301f603f430e84f102e503f61d383ab074228d41d689810326188430f8a3707de180c3048a3b02c228fc207841d15f103ee1d583a70ad6182451f40c3871a0fa43e0878502e204b4029807d01a902f61d383ab074228d41d68981032600b451b81b307ce13fc05e80fd129215e407d86210be2187c1d981a5033e1f243e1878110160f6c06140fd871a0eb41d583a713020e8451a8193005a28dc084816f01de0f9c05e84ff0be20fa430889bb023e05b43e480fd0f02291447980c314860adc33d865f143105b6310861f03490426310861f02d902f63108013002e412c4a4402d875a0eac1d38981074228d41f3838d021200b447680bd07ca064c0da816f02e203bc0298057147206ac009813f01ee10042a3874f096106ae1c683a707560e8451a83ad1302042401688ed017a0f940c981b502e2015c51c81ab0be20fa430883ef137628ec1d9819f09ea1f243c088f314da290c5148691097106ae0d583e4836b0f940b6c16d035718444dd81a5810205ce1f78a3a82db1edc3e18a351302064c2f88119825a03ee30889ba817b0e9c1d5802d11da04241d68981074228d41c683e907be18842b3858b0afe16342ac8a45147e252419b80fb00fa02f4868812f00a6015c3d88a390f0223cc521867b0d6a111c25840fb817e05bc3dd87af10a606b44dd40bf828206aa05ec3a7075616344a4858b148a0cdc3ba857f147e0eb44c085590ace18840d983a1146a0f9c1c683e907be01f407d80bd017e04640a3c14702dd04663dd87bf208e1ebc1ee885510a60ec42fc89bb1452029451d40fb8b1a252400a8a190026162c52283370afe28fc2ac856702e61edc3dd87bd0fea1ebc3c0812b21de04645218a330cc24e1c110931f1452075434583b105620a0a016c3ad07560e9c4c081b3074228d41c683e907be00b44a480fb0c42159c2c5857f0ab2291451f8775066e05b400980d901ae014c0b987bb0f7e1f043d788531376026c04e8a2914760ec41ec85f907ba290c30e82af09de286451c86610cf6483a0b6c3370f5a051e0a08145035226ea07dc3a7075600b44a48109075a26041d0838d07d20f9407d911301b201f4009802f14320ccc0a380ef02da03da0a3ca351302064c3d6816f0ade1edc51f87c3028d064e0a2814d13761814520416d87560e9c1f480fb01b200bc50c802d12920ccc08483e50be20eac1d383e90a7e422420090c70d8a1d3c36d8a390d6a291452187750cae15ec27c81b5032503ee08483e5074e0eac016894900a603ec0098025005e031c50c8333213e0eac1d3838d075a260443c8a3d074228d41ef81ab02e21edc3e1816d034a26ea0b6c5f107560e841d38a350766067408b880c81f704241f285f1074e0eac0168949075a26041d08a3507ce0e341f483df01ae00f4804800b012a003403c907d137642345198145076603dc07d41478be228d430585ff1376051c096c3b3033d00b61f3802d209904261d683ab074e26041d08a3507ce0e341f486270bd61d342f385e1147229040a6812d0f761ef482387af0f0204240b6802d021a04fa0b6c981147a25240b680d901ae00f403c416d802600bc42f8a188213260451c816d148228f40d9807b11da015c27d844d021225245e28aab0aea21542cd8bc0889b41340098031018a0adc50c416d81de03dc09f844d002600b450c88ed00ae13ec15b80c4825b05c40b7805701de03dc476802d027d03f609683ab074e113c0b68a3b074228d41d983ad130205140d9838d0f8a411c0b8816f0c1a13cc51b855907ca17ac2f38a39147a015c07e88ec8ab316142c680f689e70e3409683ab07420e9c51a83ad130205143e2904702e2014c3c2844f02da28ec3ba81b307d215dc30e84ff09ee13f44768a39148603542f5867b0d62135c256412d87560e9c227816d14760e8451a83b3075a26040a283e90b8e185c2ea85d90b9e28f451c8a410c0224941f28a3f0b1216144a48a37022e0cdc0ce87c70f5e04b4009801711da036406b8067216d113e1d583a1074e28d41d983ad130205141ef86230c5a113c2ec85cf1472290425a850f0a1a) (ReplayFast.packedGroup 6 0xe9c1d583a1146a00b405e80f701f226040618a3d0baa13b431480fb017e05bc3dd87bd0efe211c41b80fd1486042451d85031472015c1fb84850a5614b4240866f0d8a16640b68752821300b431183a707560f9c1ef85f90bea17f451f8a4113761cac39e92f50eda291451986e5065a0d5207ec38d075a0eac1d38981017a28f42ea83a1005a03dc1ef8a3501f602fc0b787bd106e1eec42383e701f2030c283850d147628e42fa805707ee2904242852d0e5619bc362897881f70f7c1c683e7075a0e9c1d583a1146a00b405e80f701f2185431184ed0c5226040d9807d01f628ec2fc85f5147e2904395873d257a1dbc5228a330d160cb41d780fd148614343488a39118e28a402b85c10562050444540fd8576195482240fb8a06141c51c8a4300ae4a1c87f40f99302030c51e85d50c4613b40d980f914861ddc08c40f98166260451e85d509da14442868a37147201ec1fb80571126101455940f787ce260431680c581de04ec07b40c3947a15cc2b48a450e7a28fa05ec02d075a0eac1d3898103660e8451a83e7071a02f452185110a2a143451b88ed1472030c30d85770ad615e45228a3f12921b6c2d38247241228cc50c80ef075e0adc1948e2281870eb41d583a7130200b405e8a430a1a28e42ec8507147614544768511146e188c27681b3071a030c07790ff0f7a1f043c080c50c3a1e9c2fa85fd147e29044dd872b02b103161d683ab074e260401680bd1486143451c851511da015c2888a3709da1dd41ed8a45018a1b6c12380191431030e1d583a7005a02f4521850d0a2218b43149432817b00b431684ed075a0eac1d3898103660e8451a83e70eee02f452085cf0186143c285850311da28dc51d85f501f228fc3d3856b081e1f0442b90d7104603bc07d842d085e0fd432a89a10db6291207dc013002e04fc4a440f987560e9c05e8a41005a030c2818a3b0bea142c51b850f11da0e8451a83ad1302173c3bb862d0c4613b431481b307be03e486b80ef01f629142bb86550f0621d42b2868b0ede1d242a040fb805a18b41f386f1066903e61d583a7017a290401680c30a0628ec2fa850b146e0eb44c085cf0eee13b40d983e707be411c42a85770e7a2912061c3ab07420e9c51a83ad130202f4520814d0b9e00b4276838d07be28e406185f30bea17dc51f8a3b1376142428288ed146e015c15d817125121ef403e8781222a031400b894881870eac1d380c3148a0f7c1f383a707560e8451a83ad130200b427686230c5a1ddc05e8a41089e26ec07c86290daa150207cc5cf036603bc86b904710aa15dc2b6857b146e28fc4a490d5222a48f400140c3805a18b41f386ef066902f6395802d0c4618a406186d5017a1d4a061c6d507561a6401686290d0e1d4a05ec4890b7500b61d583a7075a260401685cf1482176451c85d5147a0f7c30189270b0a161c2c48a37148a252405e8a430cf604b205ec33707be0eac1d383ad1302173c52086030e561dbc3b686e50d16175451e86190caa0d5444688710d3a19bc36a8978805b0eb41d583a713020e8451a83e7071a0f7c0168a37017a042407c8a4301fa030c1f2874d0bce1d442f0876f0e3a29043458a450caa05a407d8a3a81870eac1d3802d146e03e452184fd017a0eb44c083a1071a0fa41ef811f0b02163c51f894906621cac061411f87560e9c08f8a3d0ace00b451b80f9148613f405e8109075a26040d983df148a19540a387830c3a202c44788750f8221340b98a3f03261dbc3b6868b0dca1a841eb870883270eb41d583a713020e8451a871f0e5629040a6851682e70eb41d583a713020e8451a83df0b0603dc86b817302db1cac520414787560e9c05e83ad07420f7c0a3868b0ede1dc43958a410be617d42fb8a3f147626ec2ad84e109d206a40248162828f0eac1d3802d146e03e45218a450caa047c05e8109075a0e841c683e907be051c51f858302e61cac52085f502d905ce37d876c828f0eac1d38a37148a19541d6898103660e341ef85f30bf217ec5208a3b13761cac14b876f0d2a28a415983b50dfa28ca08fc3ab074e00b451b80f9148613f405e83df1262161c08f8589147e291439589490caa1dbc3b6868b0dca4a0c3ee82b30bf228a434a8a3a823318743e0814681fb03f405e83df0e521dba07ec02d017a04642f083e501fa0f7c3a593a50e1e1db207ec02d017a03e408c83df01f9046608c864907560e9c520817302d31a2c1d583a7005a28dc07c8a4309fa02f41d68981074228d41f383e50bd6179c51c8a3d07ee15c434a8a2902d221d43df880121ae10c407780f7002604fa0b9c3ab07420e9c1d6811909661a2c324802d01f202f4084838d07d20f7c08f816d0b1e19920b6ca3d0ace28d44c08a41029a28dc52184fd0366252407b833121ae28fc3de90470b0221c442a8a450aca05a42fb887311da004c2aa411f87560e9c0168a3701f2290c27e80bd075a26041d0838d07d20f7c498811e82331a2c32483ab074e00b451b80f9148613f405e8109075a26041d08a35071a0fa41ef8a3b023203f452080fb0bce24c41f2811f947e1624198894882330f7c3a580c3274903f62f0872b0eda0ee43a940fb947a15c427e81b3029a17d43c1861d10ea1f0432c856521ae05c450c88ed01ee014c015943881f302f408483ab074e00b451b83ad1302)) (q (ReplayFast.packedGroup 6 0x149c2948f1681ab035406982cb0f45202e68c87cb81ce32fa19bc4d714f5030619b80c08bf3142c87684aa881f17e4207455781ca3d2a2a9c9bf0aa63acc2a88ec28aa7154c2ab8eaa8ad737541898d8e89e303b46b9436581da35320cec19d0f960d92239c4732089103e2b5840f09e22124405488b944e23a400b8944910f0ef42ca487b9c2603b40708cc890f30b24359487387961652438c5df0bfe0f92435c86b116e22bc04288b290bf2ddc6ab8ddd03f236aa42cc0e31c6d15ee65c80dd1a6904ae0718e38818303042bd90db025504062258b3924020864080803a90ab05dc1b4815c90a70c7418c83cc909b039c6a8484b891e421c58d4847891e4aec38284fc8a0b012400688b089fb102c203850510f906ee776804f037606fc9e58705257606e427e85dd1209210e01d834327b520ee6ae883781da359236ec9e90dba4912412cbcb104311dc1c0480d934a071c20987d7108649221bbc37707991f760708cac8f93419423d80b510561e4489f47c78b0e015a3e2c005007a031c58447c393ee023c9ad47c1801e07a2078c219089603c23dec17520f51eee0768c6e8f6f10dc332858711d51ec626684c310fa10c4318840a8cbf10dc32f47af81ce2f3a055c0a9142202aa3d6c7911022018c1ff816727811e9e12291768f1b0f2497947858f0a33046d485251ba51e163c18cb90a5236823c1c5270a4632ca3c0c6210c4e48fa3bfca9312c6005c48e477188ce11ac02685be8edf482c6b247519e8e1d360738d948e9736fc0728f348e9326444c78f048e8f33fc683852319f51cf6311862d0abd1cae24383e48e2f19ac166821c8dff119c4928422814f029c024889d098e4aea36dd43f03da4e5c52a46a182ea041234ec47f048a44f41ff469587c20f9c17683828d1f10241dc850d113919ee2ad92608cbf108420f865b92b2046232bc4212892107a052c60f014a265a32ac48710f918760c9846a8c37010c4f644c989b2132230cc5e507c9027e284809e8bd317a429e461784f2519481d417f82fe415a30ac1eb03a207a427981ce8bfb002c9bc45f5a0ba17d22fdc3bb078a05722fbca55079205722fac8d90be70bf41e645f18402179e18c81e6830f01ec3449093030d178601e91e08bb3084c0e745d586460f7c18345cf9dce171e0738d748b83038c6bd45bd81ce0384654459d81d603740718cb88b370bac2ca45998c5a41ca033c20f00cd163617689688af30ef439a4575808622ea2b9c39b122d15be300850307c915b612483cd07820f2c11c45698b161c6208cc607126d02464688b3921d24e342be85e50c0e25641f24067a46a001c22590c7006e143c85e809100ce04622acc47f048619e22aad1a9238a10dc2a3c607086114fe23f9310813f027c4c3452d824e48dc300849716360edc205858521020f92295c2bf043a0f841524517857e0a941f082208a2b08f411444fd899e18ba27dc4dd145e167434b44f5897611dc22c403983a200e49ed840889e7078c51044ef85960342276c04b04a627dc11b823503a64cac15f8a5489c324e492044c1868e088225cd05d249627e2242d32b127208d2227c0b50f1a007a15bc3dd01be03b4072863b0c6e18e431a8cb9056e35946ea8db11ba2287c84b8d7b213e1af45eb8dd706ba121418c86ff0842108c9e393bb084a12cc6df84571b42491c21a887d2096113a242d09f17ae287c6bd922d24e650fc13a829f03de08b43f287cf27c23534909905d079a0bf40bb9056890302d423d92b088af11dc80e444fa78e0f940bc8106889b039469a4431880e1024281887c885b4c8c93085030e8d0fde2f681068243048400e43dd81ca03a40768d3487b7278408543d98c8637721ebc47517b50ed60af92ed02c50ebe01f817520ee405c976815e874308f4451438d8c763ea20d2c04b046e08d41ba836b03490d561f483ed06090cc623f8330866b0d743bd4331848a42aa0fcc42b03f2430a196c04d0b724cda194cfe705c639ca15dce6505c63e7215bc6390c7636c40078d64856703b4123c0e51b7d06d67d586371f7906ae0658074834b0a141e64185830a041a0cfc583020d064e0ba940e82e7037c0b8c0ed02df039465c416d85824dc20b4c513004a035a0acc007117d051e1a3821c827f176c1cc8170825b18b42c0926109d1047e84782bd07be0aa208cc2c101a9042630084e681fb0e1418583bd046903ee3aa83ab268d03e61e5876c81ef1a0c9e28686818b0eec39a40c387420f3205fc349079902f61858385077a4912047c2cd0cc24c7a02bc447081100b61d583a7075a0f9c4c0802d0c5a02f406283ab074e00b402b88ed017a28f4287851514861ddc28483df071a0f9c1d08a35075a260406185d50c4613b431481b301ee18743e0816f21ae05040a280bf148226ec047846b0b7903de1d583a7005a015c47685091476144c51b851514860eb44c080bd147a175431184ed03660e8451a83e7071a0f7c2fc85f50bfa28fc52089bb0e561cf495e876f0eda2914519868b0dca0cb432a83af06aa411444382b3208e28a40b7809b017d015e05e802d074e0eac1d68981074228d41f3838d07be03dc07c861501f628dc28585050a2228e451d8a4300ae43fc2fc85f505761ef451f8a410f021cac39e90ef257a291403e8a33065a02fc1d7888a81f70f7c1c683e7075a) (q (ReplayFast.packedGroup 6 0x2ea46148c93016a036c1fd8d15102a041c3ca8af582ce017a229c6210bfe114c20e4ad98c762e0256bcd650c763732562c4cf087e23044e5c9cb0c7618dc76149cb9d7619147ee487186fa133c34b8ac501f11dc689e83fa88bf133c438846706fa11ac00093bb0bfe1dc42ee845f08163682438c45f099e21c49dd841d0002368423786030c6121c622f8da1037e2bf4304893688bf133c22f843f15ea123c7bb887126262b5a438c45f15ea123c2678489139621c4237804d15b1272e22f8af5091e10fc7bb857f13962b5e31d8e9e8927124c24483e494c3298456b836106ba383256bd0711c0d117e2678af508be11bc000804d083e4eec56b8afd8c1218c222fcaf506fa133c2ef8afd0b6a117c0df8abf0c620f9420e855b160703e43b6869707c6483a22fcaf508be3a7c5818b0b8c8a3dfa581c0e50d7e3c5a580c5b506fa1afc07c904895ff039478b4afd95ea2bee2ef8af986fa180c2df4af5899e11ac0268ad7099e119c1be846b00024eec2ff804d28312bc60718e3486fb2bc4267837d14f615ec1be8af1099e29ec06d8af38b3a3332578c4cf14f60df42de4aed81b63752574cd1b159a348a4ccc99919e52b9e07580e119952b960748ed495c703846774ae181c2266250ecb4d07f5262e07580e119a116ce4c585b31ef2149c7c245b38a4a28720a2c9bd028a447a2bad037242d0df6267837d08d6000420f84670b664eec2bf857495bb039c0758d2e95b3368456bc0e31c3d2b560718dd495a703946b24ad181d634fa567cd7b01ca3b524a2c9451af52b36291909124910df6267837d00864e42565c0e71b052b1e6c789db81c6384a377cecf18e209e474645ad971610f60738b6a87ef36440738f4286fb133c21e86ef107229ec1fb800106fa11bc2d6818490730d0c41c43f78dde10f42678a7b27762b1c4ed83f703091bfe07580ed1bdd1bbe2678009083e4eec2bf875f0aeb1d742b0443d899e15d41f386ef021604344138183087a412c004841f0a161d7c1f2443d899e209c2358467000216cc20f83e5087a412a377c4cf24520df420f8ac708ce1bfc2ee84330ddd2b265648f1701d63832564c0ed23e52b1e20f8401158d0df6267922906f915d6267857524522b241bec00106fa238c3774ac98aea133c20f8ac9037e100437f4ac98aea133c9dd8ac708ce16cc3ae9416958f48a42f286ef8d7214f22bac4cf14f6042c08688270aea06249ec85ed08cd10fe26792a90d4a2b1437780f90e524e4434180010912124c20f843f07c91bbe37786fb27751bbe2678ac5000211bc23588ef0dde4e92562c4cf0c12180c9dd800108dd2afe21b8abf08112b0e4f984069583423c13782c90d2d2afe26781bc957b1c4410d83ce957307fc10083cc85ff07fc10088d905fe0f3255bc23d205a44e255ac43711752ace7a68ab181ca375a557c0e31bad029e024848f10964f2c2059081014e15022d3c5a7067e15a42104a97847a11dc00c85148eef11d433c47759b72148c6d840198fda1f943cb88190f9e01841fd801903851dce3bb87730eea2a5a3c9c0b50f252ab6204944d080d02fe16280be8b7b03ac2de4aab95562fec3218bf09557191c3228c229553038c5eb4aa7847e453a1ebcbd107ae2f52552c0e717911e0600787809543039c5f04a9f82064cb254dc0e117792a4e0738bca95134a741e645e9821604149c185e89507401c23a913c94db4af49a2842294cb109c8924a5ba382409c1144a55a2021452522c47721ba4f82521c16720ad030e1de80c29483143c438402b868e00ac8254a3f84aa010411b4a3d80de457251dc50f01a528e62bf855e946f11fc122810f276925ce1f18972946b013c0cb88c709ae173414d92c7046a28ce08e80ac840f081c91a4a2f8326427a514c03f27dd289e215932080e701cc03a823b28d128860718df09433090c81e4547801e107c2a38420942314ec08549ed9cb627860728d4c937f0c5c1e649bb852e05740b285e32861268621284b3083926469e1846d09260f924c7c4d507c904de4b48136805b00b43aa49818922231a4bcc4d307c925ce1658b0892d710d464741a7a596069c307842292d30d1c9cc49639e8e254e31a8f428b4316847a685a51e6916862d085a31e81253e9ee897305ee413420449038cd64d6433248e7a6c2199200ac8e728ce240c00a895292930fb41f3827301fa08da4a2c0e31c151c06380841c9263156c20e49278d5a199a48ec585124d245e01e823906da0a1a3c0c5dd27061e02482c20524e523ce0078119a48e10e44768119083d23b61db91c68bef0f8c2fb47a38d8a1e8a096c58b0259175619c85d489f7003427d456d849e15b20c9c03f032523a600690a691af0004a0746e18dc2074a3c0c00f12d5085600582148adf1e042b748bf86ce504a062c33b018922ee26e925c8adf177c2b748b78b0a2992459c671259922be98588d691474abc251826502d6023c3434803850a4a7238ac20d0e2a199a017c513005e4b9a3e1d3750f8117661e6880f0bb10b963e18406855f08fc3eb87ed0386071c1158229065e0abc17182e50762200a347c4070d1e0ee4386862326c1227639e89249127144c069488f848a4702153c2a705824ab4155457d81c6364a0cfd11d204e071206ac57d033d00d606a80349093156c1f240d587ca160c06a47a38e8e) (ReplayFast.packedGroup 6 0x13423785b50b5e11ac2ad88dd2452209c500846308d10fe609080e707f1118e073812087f3118c1fc84cf11ba48a44138a01008611ac23788c102421c9c3bf80e110be32b2393c46307f2133c46e9229104e280402188c102421c9c3b7c0e119851c9e07086451959118e26783f9008611bc94f8af887f3048426783f908c611bc0268add0c63133c23780012776107c57e84668a0b039c6d6446387f204841be84cf0a0a117c4f784630c6243a456e46f581ce34ba318c37d0a0a117c2ff85bf0bba178c26788390c61117e26793bb08be00042358603091a156a318c5050b7a0482282c225099e141402685b50b5e2304235855b0c6210fc47784b1083a18b428685610d2e1d9437a82a5057e25ea318c1210ab60fe407386308dfb1bf49a146319abe15fe31d8da28ab7133c0df8abf0c620f9420e855b091e1c9a25ac0e708d3038465943f98242133c1fa83f9009a22c4460846f08d600242c985b50b5e11c407080ed01ce11a42bf876f109e12d46608acd0a921074477885f8c7632ea25ac505099e08941fc804d118211ac458800908de16d42d789710242038407380ed08d215fc3b7847107ea042c25a862d096210fc17083f50a360bcc35f864510bd12d626784b5083a1bec2b04971904e412c1f283e107da14347f04839821a20e4083476f88e2164c1fa8d6d0ede2f2c5b38cad07fe02d456688150a921e5420e805f096a22dc0b393f28aff048407380ed099e0fe402688c10afe1aec6ae457f87f2048407680e708d209e4267804d08d611c445880090d762dac5e780b52562364c21f851b8c763642234c4cf009a11bc2da846b118204842828c47189211a435d8c5688d311c42c98acd0a92107431d88ef18a50fe61be84cf02420fd422f89ef08d2000420f84250a920fe441e80ed01ce34b435d8d3c87f311a4267837d02420fd422f89ef0002107c21285050b26119c23880ed01ce151428d8d2d178e0fe42bf8d27126234a446786bf1a6e18dc69f49318c8a247635f8d3e8aff20548028971047a4654694446981d6048222fc37d099e4eec20e8001001211a4237846b0bbe16fc258843f08a504862bf84cf0242119c2378001083e142c9dd804308be0fd421f84b10c3e1beca0b457f899e0484233846f0002107c28593bb0086117c1fa837d123a133c090846708de000420f93bb0afe1824249491d8962187c37d8b028243133c0908001083e4eec2ff857f0ac2048402686bf0cc21e16074867381c6363a330c44d1c25160633093d68aeb073c98b8ac08aaf03945eb431388fe15d20fac47f0625048622f83f5099e11ac2ef8121245214f435b868110e21074286891c827b091411f8c008243117c0fa8121027a155c2c084cf08d6177c458800911820fd428287850b6a1dfc47784b1083a143434b852b0dea25ea2c0c5570242133c458800911820df443886ad0ce610742ff85610b021db41f0821d0cd5248e784873b1e0919ce267846b0242180c4774557899e230433981211136155a485c6451e0d22f66e780e51e89155e0b686450aae375244dc4cf08d61e142da88ef0df610723c2c4cf15f611aa3bfc4cf0b6a237447789308ce704841be845f03ea133c23585df08e223042c983f50d761afc43886990a1a12c43bf85bf11de0f9420e88270a9228041fa889b0ce61e146738645117919ce1ff881510c219cc48586451d8a1cec760490b9baa22f606d8ae891373af43228fe28eff048435f88710d3207d4267846b08e2117c2ff85b5083a109433081cf04761dfc1898dce8eff2bc4189ca1707f504f609e83130e03133c23585df06fa2c042df4313827a133c46085b50d7e0c4c09586450ad7038c6fd43139136359209ec603099e230409e816da3e2359209ec4cf024211ac477841d06fa07d49a486490bbe22c4004845f0a0a05b46eb8c5116e2373c6c78701062615ac35b855b1ba622041f28a410e762f5c09e877f016a14a445e86f50182248a380c37d03ea373c267846b26920484380889b8c8a3752380c8b100122dc42828c5106fa375c267846b11de107435b855b1ba62204520873b17ae02d4380890a82db133c090846b11de177c0fa85930a0a252c267841d08d611c4458800908be05b43cb881901ca2e2c1ff872308be11c41fa86b70ab63d2444083e50f46302409e8107016a2bd20b6c37d01ca226c7a68f4502da1c8e3228f4a82db1adc7a4873b0e4504860fa84cf08d6230456b81210c0605b256cc0db1a2905b60b6872786fa133c581416d8d7e03947a14121899e2304458800915b2117c26788c111620024235847115ae07d42ef83f50a0a10ac9938813102a1e2444b863b1cea038c6fd8b150d2e21c41e5816d17e62c3c05a812082db14142da8997099e23041be8ec51162002423585931102156c20e816d161a1c9c1a6815d00e2499a586c32b16192c5688c850d15ee12c4586c7bd158b036c67141f5899e11ac23888b10012230422f83f50a0a48dc21f848908a6124c562855b083a10945868d6518a22dc45eb8dcd03ea02d498c9326961b133c235845f07ea22c4004843f0912114c2498ac50ab610742128827246e11c42828b0d162a039435f8b8a962b117c267846b08e222c44608b15161e18ec73a4b158c762fca587d327102a1e544098789016a289c06d805f03ea338c0b38106961b)))) (q (q (ReplayFast.packedGroup 6 0x3ac3764bff9ba61adc6ea4bfb8c8234625f8c0eb0ce52ef60758bbc97d30a9c11a4be58c5a042c0dd857e97b71914320863b1fe506f63d881bc978f09e488e438d8c8a0e325e2c49124c6066c1f88406814f012442380a6977b1b043c24b79801243325b9c24526752d2e0718dd0969303a47934b2581c636c258fc47b08b5251e338894695e34c8c32b86070c5a139a272c00f0aa9113625184e48103020457880ed08992bc635f884895af1be48aa408181022b5c578864315d12c5e0618b038d4a1a1256bce39169202065818b1701022b5c5288b7895af020458b8b4b14a3003c32f491b89464a82040cad7164a020237ac8352809020656b80810c862bc2040cad7163e2ba456b86f501022b5c5bc8af081032b5c5b98b170102246a520c20f260e11049c6922f0cd1246e578891b001e2ef4503ca6d1419246e4bc80e71a562d3469c4581801e22ec8ab858122bd020604087c715ad020656b8b73162e003c0408a41177a2bc20d3c2f105bd020656b8af112f22c5c56b8b730d760d640078bc50c7a44340d38a510572146406b80e70a8a34ac6a08d3d0b3e148c1c08471281a4a84503891b0476020403f9020978b08545dec63d14a52de631b918296e72afc56b4b1fa2e22b5e58f8ad696d338a431c863f1c752b5e56b8e39169718dc7194ad795ae38e45a4c6431c4d2b5e56b8df1162e25e471c8e1f169238d45a68e0b1696003c4648295127619c4020930703de31845f28a3716f12d360079120969338e40078b4914822d2a5a4ce0b0cc238e400786bb14da2d225a5c63d1c6d2d260079155047608f45f2863d1c6e1a945a3d2a325ae1a14113c22705bd2d1610793b2949b146414a87330ec229341198257079929065208a0c968708ac5a0d24d0e492cee31f8dfe966f12cc8284b33a81a102a598c7cf12852cb62cf87249647003432f4b1796462c5c592c6bf0f8d26ce12289b303852c8e58f8b1696430b849ce92d6963f1afc3304b1d90320aba58cc23f04f2447481391c0962f2c5c8788dfa962f19145814b15869a0b7a587c409274a4b1429891ee961b4ee481287b723dd0466004811896072bc471c4b01a58a47b49d24afd8c7638f257dd34525512be623b915295eb11d48fe4af181ce34fa574c0e71a612b7655f8ad78d8219823e3c0ed0f8d2b360768e14957f03b436087c694af0b840cf4a41852a285e37e92a893df1834271442d885a101a4c7c30121da4134508498786021fa429d9102928f1a949d7876312b2138a476c20f08824b12214d2c508520f3a210c30121da00c450840938872002421088ed0aba24da032c219271a01948978947012650424bdc3e720ad12a62f584a892f338c40738d3288930bdc99440d98892036230cc5030c3125c62f6806b031108261e682090649052e0a589711f9612dc7d24971897a12ec7c749318c8e344a495c0e11a110e7e1cf8164924b0f8c1f4838291df0e6c1c148b596e6039c5d4476b8c1a1daa458c35d04f2318a44dc0ed1d8521c611f823d181921263e38e12904f3a440758df48f8f039c69647878b3e169470946fd8c1a1bf23bfc26525411d663c3808a8e7f2e045d481f316f913161f482aa88cf119c26289788a23144458d44c7898e263a140c68b05011cae58d86ae8503295c140892a8a83187c31085408e4f1e6c1f883d08e033d0439d8f388907143c4c343a789061d641d381d28ab7156c7688ca31c11156e380855b06c23cca380ce0f06ba38ba340c3a304dd07f69a981fc8c631afc7cf457f8f8e10fa2adc35f06b63be228dc3e304e5133e2678c2b047a39c2267c243027a2faa258c2c521d5122664b80b5175911a639a873e88c750741e6445f8936101a229c6290c5a15042198408888b1574424443f886e239a06cc44507c902ae05580d9244a0f8c90e4419891a1caa1fcc04d118a11aa1dccba5016a32321bec1b9091e06fc492846708322c6a0fcc25303a5042e09080e7099e0ee489b804f1192048407680eb021616d469689311a51042e0fc810b024203b407084cf077244dc2c9879b0bbe11c4027845f07ea0df42df88ef0e0210746588549159a365c35b88710ac21a042868827140212c20fcc12101da133c1dc9137009e232430187010a363572085c12101da038426783b9226e1e6c2ef847121a6002422f83f506fa10fc24486a308a60f942df9229104e156c5b58cb11b22351408582e103f10ee61fc8463099e048422f83b9253e22d400480e1195e11a46c180ed0d7635ca234c3f50d8a213c41c80eb02ea34aa1dcc469009a22c4004845f07f204841dc86310856039c2bf8d7c8c63039c5b4457f88d2133c026846f0b5e16d4235845f07ea10fc47784b1083a18b444d85608773133c234804d08d611bc2d785b50b26230422f83f507f204842bf8631087e23bc258841d0c5a14342a48561077220f4565463181ce35f22bfc0e70c76356a234c12101ce04841fc80eb1a55117e090837d099e11a42bf81bf24c618c422f85ff124a16fc20485e3087220e42de457f87f215fc090846901d6381a2bfc46906fa133c89b8603282911a609080e708d1156e267804d08d61afc9df867f10e111a623484cf009a11bc2d7846b0b6a156c4608d5f0e4e12c421f857e8e4f133c026846f0b5e11ac2da855b0242143443886bf01da3622234c121099e) (ReplayFast.packedGroup 6 0x160c3138034a3db07241194a198d3628628f2cebd0c763f5a7ecc6410c763f6273ec6f12749392673e8e490c6e392a8f1d1e30c7a18d47ee49e781c6359246ac8d513cd478e93b8fe88f0b03ac3c2512f88aa43aa764d12f1d923b2a8f0c3610ef53ba611f90e49dcb3b940858ee89c87090c1228e42a38f18d45c84dc388fe370a764c63d225e3b2207cc0f925511dae970876b084535f631b8d7ca3733a1431b8e8aa35319046ca49e7a5ba3d424e3cd990c6e364246ac63d0c6a3d52265c00d0995131631a8b8c877b1a1c34183ab04d103f6027941b24ce0ef426280fc8107271c4f3808311a91cbe397917aa34f25a482544a989521a128d2c0e912f1139e00784e726253f2e31e86371f95130e02791228877130c21d9322a33f49541fe519da43e332a8cbc5690ccd3fe631e8dc488bf10cc22f4c5d8596279257ed43d0799139e9e384e726d10d6e3228afc829b191431d8ff880c70d3423b940500c6164c0b3814d02c60d6c62e518d83a2513c0e942e584a60b944fb8685059a4b3a8c3d17b0219460e3528b0ca2f7074491881d2a2ef0bdc0e8517184be05a28aec63b0c8a3d5273ec6450c7639f27fbc6450c763fda6ecc6410c7637628abc6450c76377289ec6450c82379a89cc73b0eed378631e8de0a20f0dec02588950cba22fc9c74207879a0a341034e03a20e380a897c6350c6e3b322bec57d1c2d44b614f8ab88be717cc0e951278c6e36aa890c63718b1447e74986371d31445e832847b242e020c89f50b58c6a4ad2273c62109cd2c3e1b08a90953f1934327801e934320d440d845913420fea458c6a525421a0c131875680cb0024032800286b70d6c45849a9a89626a22bbc577216914961fa85248e7f070439f4209867608224b9d0ed161d1c9e3938406828b059c0a244cf844a133a2bfc62d0afd25b6247940a857f0afc4b9472b807e4cca2fbc3e10bed0d061a383408bd7121c2054507a63e1caa1d3c5eb074d11862838460825b1884096480d8bfe25b21c6c64707191f1e07587c6884310849fb4689891e1a22397c3a5153d16ae1a485aa8767148c40641b383661cba0cec3b3033944560718a1f0101444e6cc863d1b29442e90a847123b5441e0718d70a20735bc31e8d6aa20318f46ab50ffa13e2f8287ec63d1b5523ee1ae823d11f543d631e8d6e987b0d740728d7094ab312406d8c3c948311dc52291f514a923b64768a40932b188c4ca44cb8996471a878c2fb14d543be0728db2a1d703a404050e7847a0d6c8a750dd8d7a3d2a86dc0e30101435e3228d98a1ab18ec78c50d1948a2f3a861d09d1cb142de322863b1f9942a635e8f208f47190479d474781da037c6884353a73e4eb41a945258e8e1e8c2928f48a14f190479650a181da2afa84cc0ed1ddd424e51480950f7942460738b74a10f346483fc0db1ba12d860708b608f9703843e5507581da414a839c0ed1a1d41c680b8a45181141565b180db16e12d7e07080e716bd414e0728da0a08f367478b503799463b5281ac0ed1e2940ce02285b70346057a818c2b31a59409e290926ca01f2ef40b78fe1977a3e9667f8f8581b6363a7b8c0df1e693be60768efa9de7039c5e64bc19de62f02775ceeb19e532be0708cae9de7036c5eb4d0d9a1a036c6d04eeb81b635ea657c0e7195d367e0738d9e9af3039c6bc4ee381c232de0738cb69d73039c6d74e7b9e8e302413d8477047a3f6a72cc0eb0101245e006855486ef0db41bb89169c9f4abc2518443254d38ee07280ed1c6b0adc6e64d519aa238c607686450d7a38be0728dd49c530b848564e2381da47e270fc0e51b9938463228fc6821f11dc08781c29c1b4e3c0b24025a55e128c01280749c130dfc9209077145216dc4cb4e0781c234026ffc8ab0d42128c9e74df18c7637be0738d909b5b11dc8fa4d7f81ce37026a8c6c10e4619140a7c0e7029d351635e8ede9a8319043a64d3d81ce364a69cc89118e934de35e8d358c8a19047b04d3381ce3602697c0e71afd34b66958f34829305242144d2b81ce36320aac3e906aa50920a8c091089643b47ce414f8d821af46cc408d84f20554817808d029e054481941558fce20b481d815508b9349e0748f348e7f07540f8873e817f4b1405f93a49a3f4f4c3c793269a27111c9fd4d0f81ca2dc2684c6471a0f19047cd4cfb8c822eb20b7c0df02dd33be3228f9e99a31af4618488f848a043c44747238d7a1c8a19bc647066e3344090c0e51b620484676c6411ba133463608cd119af191c7934cd1824233363208f46957f03946bd43378c8e0cdc55f86c114f616e48eb84cd075e2ef22c8c3fb07fe10942908590865b38ac19680710b2d332e707810b1c31332672c8cc781ca352219bc6c1066e1ffa659c0ed18c3039c6ca86351b210cde3238336977b03b407080e7196113c607384f0866f31845de86c114f6134419b8cab8c8232a60768f2c991f03b47684c6381ce35da5dec647177a318442880ed18c531863238c6093f749041e589fa98c303b46308abe98d31b046ce4c619c5611c40268c690d82477408580e71892448c6304c6994f601342dc8c69099a323c3608ca381ce35ca647c37f2482265c0b24c6981ce1b046c54abf977a2afa631c6c11c1d31866308641181d318611e86411722043c8e04c5781c233b2611c4b3011506f60de88ea981b)) (q (ReplayFast.packedGroup 6 0x18fc943528981c2039c3218cc2a32f465c33452878c863fa2942c63d1a354a0e5de9086a4ef039c6f3526d81ce366a92ec63d1f3d49660768f30a4ab039c0708cb4a49f039c6c3523d977a47ea058c00b016148ce5a28f269f5318f431a8fa8a44f2ef45a28fa48a5f302455b8ed4880714bc20147138e261c3e316870f088e239a90fc6391e85486e06d80e519fd45360738daa95ff2bfc6d04d019a2a26fe0768d0089a3003c315941d277e18bc1428033014a42944ae89be81570034268804921be43340555133800e43320d4c62303511f0e00787c3059a4722897c6f91cd90ede93183b709d1178e2f185baa20301343c0800f037e10dc8ea91c5087e1334096856107ca106435b85af080650a41da478186fa4f2c3c081b8a1ab11fc50e4e5f9c8a397a746c49b12a9146e28d83849a3f039c68f4e7d81ce4402153c259092e491415380769cf741249f193be9cbf03f49f1827324ca0f8c1c24e5d8c4e18842dd4e5793f60f72722c04f07be0fa4155930e8e271c4c3614e358f3644dc2da84189aab35547234d57809a42f2606cc0d0101317e0738c5e9aab19144d04d538d76355268fc6431aad343e3ff89ec8ddb1bb40404c5f8d82317a685c00b21390d9607283648e2718b4223871311cd334e669863f1cbe03946a94ced89aa13f2669c6bf19a53396178905699b339cc31e8e7699a7319c31f917298cf190c73b4c0386e60b7a4d1d1731ce5201e4d180e1100d2ffe2488a2f24c52cc689a8e5a864b41249df829927c616341f3832521492a2649c8a888e0b123c9e587050b7e238c2054b13943645847324b1181ce352a569c0e71aad278635f8d5693431afc73b494381c23362479c0e119a5201e06d8d4c898f0124263849308d5128600092bb1096106c58d417b807e12840bd47fd81da1be23cec63d1e151dee90d8ce48df3107c4f045818002197a20fcb450b02107c21b80e501be1be43bd8cb9080e23ac29885e50f0b132437d90408ef70b4421b8d510d8643b465c441f80c623a40728c510b021154168841f00c62d1437c80e516e203a404090530c8a375406f80e50d6e07c46a8845505a2107c6e98dd719720b8c4a187d7205a20643bd8bd708ee28dc99889a11b9e109473e477b91d21fec395823b04b2373c23a93b08df31604312c0e519d916065a2858114a22b4a254c6a509524a8230bc0b50c491606569858100c603948a68c508b032b4c3c2806308aa43ac2c0905283af11dc68f406380c627820cfc49b10f9018e22a82d1083e1be455f8063033e2b4c68781f101ca075c169c23d17ad075e6a880e5229e0d746eb419f81ca359480b8d51168a343c6288dd7086e07c413c835d255e185c6e782d3033d018e55f86f90f0a1e7456981f11aa203943fe8bd7047a043c9f081d7152e1dec3eb8001001a1e5c80c80628ffb3e0419a8c168f3b1be455f878501ca35943228d51202e31446eb827924b62ffc3f282e316611e1622a82d1083e343a37cc6f9168a13940b746f9957e003c89786f901ca414c5208bd68df3003c84f423186d608c2312ca37048a07bc33b91d10d32489a2c0ca1f0096189413a858101ca374425d8bd7016a13d43ce808a8b03003c87c444181ca373a10ac2150b01056671a81591a5907ce37c910c82b304640f981591c6a11040328df08883019413dc63b1e8507ce3c28e3501020564004909f03e61ff4403827b0f5e1ffc9c684b308ee116441587910882002411e8a4500c207bc538427ba71a12cc11281d51cae300c6a8823d1e46167c81086ef04f647a478e48078012435440381d70c763972403c009213e18ec60547fd9c6a05643c2808103e6487c651436381c2342a0f9c009213e3c5c72d8c0908ee487c76a823d03e63d0c9c6915309661fb473d919523d231d20acc1591c6a23cc47f415986c6056471a921323590d8e3c2808106c6011489146539e3218d478e4363a46600243c28081213e056471a8013247a3a345898b1118ce39145f7823d148a11dc8a987d70fda071c28a822b065e09dc13e838f100e44cc3fe83630b3e194c80f523d8012427c6ce87af14821ffa190c23d08ee0c82919d23d24654936607923f8c6a302a91ec785246b487c040523382b238d465141599c6a3a4478b92131c6a1e14709800902b2489684f8c0896e718d47a341599c6a396c004815914823b520acc4771c6a396c3c28e130012287c7a3915310ce48947a586f902b23d0c5b98f44a44b38d48c3c63d1e8d38d6159841f81da38d40488b44806b10e40049247006a107a71ac0ed1c6939e618091869c6b38d473c80650c76387a73cd22520ea38d49198d510aae11dc31d92351cf239bc1ae938d0966496413c827b18ca47a473952358012075e23b91f50a2a075c52241f383e62912919c785001248c684f8080a44b03b41ee8abf243f012c8914e359c6a48760768ad291a300244688441271a00d630386570c5a00d290dc63719d148360768dfaa41708f41154e3581da38d261cc6350c6e30e2211c635084538d690586f9168b039471a46f991a2267c37c8b44a417484c88692c3221a414c9098785010200249058a410012427c15b8c28a417482450f91e2a4133c1c787c6371dfd0566025869f02b21892211c6371e1d02a602284230152068ca0b51f39c8e394450f8e72a3df30a431b8c30806b) (q (ReplayFast.packedGroup 6 0x395e9368f4c9c5f4f4c05a875885670acc49ec0ed1279383e35280f685670acc4dbc0ed25d50ace15989b702162afe07280ed1ba126de0078e3b03e626dc0768abf194203945b890cd07ba2f5c0eb847108fe0fe46e74abf8c7a38ba4dbce3b01be03b4829810b001e15548808af28e27042c0078581086e1e0438986568ffb06fc9238445091a43a2159c7fd056603b43a18abe850b003c31784cd0c560a14148804f087632841c591a707ca26dc1e6469b8d3623f236ac48f0372408c36a940a97cf003c866863521462f9a031c0631a1d2b760758e0e95874774793410988e22b0a031c10900c63c9c084806323b9276e35e8f3082131ae408448c988fe2322084c0631a72276c22a8109001e018c56e8e571f5229046048e4f9b1e427c86d4add8d7a276c22a806302122b74075808101ce003c84f800f1b1229045e74add93b61154031810915ba393c8c1819c9c9f039c4e34add801e197c22a800f01d6020484f8add1eb618dc7a74add88aa0564007824114c62e5460987970f4d276e0318add1e6a363c7e889da95bb018c56e810b1a552b7603186bd15b9315e0738d9695bb039c8894a4d809a448a51bc20f0852267a50ccf970c6e3e7a483c03f255e128c7278447081605d4a14406380c6388a464c27f1431203645585890d41139e23f907883af08f400c91ba80c7042411280ed00c6091c7e883dc833b003c2aa91d5238a114c9ff4109833a0424793819d23ba04260ce8907206e34e462b8159001e075c0848f17225e2e2c2738f47119224ec526804103de3d1451b8c0889cf1af431e8f4a8213315c56e86bd18ae03ac040837f2482012c007880d26264f1c05281092605075e62b8159001e139c78b912f1e863cd45c581d721f23022273c6bd18ae056400780eb0102012c920837f143e139c406c78d02ca2034a0b85610c5a042262bc9fb158f1f1c5634907801e06744838ed51fe6315c76b4ff38c6e351262bc55518ad3f4600790b0920f241c72bca5121ba331e31b8f4295bb287c72c4907801e1d0c43dc0eb214602023a1c00f21a516762ce887a833b06743a18cc71cae12fe076912e833b067425f8907001e03b436b90cd1801241e0ce84bf2131165e2dc8a7b02be183c1da44bf9c4603b400790f90df2395c613419da14203a407280ed1b62130c35c8e570df2003c029871f15ba2e946468fc52482165c1bf8a1f016a0b8c13a8291050a08ec0198fc3038e03443e887d7120e40bc3cb808b010e017425f83910339130e26181589f9711dc3d64aaf8dfa1a5a10ac6430c723c320d4c21503523cc210ac6430c7a3cb2092c1250d82049435e8aaf10a24d2410a92bb0df23ede8c38f4a8e733d242928cff05ce426c39c86ce9f533dcc37c8f169ea303b46954f0b9f963f4431e86351f993c267a186391e4d2b360758acc955f04943608aae9a4f1afc6ea4b25964a389a68bc0e71b7531b60738db487b3039c1ec4b4981ce378a572c23f0cf12abe9a48aaf1e4e2b94584c6431e952abe9a491f9024a1af45574aed9b9e036c68b4ae58d7a0492557d34901ca4af2554c0e51ba506be55b8477035d283e99d927b2445277e31c86431ea921fe31f874c90f318fc76d47ef9f5221fc7db47c58c7218fc785476b8c7e3fca344c68910f2408a376c6390c7e3d420d4c63f1ec105fe25190c8824b002c6859349024a08540bf81a90102349c37c86728daf3b5437c8efa85433f2437c8f4c83531afc3b5417f98da0496685800b024a011c87c91290dae402ca1781a8824b342c9a490bb01021704685934921760204376800b15da04943e282a12636457c0f78a0f063605fc55791e115511f163e28eef0c7e3c0a3e2caaf0016049480483610526306c71287ee824b002c092900922be07bc3e28ae523c247fa3e2cf091866439c7a641258016402409245a181d21682092c7c515ca2d248ff836124161fb480c80e91e8e049479a47c581d23d32376cd0b269242ec37642bfa4ba3e6a149c6bf250d05fe01e87c5057e0f34178817e8353011c149800b1612277ca1c81a922554d2685d8d0b1cb14d1e0738dc88fdf1fbc90553458c7a3c0a9a1c63d1f854d067bf863d1ef52f8e6e58d8714822f8a6a9c3811aa54cfe3218f06a66f190c61853338c863dfa89dc59f047a44eca0243d98c720f62993c0e70c8636aa98cc0e71b6d4c463218be0a5ef190c6f350fd81ce43f46d352f38016427a976ca4118114bae37c8246a25f44bc72d52e18c7e3d1a96fc63f1ba14b766698e648deb039c6cd8bcf1b1a4b742cf86f4a5bb35cc55b8bcea59b190c7b05289834616ea942c383073625ea7d4c63f1f513dc6076874c9bd3039c6f44aeda51208549668f7115da346435f928495db4a2410a92cd20fe3dc496686bf0c7a2bb27b8d2cd1ee24b6690d8cb89ee33dc494492cd0df23e127b8d2cd1ee2214494452cda5122ef410a80e101ce1afc65f863d19854a269449294a597039c6de52b981ce4ae295fcbbd1dd54ae63218d84a5174a2c31c8dcca5134a2435f900ea5134a2495c92bd8c86375295dcfc30c7a3f1a95cc0db256b190c68d4cc581c2039c66252ad8bbe16ea3b7c0e70edd4a7e0718e2c96972d2c71b529d9ba203947a35295a53a039c94a529d996a03846d8529581b63442948c0db1a354a2e31c8ad89fe7190c31c8ff2a50f) (ReplayFast.packedGroup 6 0x187c1da42cb85961ef20ddc9d5144900b649e871300be06ec07280ed005a12dc6d0863f05a637445b884270dea4074238803f01da037c0728b451972373c0ba926f0d4a4a9c13386830c461cb41da42d3896e2dc4213845717ad00b607680e5005a36fa0ddc05f005a1c4c0a0844101ca03b43d38dbf03762d1432189071baa373c35e87ba837712dc171863f101206ec31c88710b961f5c16981c68b971e8480c845908ba11c42e587cd185a30ac5998c288f9b02d41be87cc90e3497c3e48c3290130b8c40487d70c86071c11e8cd09013202438f84b70f42406422c845d08e2172c3e688710d7a21ec6168639032230a243dc0b50c862eba438cc2b016a2eaa3e6c08b011209f43e64809847e071c3eb87d30f2e4064802911717ad110638987a705c6110407280df01da2d146bd8cb9120e38240ba8dcf1bae055c39d872b047609540e382cd0faa14844e9444180be00b4389844101ca03b46df8d7b00be12dc07680e5081a41cc5eb83031b9e202436189471689202696f805e88831af407280ed1af603b49208295250d04563218c58805b24f438981150f4e00b407280df01da11046eb925f1972373c3fed09f0f87125c159444185c6375c1be8bd683772d4c1be8bb0805b1e9c1718115005a1c4c02f80e501be03b46d084411af62dc421382e325be013414a8235037608ec65c90ab08e20aca220c0ed01ca35ec07680e5009a2dc421384410c7e374414a823512ea08ec8558b451b9e11c493f86a50eae1a0a220c33117ad0456389805f0b721e9c1718441022a42fc35e80e501be03b46e7889f069a41dc95a411585c638ac23880e501da1af45b89337047a0452220c9fb01da1af499f4195a6a60652016c93d005a017c3899073009a03b42208a090f4e0b8c31c87bb1fca3f5c1be814318551eee92f8ab08f4f03b45544441809a16e471593cb08e21244267844105c6071c3eb87970d7a45d499b44418d7a190c7f6402d80be1c4c839804d081a1e9c504802d01da31bc64c8c95193a021c171873b177209143dd89b4805b1c4c0268a0901da110402f871320e61e9c0268a0901da2aa417187c3124618e477f814304da300409e80b5005a2404523835501a11f0e171840d010e03945eb8245038e1f5c3cb91750f7711c439347a793f61eec02685b9279638ac248847101da3c046008f05027a45d417190e28e870d845a1453f8a7e20242ac471387ba2b1a37ac4b7084e451234dcf3d1e6a299478a42419e6a090486e401988fe006228dc51b0471194e29289328c5f18fc31c8c9e8c3b285c0f646179786458c83c44f5857212a2277cb7902b10fe64b583e480bf017c68743b78f4e11ec39d879710ce2b92166ca0127da22aa02fc05f059a2b0a1d0c59f13b90e2e29d90ed115643c4500437d874208f4814436388ee1e9c3cc86168607419491087a6859b017c7114187805e061a062c2951276283498480c504710ace021861c8447499483b8a290b6a265a0ddc2952612283449d80c524c90696395817b84d6278c4bd415787da0d5482b414397fe344c556902b088605ec84441398c6e3eea043c0430922498c85e90cd010e066c46b860102ae0edc14a9264810f010c2489263217a43340cd88d70c024e02031c24508fe018202fc2b31a720acc007808700be393c04381bb00bf021c02f82b3001e018c09c81a525da3cd209cc2b3010e017c0318139001e050c7d485551f49050e007822302850a1691091748447039c0708d89001e15548e28cfd177e12cc2cf823d228d050e1b18f22810f04e402f82b3001e018c0f98285171643340858f4704fe003c6048223047a02d41148f170fce1fb400c863d205e1e5c238847f1e96021c02e8f451942050c1fc8e12850b017c03182b3027207cc0078285219a042c007843d01ce0b346508bcf0f8e36540eb847108fe0fe46c942cd8216444a142c00f219a3674111c10b0876003c8ea871306fa10fc4388ad682730acc00781390c5e393c09c862f0377003c36a413980be0acc09c41a5844a003c37a4139827205640d28f4318122e2c0c7c0b5031d06960738bcf050a039c0ac80b51b22063e11e800f22d61f443e98789200a2a7c11482750f82088c27782cd058a23f209cc10b12c6042c630405f80be0acc69c405f856640dc09c818f0566003c0dd8e4f02b20acc5c5800f181229447d4805f1e8e287c339808080bf3cd423b80b5097613d431e882d10563d2c8178791071602248ba805f028608ec0d28080850b056421e41bb8ca604e60c782b3001e018c08581f30d363b545c58f4703763c5c31e8f4b19420a1435b8d8f19fe0c0c7a485250a860b9c09c469b85661d0c651462b81ce36620ddc43b021610dc8ea871303761bc4473418f9cae0acc00780630c561a6c36b90f902b20acc5c58f35001e018c60480b512a63d1c50f88b312760d64040878709de237c0c78d8e8d37018c159862b0d351b5607592308d37328c329c00f10f518ae3158f4302162dca315c62b0c5f003c866462b8ca618ac26180eb1aae3812315c10b20de042c21e924d001e18bc259862b04ea38bc6f7465382161a6c32987fd00691a6e085865302161f0c0df86d501a63f4434d8bfd181e03ac5f3469b82161f0c05a87431db63b5c76c826d048a1a6a7e8c10b238e2e3272bc2b300c6395a1b1c55506c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c212833f040e07dc3a792510d050e56396805e8483083c38683ce83ef083c4cf8a370de60f3a0a1c1f702d2007c003805f028609041ca8f171e8a3b5479a823f096e45021cac2411b3a039c6c9800701ce35cc531901915ea3632120c00704823c5c7a28ed52266302423f921f041e4c1c13a831325620abe2128a708483355c3e3414383ee007c003805f028618e431f8f43055e3d1a0a1c1f700be007c003824101d6039c04080c502850abe107893a8483013c85e41f780be05a400f81bb03ee03b40038247096e03946d08d7b2286373a0fbc1bb003e001c02f80ed0b96031487541bb803e355c1ee416982d2007c02f8067032318e41fb416981da007c0338b44827b04f42678f00829f128c957803f02fe05d484f815702d201d2016c4a31665007e016801f1a71022e2e28a28803f1eec02f801f096e06ec01687130116053c2d68427203a115c23886430c7206446048f4b1e864a841338d8f0d6e503406d82cd19fd064602f802d0c86039c157801f00be022c389802d0f76053c2d68427096e039c0dd84570c72407423881911b224a84a068267059a2ef20c8cc151822167c29188e0829f017c01686bd0321044e3158f4a82233b542918edc8117022c0169046803f0904016808b0f7616b48238d2d00be00b40dd8713003e48dc24b8a2f0ca6206c40b902d10ca2ef439c401f80be1c4c01681bb011601342a78639082e053c21381410aa22cbc6048f431daa02d4352843d047a03446c780db003e1e2c3c48795200a1f44409917500ba08a49f081c7126617441ca827d04ee07da00fc01f003a07bc08981110cce1bcc37889088aa31ebc21380b501ce03846c886a5194608f46cb8cb1071229943dc89a5102a07bc17087950cce01743888a42882f200c20b83f68a9f1b0c0a7c427260238ac85f847107f620543ca86430d7a053a20bc69f052a153a0ddc08b00be00b420b81ba8a9f08e41ba88de882f105c2a786f5208d105e5c38b8f171611d432191fd172a20ac40890070d6e148c5c943198d6e3da20ddc24103750abe35b8d988377017c389802d01161eec2d682af1a5a411c2138319082e3d247a28f4d1daa06ec39d823f19fe14fc60490cd056611c43b844179a7a109c93680e71946365c1c491250e761a745de881510322f3c4308a63056611c45724319a08e109c0269309052a25d411d82390c720dd418c8f491e8a3d347a181bb0c8633fc7a588df0ff6055c604816721a90c669368d3d084e190c31580e71b2e0e243dc81bb0e761a744d281ef19622f3c17081e702ea0c6482b42af8282017c38f9301055e3cf45938b291e721a6c58e8ed2855f4c0438f805f028229ec71584b308e2179c21383fb1026206440f84170c861bec2a88b2b165e3d247a282af1da91bee6b98d93047e42ac3ae89c08bcf190c85444798d6e3c82239c80900bd031602580c4850b381c7a1408b8116090635b805f005a064658486430c55053e76f894d1825050e31f8d948117017c0168713081a050c22a814f0116064431f8f470d860a1431c8f43120e363c06d8cff075a10f41348a13048110f61468a17283d0eb635292a10d0a4b5c96a83ad12f50a164a38f0883232e2c02f84b70e2610347a28303181200fc6c7863f1e8e064406d8cff02ea055c0bd89e484830e8c4bd4191807e0a544ba87fb04723c241ba83cd0d8608342f3408b829e017c0a184b7005a1c4c0c88241087a039c31c81411ae6366c56f8d910b3e241c070845d179e20b441580b5047a40bc3c887cf011645d402e81c3038e09dc13e8479072a07de0fb81b28483064422a840d10fe1b0c4a380e70c7236420c8c4b70c7e21fc0c8843d01ce18e46b98d9b1b26365c56d873b0b3e08fc22e8b43204220ac1a7835704ee1f3c43181c315ca19d40fb8472832312dc025829504720d340738d9b1b26365c2cf845d10661c920a7c05f005a1af4584814f0d7a017c0a1802d0e2618fc12092cd0f4e18e43218f551dbe241c0c88c1308e208f414291fc84834c043a6414f80be050c25b8455005a1c4c0a78b8b1e8a09041818ed51812363c704921a829f00b402f8643029d050e0168713028634b40268a08828700b40a1854f9a7a3d120a1c7bb0a9e00b4389805f10e21bec7a48f351e9a013439d88791daa18e47a1814318121c042388d8f08da11ac90d85b509f921e6389804d00be1034984829512ea21e237dc8710f76153c01687130df634ac016871300be039c31c8d731b2e36440a18bcf009a366c43dc0030f331cec084c1090e0308fc572879922e91bee02f804b26120a544ba80fb04720dd443d8f3d0e0236342a886391e6e1b0c37d87fb11bf214c459c9cd07991bee6038273016a0b1c37d891e90f70a5402f840d10f3021c139930d058a1a5c37e81e690e300b42d648098c7e1d423ddc05f005a4b8402f802d10fd153e016871300be153c3dd86bd16111eee31c86430f751f3622384308f771eec35e8f3f009a16e453d8e2b2786134c24683e5088e10c449547bb8d7a3d523d3c6431729153e016871300be10343d387bb044a18fc7a38f3b1eb229ec715823f178a121c51d86bd181e09b42748f61016a181c2a788f88f771eec4fd88788f7718fc79d47a78c7e2e423d0c6b71fdd1cb607685cb81ca4b7a220c7ad105500b607680e5005a017c35b92bc85a7) (ReplayFast.packedGroup 6 0x355c84f8b7717c208f405a91bb0fce40bc61188c0833b03ac00f8d3f09a23612062c01f00ce039c06286bb01d618f46f28523001e34ec026909f17ba2adc422881b224a0ffc212847124c2152455d9248818b039c075863d003e34ec2688d80810f0a54824406780ce031400f80870d7e4cca043c01f0d7e019c99380c480cf03140ce8087003e1afc03381098c861e02043c01f0d7e007c062819d0ba21b0408480872579069e11e8c30810f10340438551003e1aec32180e30c7202047ee843d005a036c68d83ad142609a42b081a68aa3007c35d85510e190b5e228851128150426062819d0e2a03140ce92bd018a06742e8801f0d82042435d801f0e720204043933f0c862ebc7f18fef1f8e3fb431c83b71fba036c61882d71a350426062801f033a174404386c10d764cfc3218baf1fc63fbc7f6873b01c62f1471c8c31009a04223c0c6391fb9021e206801f0d7e0a5436080872092020435f87388ee3151c6ea475d8d763fb23a7c6bf19351ce607192bc8e5b1afc38ac643193517460ce80c506070a4c00f419d818a007c0ce86bf00ce0f620cec01f0d7e031439680c50ba2067438a840d003e4ae4181864307b24d1c25b80e70d761b040168be11bda08f42cf80e12042330c13a89732552110c4f74303a5721c5439c8643268e03ac04084b701ce378c5bb830301c22f84661838b8716427a39cc01f0d820f64321934701d6020407384b71bc637b45bb8deb047e0c0c2cf8be101c22d0c661834d0ca628a483b860522f11c5612087150e5b190c4694715803e1aec1ec8bc50d82154495c80e701d6190c6f18d3f009a2ddc6f68deb10f62f82084c1090005154600f86c1178a282400085508e1b123c205840710964b8c4b6419d803e1afc0ce47058c7a31522e8c01f0d7e0314206801f033a0a543608087209239620cec0c5033a039c31f8de6833b190c062c0c5033a2392043c04f010d06760628149003e1afc528819d0743326c31b8c92833b2944073801f0d7e05de8908c52829331f40738c4a818b007c0dd819d02ee0e847b586bf1f42007c50c8067018a00042e88db102921aec21e80e31c4e241c06d8d11075a284c134839d0746158416f4149803e36c40718e2702921aec7ce4149803e00042e88eef1f3236c40338b9b0e76036c68881491f1a0edc60d82d782ea194c18d831720ae0b5c51490770df718140d64653803e507c395826b0bcf0e741d182de8ac30c5c16c905682932f140848c1a818b3e846d880c51dde15847cc86bb0c3a038c713909f183608f40a491548ac336c40338b9b01c6389c84f86bb18363e741db90b11f19031606280e31c4d0e861208177033a06ec1d088828aa3123c0a143a18aa2019c00f83a1000215842e88c63259639640738daf0ca61bec2f38db48df736bc2cf823f01c232d41c58db916860d3483b8a2921021a6e30285ba8ca7019c5b792cb17a6194c6da86bb087a038465a83ad0d13284c13483e719c9194e1db86078d7636e22f3c6bb120d174614a897504720dc416e941f116515860008067003e2f1450486bb0ac2318c96580e716de2f4c6dc87991b69158614a89752612499413982dd283d0e862a88067003e17442f382252596396435d909f01ce2dbc5e98daf1b7208f41db83a10ac236d22f3cc63018a39622e8d0b1035d154607385059b7618dc6d942bf9dee18dc7784087803e0a5411c8371261225d482480870e0a09cc98689d1275d05de00f86bf0376141400f819d02ee29444768b97057e042c7b9800f1b42038c04086bb0aa2427c60b45519efa3b9c7c0823d076e45547bc818f82922bea0bbc19d057e14140bb8f770c6e3dfa0bbd2090216003c0bb8fdd1baa038c040909f006a30c40c78bae82ef05dc2a3c6371b9905de085800f003e038c040909f006a18dc614823d22aa036c18d83171a2a0b642a39057086a05e40bb84c915f9153e31b8f068a0b067415f854f14a206ec282801f0aa2039c6ba810b001e23b45b680eb01021aec84f8da917a208f41db83a11b4a15862388142834f0da40d345518216367a282ca510a09153e15f819d0376039c2a791271b45153e2a7810b0aa2039c0078ddd01d6020484f8be1006a063c5bb4551801e039c085863701d6020484f8bd9047a29b48aa454f81ce36140738d7c857f067400781bb003e1afc503419d803e1afc0ce82bf033a4c62201c63d23850e5631e8f9a841f03ac698419d803e1afc1ca820f033a43f49a0419d801e471421b91d5033a181c25784030ac114be10391e288e73964019c00f06f6012c34f9049046e200c1488033079a0c5c85244179bba18d46f34395841e0e54120934121fa0e5621d800f003e16048e284370d7e1e0432b812d11cd090635f801e841f007c35f91e3003e1afc103c0e703ef42d495b41bb8d82007a0d7c0eb15d105a681185110d11050e707861c803f007c68740f78c8618e47c1401f803e34e400f893c80bf09140fa401f8376050c02f8169003e001c1038395018a07dc78b8ed501ee3cd425b81af244903de78b8007018a44cc297881b0c723d0c10793070d4a4b148a480f683ef081c00f81430376017c07386391b22267c98386a503ee0f0c38a824106450e560dd8ac6840f11cc0ddc05f003e05a40a181bb01ca03b41ca8dbf096e368471d820f133e4c1c35292c5079e)) (q (ReplayFast.packedGroup 6 0x3f7a0f1d10510ce1aec31e8feb1fce44e487c82451859069e0dd80c50032019c00f8f8d2686069c07180810d763bec0078fc91f8a078c7e081f322aa08f484f8c2683e71b940c786371f7d078e39d909f184e2adc4348558834f44547c6419d8032436a0a1d09f1859031600f80c506ae03140738c4d001e019c00c80c501ce313c0a18a4101d6020484f8bb68287007c35f80c501ce316400f80e7018a06ec0a18019189e03ac0408a1f041d050e0ce80c5803e1afc0f1814300ce069c062801f0c7e039c25b86390d82379c6ee8ded0b3e11744158831106a1f3c408886311321df40f986bb133e37ac5328b7683e71aec6f68ddd15d608940c78deb069e378a0d3c01f0d7e078c073863f018a00646f381a7003d078e00f86bf018a039c6dd8067003203140a181e301ce003c52080eb21fe02020f1c0c50032007c0f180e70d7e069e0f98d848287031400c801f01ce069a062c64300ce006400f80c50376039c10481431b5e39646de859f03ee000435d8db90eea0e04a2288a70c6e11c45e98db51b664a8435282670d061d5c1a885ef05a507de89d909f17a5050e00f86bb00ce03140dd801903ee039c10482931cb20b74291800f14820fd41b1859f202211c431b909f07ae050c5ec4403831e4bec9504363801e427c5f142dd801e290416e41c58fae1fb40e285d104590b7684f8bde8527082400f8067003207dc06281bb01ce0a4c35d8dc70a46003c372909f17aa08f455b91550c6e206c6e083ff031e370a149c0191cb108260fb80e71aee007c00c81f70376039c10480eb0102083e35d800f00ce360c2918d870b3e427ca228bcc841300640fb8d78818b1b9400c80c501ce03ac0408db700ce08240078a410c7a427c5ee420980323fe20fbc643044a006400f81e303e7021c72c41e3818a078c00f86bf01ce36ec00f80e70d7e07cc20b41e3818a078c073820f003d078e062801f01ce181c0338019003e003c35f81e316ee372407580810066378c87c836317c1078e00f86bf082d069e35f8dc8818b069c06281f30805069e07380c5034e18f46c041a78dca36dc00c801f08e6019c00780191ff2378431e8b7521f20d8c5ee40c581ce1b940fb4019803e031400c81a70e9e042c0f141a7818a007c16e8d27003e031416e81a70d7e038c6ab8e38834f007c062801904120a4c16e86c1044a10ec35d84cd0d7e063c21e80db1a36069c1d680e31c721f0c34441a7a2aa43340d344cd8d7e042221dc01f0d7e007c00c8067018a082414982dd0d82089421d86bb1fde2ebc7f18fed084e036c11f873b1a36038c29f8e39186201340ba88db0ca64a9c18b847120ae0b84855443b8d7e1e0216ec6430527006408580c5003e18c400c810b018a36c400c810b018a0a4c0718d571c4d0a4e00c810b018a007c03382090d823e8431b8f970d76036c688829305ba038c71387fd04d3507c11283ad0bce09a216ec0c50032042c5cd820900ce007c35d8f9d01b634441128f990e76038c16e8e270ca6306a149c10b17361b047d086371f2e1aec7ce80db1a221b941128317031e3e6411f873b01c6389c14982dd183605d4159905708e2515216ec47f0e010a4e531909f0f2e139c60d4209803e031400c820905ba0a4c1dec6bf1e0d0a4e027941d052a1afc984829324ca079c084820d0e690b7600f80c50032190c1044293852a0b74932420982163bbc0438b2483c7190c64040198032031400f874f018a006431e8c96803300640f1801f018a349a0f1c019018a04b631e8dd08033031400f8293003104ae35f8fe880330314033801f03c604ac318800f0d7e3fa40718e39009a00647f188c1118a04b400786bf04fe038c71c804d118212cc06d8d1b1aae43345d78c311c5e08f47ee820922a9006613f823f223a355c8668baf003230c2095c6310d7e3c1c268812a83c7078c372863d1f36003c35d80e31c6e036c68c90cd185a08f48aa91e30b4e082621d831b009a0b7446084cd22f221540ae816504124b0484541e38c7a3e6c78184d110b1031600f81e3018a0d5e07386430d7e3162062c1e303760314033801f077a190c07580e7123a0134073856101d61a7448e90bd0e0a109c5328815103640144308897205a1c3428e86bf0c72038436282250d162bac6ee8cc3069e378c352818f087a2c8416f834d0456482c11d872b26210d3e11f8725223a1cec0e181c7069e0d5c13b867515ca0cbc27c90448e1b148c41e929910391c1635f8b768d3b039c35f8dec8ac3039c35d86bf1bd50ef60f180c5003e039c321820f0d7e021c568420f8d7e36120f1c0c5021643840dd80c500ce007c10780e703c6042c30341e3803e039c07580e10ac2148c372801f0e0a08940858d31196a355c5b786371b661c340f1941f077a2f4c3e18652877b089411e80b5077a473c1ff43bd80a611c423f8db50d4a0ef20f1cd5702160c5c0f18afb1b6a08fc39d869d17a605d4159905708e238a2386c04d0216433428c8bd3047a2adc8aa881b06360c5c1ff83cd08e22154978846a8e0b042c6de46078d7e36ea2e8c2e1162915860858606841f0314085801f01ce35dc0858087041d031600f86bf018a039c97b863f01891546824865d014a44da062c01f0d7e0314469819d81ce1c12062c0e7018a36ec20180c581ce03146f3819d01d609fc0078d3f009a) (q (ReplayFast.packedGroup 6 0x3f1c4bc85a3057112a615f86bf09521334268863b0c8e43ba268c63b0c8e3ca2266c4cd0c7603b47df810b1fb113360ea863b2072042c79b44a98d7e1adc15f84a9099a133e26786471c45133e66b864704f23c94797873b0c82186c6028243242e1f94431867908e2170c02680eb1995133635f82bf04d240c2254c6470d7e0afc25484cd01da3e82266c6471e6512a635f82691e8203946e5426991d614dc0df87b104d10afe32382be883b073c109872a857f107415f8493887a11ce31d8e1f1e8510f60768df0883b0afc20e843d19de115e21b90ed0d8510f620e82bf01da039c86b441d857e10f422b841d08bb190494e4457857e47ea20ec6b7042e10dc47585310a6e132420e84450d562964812443d857e09e407680e708ae10f48d4445781ce03b415f8d8a887b019421b88eb16d614c429b848109922f3c20e845f088910ee55980ed24d90afe13c81d50d7e0bcc35d81d303a208ec0f782290fce1fac3ed889903ba0c3c16f834d057e10ec7fb8b2d139510ee17983c10805107e0758fe8857f19147f780e71bd902ae0df80aa815300340544215842a0afa012c0010049105e00f852a8807085c48943d78c5e320a1d7c981178902c602280b0872b1dac3f743658382107a1b1cbdb1d910d5e1808a1086a304947234217842e45da00cc1c100310496092801e869f162c2d54129848604a2020c04117d10c962919012852705d401f801308aa19bc1498593075e0c5e30f8994852711d40ba909f0026115480882b90a420d3441c907709b24ab446b406d803e0a4c723806d1cca0c5c736810b0c8239ca18bc29300da399422a912f003e355207ec10b219214ec9de86bb01f90a4e00f829323450c0e2dd83ae81fb007c0278e450f62211c2488e3501fa4f8c28d42dd807e05d43509123067a415a169d09f255e128c0ba803f00ea45c493741a5961a1aac256414f82ea055c0a781a485732d0481d429381ce19144f087fe84d311148204241893e14dc205420fa3b623ac58691090a1a21f20dcc10b0372123c4b691db0a0e05a41f49110841b0d9435d8e5a841309e492d41f78da20f3a0f9c6bb0ffd06760d3819c83c70dac51f41bb8e4e1954204406d86ca01b40dd86bf226906ee35f8e5a834f134c35283cf258a162c4ec8493251a26420ced1370c0603e20a1c487091a015e43e805707c9031600f8324817f123c5994087a552134c9a9876c80db007c01940678d4a27a412c929700d900ce32386431c95007e00f80330d7e019a019c019006602fc6324033817e00646a680c5048202fc00c81d51cca00cc345808723e62882043c019017e288400f86c1017e00641208033018a39940858e6d044a007c730800f213e2fac23b91f52586443415c8b7d01a602d404384cf095609b447a40878a3208940f984a903d6021c83682de818b00641208c67017f007c35f801915a6006468f80bf0032007c0dd80c501ce351c6a48d4b1ab2003c2cf909f179211dc6a940c59cb202fe32180190066042c8b04067803202fc73b80670032190c73240bf80322b4c03380e70c8600646a44087869a0da41b9822d079a09d44e6406780322944961801915a6006452880e70c6e353a019c01919b239f48b94019818a00cc62880c50066007c396801f0d7e00cc0628c8103760064646801f193618f464b81e3033900ce00f86bf018a00cc05f8dd48067007c35f801f0032031405f81bb034e019c019812d096e10340718081010e3c1c0a18fe302121a940f9899f175e109c80e845708e230c4343868304ce1aec3ab861f0c52138c07c41f3810e1aec0c741a7806603141814143896e1bd48a18007175d033606687bc817f190c019c0c5003e02fc31880c5017e0064033801f0066349c35f812d001e44540a14033803e1afc06280bf1baa02fc062801900ce007c01986bf025a003c0a1cf0701c62904040909f186100ce00f80670032031405f812d0d7e003c00f8fe90976038c04080331fc611d480e842515e24982096c6bf1f8d02fe06280bf1b62007c35d812d003203140dd80bf1b7e050c0d341c58d4e1a4c9bb41a7803e019c06286e50a8e35ec5a68dcf001e07120a1c00f0dca281a096c0c5025a02fe00f86bb018a050c00f8067003206ec0d383951f4207cc77780e31c4e07dc00386371f2e2e6c00086e51f3a036c68882091f32063c1d682691376099c16d8373115602fc846940c841308fc23a873b076e2a0c4da9027183507de35d8eef1f421b947ce81f71f32082460d86371f2e063c4cf840322aa07b4241823b01b61ef468842099dde1b9411e91550c6e063c7cb41f78dca298c11f84750c6e40648aa80db22723e5c22d83171a2221a428c85930fe641dc55b8c1a83e7021c86d4143834e06ec00c801f0286038c04081e38d76078c0628a1f001e019c0f9909f03ed07160c784030c3a49cc238827503de454c0e241f7801e019c52080c500321b941fa81f70572063c97d84a883ef1b948f741f3801e29045a6909f1855078e0628019143e007c00786e500ce0fd40f18f010d76427c6008af90fae18dc77f82b9031e1a94254922d24e62c84106857905bd078e50f800f0cde4414433909f0d7604f449187768287003c0d381bb018a006403381e31482038c040863d0285078e062801900ce007c0718081268a003c01981e30c7a) (ReplayFast.packedGroup 6 0x53c566471d8c763bfa01ac6bf00691c1638286f10e2f0754386c6bf13951c1637886548e03039c6ec46f1837a10dc8768091122e011c0ea87010de2053c040870501d61b5a382c7050f8e22f2382c081012208fc3e382a121ca1fb43f290190f9e442c8e08ba48de323ac29b843721da476c88484ad0862143482090250de22c32380c8eb0a6e14c421b90ed23b61c041f686bf161a14348ef80570992182482047018d7e1bfe0488437161a1c6438b46f5899241021e1c6f5078648cc8eb86f587861b4635f838c8787191c1e186aba3ae47ea1e1c0f1042e4ba412086bf05e6074c82b82630f4a06241b982df0786285c97f46a7893225521a7d0ed27ee0d3c4c3466389664aaa249c4930cc51a760a184070816110c43e4663917a15860768d3c89270e1c35f84578c8a191c7d8438783aa115c0de83870ac110ee31d86411fe10e1e35d843b03720e1a22bc4570cc6124a344c0e71c763642341c6451df9198e0ea86bf1396195635f863381ce455a22bc43711d6476c876843b08ae126443e84df08ba18be0768d4088af10ec475853723b6115c31784ad12b2143482086f1204918be032821711d614c4825845f125e4acc3b385d889bf1d8c8c1443b886e43b48ed89170d7e0bcc21d8b0d0cfe074a1f7c0ed01d6385a106c0ed1e9d029e019806d008e08340538851057e334c734420d87de083402383ef01ce01b46a48cd301d61734040837b1a1d0fbe03688e9008d02ae12092a909be25643e683ee808f01b40ea80470156214458940ab808e02ac036800d213a30320f9c00d2185011e0f98d0f0066011c036891704d2334c8b092dc84d3090401686bf12e6110c2258447075a1a241f2828f09be4aa2023c84d1ce100ce13480470065155644a82f30aaa07422a2c0ed122e477228ec35d178512a621084d106ad011e28e80470952151431d864711d23e5a2aac3412319151602384a90c76324a254c0470a3a12a448b81d50202194a254c0470a3a0754080893e808f147402384a9110a18ec32388e923ed12a6023851d09521f1c3208647042e492c2428ca8807308642258005007112a610b924b0b022c8c25486411221011e28e924b112a0bcc0e981d1245609241a083cd06e20b7c1e18239008e1512080d24b05e6074c124889503a248ac1a083cd06e20b7c1e18239008e00042aa81008a3b1474319862f0ba1009e84f80270d4118ce28e862f0c66194e32391fa8c67085c33782f32406415c8bd81750c8e2c92317c51d0c3b179c303c64723ad17be0768c568bcf1afc32286471a2d174631d85c38c8e3e5a201c2f306e6100a28ec66f03aa14742e1838708e5170e28e866f164610ec62886bf1295147633781d50a3a0e1c442800d213a1f1a28ec66f164610ec35f80ed1646224215fd0c1146908363238e6483e707cc10640ab8c76191c733403381560afc0ea8645006639aa15fc0ab0d7e27b4323916e815701b448b81d51c9201b4006909d09b61afc15f800d213a02aa15fc6ff225d09a628e8269057e0e32260d0a1206d0afe28e826900fa01b415f81d50c76191408c8f0d09820d5c36144c1912a0bcc0e8922b068204648c6438782320e1a1abc7e927ee0d5c16284c0870f0bcc0e981d1231a0b1419d834707c20f9c13782df0d420e1a2d5c5ab080e102c29b80d88b57123424380d91359168e31d86471f55162e9a8871c8af3323c777456183aa042c7ec80ed2071151e0858f028a573b4c0858eda8a3b09a428e852a8a7f2aa47a4452b8d7e11ca28ec0ed0d7e37c2267c0ed1ecd12c6076863b1dad09a603e806d0cde075426882690876133c258451b81da3d02258c66f00fa10ec2584519a2f6415a21dc4d1042e23ac8ed843b0a62121c0858719087d133e3618101a496040410b889505e648ac0089057284a000c4b8904d080d12c615f84458c8a191c77b443b8202134410b88eb23b62c3429b850d095a115c17981d300e2415a134c07d00da0afc21d8269088a12c40768d092496085c26784852349141e02785b506ea0592258c2bf087609a422280ed0c8e3bba222c6bf088a190428384cf09623cd2283c6471e5912c692586bf042e133c2428a4e888b1afc3238ed084d310ec35f8217057e160413484450962492c25480ed0c823f0a27cc10313c912c61348ef8888b085c769924b09521e8a21dc43b0cde134435f807d0202085c15f84550c8e1904258844501da3bbc7ce8b9b1f36492c39d91890eaa306c23d80b5090a0d64712892114762a52242c9390096121411c84e78492138e1ba83cc888b0afc35f843b0cde191c32084b1042e16040768445249612a4902444591d614dc29880ed0b02476c22a807d1e0603a42648e0b208211142ae849b0b760ed4081917a896301f408084b11da22e247938f2d2496167c8c48c0508f602d422d91d91056012c3c8848504760182258c2170b02138c0738ed509623d1a271cd7309623652267c2170c66013c2b6443b8d7e10ea080d0c7216628f408044b1a49612a62b68484857f0afc25484b1099b42dc5ed810b071912c625482bf0cde12c42688457099e1332268c53b21da4fdc86483010cc60e9c37144cd895212c422b86450c8e3ef2258c4a9057e09e4112807d0cde0bcc35d80af03a607bc11d864504521f9c3ed81dd061e0b7c1a684b108062f141b98fd51fa6)))) (q (q (ReplayFast.packedGroup 6 0x211c22e846704460c442494467808a009c027884708ba06bc0ea8e4508ce39ec249c0eb03aa4182233c4910e4d11760d78045037a115e35f92fe87a30f443cd84d528310c468248e7b01422572111c49119da498a0d7c027008a013c423831121be191c08586bf035e03161bd8223018906ee86f844b03760fa62698603226d0c46022810b004e434c0ea8a3500210116022831108ba0114188832887871afc5d743878c822d2a194c6410c8a04aa188c311008a18ba188c045041f039c0b4c6bf227901160228169041e1d2a096c64502590116323804484f70dd43508131079909a60ea80112145011602280a702d2083c134863b1f2d09a61b2827a841f05a40228716841b43bc794416982d2011421e41f792d6425c59a83e482d31afc0b441b98c7619145d941698c6601160b480450a761adc475864719dd05a632380450a7623ac35d86b70c8a49620a7c0e50d7e3cd2055c60d255101163238044808f1a9c02b4045808a011c36180ab23f5011e022802706221afc47591db161a011c29885370a1a132449790410bfe182c32e80810c8a2b52022c647004e011436191d7015723ac29885370f09011632386450d7e07540228d17008f460c10740458d7e345c475853101d61bfc04082ed05ba4292013c045004e0e1c32383c2808b02ac02280470e3902ae022814f09e1011e02280470a761adc4758444808f053c0228acf004e053c02282690d4e09041f48056808b009c1208045091e212c58d840b2192502c288887d008e05a43018466808f0114013848f219206e40a7852d008e02fc22b80ab03ee333209ec647214d01160a78047027a011413d863b1f7e0d942e1420b8d6e4bfa0fbc641185a0ca41be4045808a04f40a780470e9633341b28d08815719047f54045829e009c353824100ae04f40ea81f701561da413a87630c22180c361820d008a02042d0820a808b01141cf420d8c8a1e8209ec14f087a191c0a78545029e011c01381d503ee04f410684578c8e32aa106c091041907de353824100ae0fa429d8b390c1a1a9495592a90656105c0fb43e98ec61b0a0b4c169263e0fa43ab43f98996136c00683f8829f053c0ea86bf1396053c32a4151a02e4034228414f804e1aec0a781b90d7e02fc97f414f829e054413482a18c823c0a134c6411a65054601386bb029e1a9c12080570d7e137c222414f8c8e009c0a78151089602441348d0682a3009c35d804702a20a84188c6bf19dd0a86353824100ae1aec48b84df054207c467d42a18c82325c15d8c2c82a34abc01684371a0d053e0138151089609a4048814e84d31afc4b94151804e011c0a882a1029e1aec35f826922da07540f886451556322415dc23d0b924f82150c6a70482015c35d84df041b19046f4909123b611c40f880e717ba37149f092790235054635d92af005a10dc0a7c641238504f61698e58804f009c0e080330925009e0138151027a053a0a8c20d004f009c09e80470c8e19040a884571f663eb435b83af0d7e3ebc60f88fb1e550546323863b027a011c0cc8151071a168c794925f0d6e3e9a0a8c047027a0664323864502a23e7c7d08f270d6e0aec4524151827a0664323864502a21adc92c4151808e04f401381990c8e0a8422590c7252611c40a8823f04f22f1c81e87e70fca1a643ed87cf0cd207bc9f081dd180a0c445e942a1833208fc32384b123821f4c8028bc70a8a17e20ccc6470c8a179c3184151a1be17e2013c13d004e054431d86471de10546013813d008e18ec32385a31f463e5c7c7823f0b3e1b44794835d24be413c7d384712191009e09e8199004e053e3238578804f066409e8047029e191c37880271e4e3e8492f8150804f112c87682a1167214dc863847101d6020493480270bf212b45e3850d28461fb43f281ef20321f3c9da811b1849053e0cc813d008e1914323814f0de33cac0768f98829f08fc0a790c90d6e11c47de8f311f2648e47cf414f847e12c40f891c10fa640148ca85f90542053c5538f2706ba3e82150cf251f2a497c7c8414f847e053c15045f9990e31cc92f8c8a89632e7c5c4925f1745066635d8199041b04f435f844483330834258844b218e2ce488485310a6e015c28686690cca086c0cc44b1841a04f402386450c8e1c6c2588c1b17363e647d08f8d1f3a11ec0f8873b136512c675c8c6d05421afc5d042a1a3821f4c07388611b722f4c6de873b2129083609e80470c8a191c106863118da009e80680eb0102009c13c90e0804f08fc8638471089640f434c866903de295c013420d8c8e191409e8047054208345cd8f991b6207c411f80e30962453a106cc6d029e1afc7c9414f847e08345cf8ba30b3e2d0c1a68361029d08360f8820d154d12c61a6814f829e0202150c6470c8a04f4318813d03aa03ac0408011213d08361a68e59029f41dc5149081251104f609e86f102161c047ec413d8e0a04f437884b10dad04f638281590de2011c0a7820d054204f439f872d0386453c3eb87d306ba406480288611e6a30243908b1e841b053c38286f1008e18ec106863b02b21cd429d90ed219217e425685ed021a041c17d904c8e6b05640f9873501da3cdc7a98c0b171a0edc63b473581da3d5a0a7c7050de2011c0a7863b1f7e0d947a1472d9f820d947a2414f8e0a1bc431d814f07162b320a7c1f302b2) (ReplayFast.packedGroup 6 0x18ec3238641080a49bc20ec4710701101613280ed03122b740ac80eb1c2a0eb470c424781da167c1928d3c8337066c0c48ab2833704340c4819b0c76190407682651eae091c7b1419b821a04442028189099e191c31d818901da3d747ab8f33064a03ac03290170b2638740cd907702ea00fca0044058312146a16ec11109821afc16e890b021a0bcc9c986830b3e2b2c1928d2e85bb13040c486bf0c8a3c4215cc59303f9091e85983ac83fb05d401f940320ed04b617e826103a504460868189004e18ec320811104ca4e4c179812d01da3ddc1f48f7a825b3c641f48f1c8223091c3238645025a0444086802703fa0bcc35f81d31efe3e1c7c48f6f0476167c5a1834d06c20b7c16e8e2083fb18ec01381fd1eee03b478c41fd848e04b4088810d004e2bfc32380270312167c0fe82fd01da1d5478d8f1f1e26056480b80270e7606240ea8c710dde0ae41a68a61145241dc0ba803f083a066c2fb860522f2072453781d9144507f62cf8027031207440e9823b01da3c6c78f8b4303fa2982123c02703123e041238189004e1afc3228f8a848f03b4791420b84ca0fa49c941fd841622aa096c0271ee619147ba86bf2069043608686bf03fa091c202812d08761914618443b85e6074c11d86bf08ee10ec21e445d86c21694827443b8f5a1f9487291950c8a191c71c8c9b202a3e7a096c405025a0432202c10d0d7e10143228aa0880b091c20281fd021a0bcc0e9823b08ee10ec17981d304761afc21ec47705e6062432087ad0fca465411582290c8a191c0a6834d04ea3ef46538fff240613ec16f443b8882046a202c10d07b71afc3229346848f043435f890b03fa06246bc8ef308ee493c2cf8381159507f608686bf004e2c2c013810d03b71afc322914c8223009c2e7410d821a044462b8f488223191c0c4810d03fa04441238f351e9a3024793847702b20f6c006901523ea0d641858e130f0e0d84116893504ea076c7a384fb14f90f6e0ac8b8b1e6a11dc0c48c75199a18ec13c80b51e8612047a283ad047645948ca42479a561ebc2918189288a039c2cf8d9a82233b8476981111daa2ff4104c59f28890436076855703fa191c85080ed048e08240868e228413062407284771c76388c6288dd702b209e4104862516e21fb405a84810f2e01841ed88bc87df1aa496b86a523210fa635292d687b708ec1d641fd804e07f482343d1a756415a1b8c42b144e1e3c99842a384ea0c4a0c4c6c1031107e635e8fb683130624718872283131b0432281f91c62492c0c486bd042e34d427083d083f338c415183710d8219140fc800d213a0f4607583d083f307e40858d3683f3062410b83db0d7a34d435281f887b7062403286451a8a1ae41ed823b01d60f4420e86bd1eb6090c60943db8d7a3d6c7b28c7b1e7e148c4ce919487a31af470d439382161d321c3ca4d02b10dc671886450c8e1b044ed435b879a152c188c1a114510b969628569079d0a8e718802718d109a67b9810b1ef5088e075835a8443203c0e7420b8432085c82c90570d4245ea0fec02720e907e63b087290f4a1a120ddc21705460a3c3d285f28337085c407841c83131af48ae41558a624ef2086c00d213a0f7205dc4a304ca05ac995868701760882053c0a7114504064d384a304ca4e4c081807881ff05d4819803d24d2011643e8044807b00f424d81aa81fb040c017807a814f128c3bf4059959a3d0a013cd51004d0116500894f115500ce1f3818503120d0c086402783aa009c0228033279212a2019c045038200cc01381d5014e03f402c91e481fb492c4fb824109da07e436e825306821d5c96b82e5017624e41e683c1072501660538045038200cc21d81d5008a029c013918901fa155402c40fd804e011492581c1006650ac22483cd090a0fbc1798371078e0b7a053c027008a029c07e84ed03f2094c96b86a5070d03f6053804503aa009c08081c1006622f2053c027008a075408080a709da1f1a053c027008a07540808059838200cc2b04045808a009c07f8155004e0114027884701fe4324238853b2056016405380fd0376191c0cd41bb9672174207fc059008a009c07f82bf10a2342207fc0ff00b23f640138045009e03fc02c8847035e11cc062c6bf018906be31d91ca81ff011401381bd01fe516a0cdcb9b1f3232044478c1a81ff009c02287270446188430f8bc500b2013c42381d5089603fc35f81bb1c8a39ec0c4890314be1c641a2810481ff01140de865280b30114013805901fe055642882bf041503fe876853b0bd603f407f815508a218840fe415581fa088c1f4820a81ff14ec35d8b3908790166013804500b203fc24892630336437c87c88d7056613549c040ff808a009c02c81af03aa03fc21e815504d2050c27e879a84d3188426a8e3482ab0afc428804f108e25241e8848702861bdc31084d5209644dc30280ad07b605549b6908d043a19a207fc04521be0166022826900b21244931819b219a18040148629019e16fc0ba90f680531804515887d21161014014810680b3009c022804f04d206bc42381d50622391472f843d009e112c8638b390446121c29885b500b238d4307850702ca057c07f803b043611a2188c045035e042c3034269835e18bc0138045035e09a4085864723b109a608582688447050c39341af835e009c02290d3009e)) (q (ReplayFast.packedGroup 6 0x501480d8514864b2bbc61742d79882324a144c2e125ae08ec43742238056020210cc0e716ed084e0158e58815316f4054420b85122c5a01cc2192402112c01c83450cd5061e3878437155902ee0b582650946061c95740a584ca113405d402b805605cc052802b1fc1029636080a48337084c49386ad0ad219a2054caf301b615ea052c6bb0416191432080a50336094c1e4822305ae1afc0548fe885af094c352927c8447082c052819b04a60f241118716807300e416b40a58416462405286bf0c8219140ea843d0216107c71f40a5814a0e9a0cdc645041600ac23a819b064a110435f802b0c8a262a220c6bf1c723fb47e38fef1fc6346c29485a520250c961058475033600ac8c486470c8a07542408325090a1104573448583aa00ac10586450c8e462423a819b0902088e35f8222864b0754015820b0c8a191c8c4848101c20c92240c6310e1a110423cc6bf1efd066e0159189220e066c0c5c18b132e41220c5c61f0c0a062c1d244758416462410580a50c8e191447486bf064a037471640a981d619040158cce814b0dec88385cd20921afc052809b01524bfa1f4c59f10410f261bd9338874f441c9df90490792166c85291790b6a154209dc62d02750e961bd804b02c50d0639e8a39126d0c9601586bf0749082e1058325074e0d04073802b0c82042c65f43d1a0fa0b7a1d3c02b0d7e0d041d2c64512610d06070832584160f44085802b17f6082c1e8810b0c8241fa105c6bb07d20e9423a83e900560e9c07083410056331407086410056167c19280e710be32f410587ca88eb0fa4015847907d200ac1d380e10682148c0738bbb288a167c66243a787d20e9c23a4479996e03841f44475805612d20d7c009213e06ba239c0db1ba511a632280db1a4d119e35f8c3085d70bac99443d18c8a191c31843a788ce0e9c1e8446780563bac1d3c6bb074d1186322863b1a39115e24f86e0874f0fa41d2843d08ae0fa40158cc525d200ac2cf846701ce2c8c21b88eb23b603846608cbd18762ab42a083a70e7609e491487b705ba118453a4467805618ec2294457887a0fa4015863b0882114e07080e7197511062298b23086e23ac8ed8aad0a8217949a89229095a4e94257443d8c8e0fa4015925488774a446ea440395b237321f4c02b0c8a349c06d839287b719141c943d1805632ba1d2c0e1005632da1c9c6bf1a350d060738cc0806f00dc00282d6863345ec1d2821085bb42042dd4211a65a4cbc20540bb814e02ea078c3cd101e084201bc0f1006d0b5e10c90b32402112c8638b39147a210a01bc2192166112c98b910f006d02fe247884b017e2c6c16b840a857310dc3474293893e14d42054249821621445ad418981da2d8207cc04d08de16d407c410da342477c3cd402b805604341248189021a480c3684189821a08cc015410d852600ac925863b0c8219140c482b91e8e3d0c7a58217090a1d9408642b985260f74015924b0c4a121410b8e3a85271f1c31d8641005603b492580e70d12365410b8484849308cc018c00905e6225491586bf24960744a1281330062195a119c2f32456225492581bb041f0f44a1241bb85ee0d040e8419b8096093c97e414da5ae1acc9678629286a4c92095c16502ba1d9c2f141218472139c11a410d92720e141e68249046500ae090802b021a191432386410c62042c095410d824200ac086810b041d0436323863b021a480c8b4410d88ae18ec32382f3029a04348b4414d8c8a191c0ea801121621afc94f8dba821b437c10b81d320ae0ea446384d7021a01c45604121829a00ac323864102423c9c0858f468243191c09041818a8e3bba0a6c6410c8e00ac076839323ad04462958ed0821b06ec99e402b80561aec01581110c8a091c0138189005604443228181029a1fa40868265025a08ec35b87a11f8e3f8c1ae80e908ea38e415c904e829b2b3c088c02b021a19140a681890fd20994096823b0602009c35b80ed1ed23d6c23c8f3f08ea4dac22e834d0222386a0a6c6b71355044645581fd145214e434d410d805604340888645029a066c123c6b71e95066e3f4823b0602062401381810f420d7411580e50fca3f2c5eb41818d6e3dfa0a6c6b71e0d0446086802b0fd208ec18080270c8a04442cf80ed08f2053435b8c12829b501423b8440822319140c480ed063104360158f510c8a1adc7e3402b821a062401381d502220b7401582f30d7e074c9c9823b029a190470886450c8e272c7f78fe91fc63e7c9018475202e2ebc22e8c9b1c720a4c7f6414d83120bcc9c981d304761afc1ed814d0c8a191c8008fbb1ff6405c23a8ca50236406c8ca414d85e64e4c35f8645029a167c1928b48829b19141799393031205347fe832501d6164c720840320ed00ae123853f087a091c0cd82dd021a04b40888189005618ec32386411e863c9c7a3818104ca10ea0c0c1591716062401387551e8a1cec80b8c7505260d641858e130f0e2c3a015c11105ba10f4123819b021a04b40c4802708ce09940b583e9007e07f43de81810b76188429e802b14010fa6086811105ba066c123843d08ce4e4c132863b0c8206240748e3707d238ca233c35d025a0624074866103fa164c45e84750e4a20cc22d443d848e1d2a21dd28f0d4a1d5c34242478222066c7a8810d048e17ba202d0190235091e2cf824704ca) (q (ReplayFast.packedGroup 6 0x187c2d783b489d706fc0858437163610fa273c97d14a903f64658c98817702ec9c9816b255e128c13280fd134d04eea258203000e433c90c82f30275138610289f689bf04b40fe44d787962ae2231cd6101ce3aaa1c2c20f0636300a19dc125001e233c71d426383a2074c1318ab885f30c0c74f421b8436316a172c99704710a661b482ef05bd0a561a1834703a1067612984410339095e985804f117e512c2314253824a013c14a930912ea49949a9856d28960e1210dc0e71939082e11d83c8829b512c100905b0be241740f385d503a1030e985804f2536094ca0d926726ca082c0618201039a0be40a6420b84a64b44992419d809e0b94984829526a615b42f8876c810f013c0438abd0416499498784d6810f013c043820b04360672105c299009e2a2412b820b24cd03e635f80870532013c34f837b01f2163449c82df0676069a124c2491d89093612689ff1c19135e1e08a8904360f3c388846a832b1ccc3988194866f00ac19b44d593f60aea269c0eb1d79133e9cb81cc85cb19c400f4271840a0b9209dca0b04e204ec88d40bf821602fa258c6bd0961132e55c87a52309130690981248963081435c82e5879e4d7c17244af8d820aea254c4051d05124e59c844b274a161c580448781d63a0a242c0e119b50a4e149842d001e2cd421a83e509031824841446d96064b54950446b81561db221fcb0d087e1ac41f6857f0e3109260738248889b039c6b7444189a601342da846e887b039c3ee441da2b21b1c0e9440581ce356a1abc42106ad0eb61c08ce2874f279c6fd438181b63592181c0e71abd0aee41380e9241906569328195226d0a9e31c86351ac2042c6b542899ac20a242cf8d5f054e2092144c2891ac10a9e2cf871f08aa357c1c0847101d60a9c9218d28854f03ac0708d29195a00fc0ba9017254e18a431183028513089c6b38637048f35bc35f91aa844f35940488581086e2d9c1138d5b1646311c1238d63021611d46b58bcb04fe02d40708cad080e211c23892b11ad1091e6b28247049346c46b84247886e3594203824708e220fc417811a848f35942cf8247086e102420385210bca038428f8cad0a92055437a42479646311c1138d5b1aca35ac25d827f049235c4940824684f31afc6b74249906e29ca113c4371aca089c6b1824901da357436086bf0d7635c48c18d6d1ad203ac39d8d290792101c11d84710cf249ec08d42499ad6359407682479aba1afc87a42279aca06f43ee421988da4dbc23541f3939e11b205eccf714ee3ab2020c9e904b201044d887bd017906e635b843717ca2ab20d7cebd018f039c6b4409f8c263b3431f933480ef491424b923700ee0a9c063809e822719040468751011a1914089843d088218ec04681af03e206e40f9810b01ce05646a88d91189209e458c8a5b04763f846c986b7075907ce073810b001a1a246c68ab5202e43446c441b9888206bc0f8843d011a042c0ac863b0c8a35447a181b918ea09e458c8a5b1e8a08ec12383ad1fc106e60858f35001a2ad48388f16835f10f4046818f821605642d6408d8c821914046818f0d7e49da0c7c329011b07cc3228441087a06e40468219035e1afc6a8822511a609e452d823b04921aec352818f25461a14144822684932c645a441af835e02340dc810b0c7635fc0858d51005622a413c8a5b01ce03ac070823b1bbe020465d859f0d7649bc20e8dda843310f422081f3011a06e43228d51044a1c5c35f8c9b04f2296c11d823f0eba3f8c36286a5031e2d1a0d7c08d037219140d786bf01ce03846d58027198506be322844d0d7e3dfc64d843704f24abc52d823f1fc502360dc810b0c8a00ac04686bf09020862046c1b90216191401581af0d7e2ebc64d8fc700124e3484f84b3011a02020d7c63b035e2ea20dcc10b0c8a354412481b903e20aec35f8aa1047a107c0e182790fae32442028ca68577191435f8c9b1f8e30c413c8a9683730924085863b0c8a0aec35f8485047a06e44688d51174e2d745da859f04f20e9a0dcc63b0c8a07540dc8a051f9a00246d69194890b30dc4688b548577092408586450d7e326c7e38baf186209e423b800923ea1452124c645049207c415d80e701c21afc242841f04f231fc0138c42890b2eec0138c18857709240f886450d7e326c15d8c30889b18ec22642498c8a092407380e1090a1afc24388d11731121e013809116c9121631d885f004e368a124c64503aa092435f8f7f0122272a226cf77004e100a124c44d172d07ce21e8851049210f42208485202e00ac0f981f1001a191435f8fc7148a30c2242c43d0c82121424380e71b4e009c3e544878c823dec0139086890b1374275800d0d7e1824a0b4249887a01f42428049201619041244485887a121401581f2890b10f40ea84850e1a47a419444858c8a0f0a240c0090da911d624891da889b009c82a444180562cc421e844d0c8200ac4d1802b00da003480484410c8a00ac23a8b11005601b445d842508ea2a9462f901e88eb00ac4d044418056190403684411112398c48b8806888300ac320863b08ea1104015863b0c8211d4015806d09022ad466a44818056250a23ac06d1ce639bc55a8e60889b00ac428806c8883009c8da443d8c3a191c0cc8f26851f135c1478696880b11dc20242899aa20a22214c42905bd107e11e9150874f) (ReplayFast.packedGroup 6 0x24a210cc32d219a05d401f90df056608642b782b914520b6c04b822f20f50b6e519941a8573028496392648433057c051913682f73a847528ea3141e3a720abc15702f5069e12584e2831b1ef4287926e8167401411593fc813317dc0f340899d02190c74540798706058a039c17500e60dec1d2852b1452181493290cd0142265a039c0730a3600fc03c81510a6a0ae4176803f0a3601e41688175246e049c24b90cd0966164c03a926f056602cc04c8509115a2de4011802104321afc1b981a7140228a4290818d05b620142a980890f3e210428f89ca85b7044c22242b980f205d401f86a10572125c866807500420aca15cc51b00e614fc25e4151804e211c25e40798a36054403c83df07ce0bc41b483d082a314d416881510226146c35f8445021649d20a8c2b91452054401f817502be16bc360840114520dcc01f817502be215417683cd058e1784064856f110e02b2162c8ab279e1a8215cd0cd02ea00fc15c88ab0d42162435d84ed0a7a025424a807485734334360851b02ea00fc17682f105ea15a450082b90f7a49bc04a84950a7a161c2c282c5079a1cac1b985f716f2008c83b856f0af10b1686682b90f7a02542b48a0105ea49bc24a846f0a790ae62b48a010a42146c17a84fb05e20b8436082b9047609ac16d82c7058a0b242d7860508e214f445b85870cda155c589901700d915a628d82b905e20bb486686c102ea00fc535854904d60b6c1f182c7057a0b1416492c70ade058c80b90df069619b42b6454982ea00fc3de833d012a2794825846f87c63112200c8ab0d42162435d853c85b7433401f817502be0b6c051846e85b741dc1b4807902a300fc35d82db09d901e6039851b057205d401f8027097a124403c407382ea0ae403984550a5614d42b486c1213e14b41b482970d420dcc1e6834702621aec35f8a5f1156152428d815104d649bc3958401202e025c04c85798cd6483c2b6c697017905462b486a108aa1b0484f852d06d201cc1b983cd068e146c2a486bb0d7e297c29a88ab0b120b4c0a883cf202e027a14bc03f20f641ac03a407388aa15a4360909f0a5a0d3429a851b0a921aec35086bf14be14ac0ba803f00e6164c14b815e80e70b1c455840102ea00fc2b6907b00e60b1433591b88adb427c1f686a102ea008482b456988aa1b0416d852d213d15860ba92a48aaf42b475193b11d4d155625382c680f301e4163826a8a93115429f45478c4e18842a2c5bb076915060d6900d25490b1e0ba803f058d14fe0138534858f01d4163926e8a6b05d401f86c10d76427c29682db06e622ac35085890a7a187c31485dd0bca1fc48d980748a5b05d401f9077145218142dd86270bba177c500807500424a92295c175007e1b041bd83a5145218142dd85dd0bbe2804455926f06860bc412583cd0bee412228dc2b925e6007a19ec03f284e1ef218fc04b046a08dc1b5893884fb00fc166817511560f7c1cd816282a305d416984a3080e00f40a8427782ea00fc2fd831f067a0ce435041b3816a09dc13e81b300b9141e073822689fb0a5482544fba1b23b0227cc10b09cf18f475f423f954608fc4c244d18d721342265c73b152112f66b180e71d69129627c81d2857300fc0ba82f303a21a840e98347101e0dcc2fd82de830f0ae40c3416382c61bec0ae43f385ee04121eac3d51d5212ec75843d5897a12dc75b43a1a3163daa16bc675094a071a10dc00f12d2469c826867a822b042c0ac40fd822a03f416b86bf01ce1c520bbc62d0e324b920a4d44b0b5207a208ac6bf01fa045416b40fd803e1afca2592130d7603f40a482e105e60bbc0bb825d043631445ab8c4b18b21e0c1ea8c528437086c1f9425d801e0814482825d2331086e31b821a82ef007c177800f145a197c55c831b245a0a7c4c941498292003c32f86bf02ee0e8431b83f381ce326a1d0c6bf001e052432f81770437039c649414987e6007c35d80fd0d7e086ca2584cb0636203c0a483a10a46039c5db8c59041218f4627810b18a90e8600f943b0741132e00f800f13510fce0e9801e85ff4da48c7865684371b0410d42d79902007c16b82f3187d0b5e00f86bf03a208144b7425d8586465a0e2c25d038a18fc27d425d84ba007c0e2800f119e264c35f82fe84bb097462686bf135d097664481c50c7a32120e2c1c504ba0b5c4e2425d803e0974102863914050976265801f02d60b5c12e81eb03ce1a8c14681cf03a20fcc273425d803e132c98b81cf0e1609741e644cb803e05ac16b83df053e079c0f4831b078a0eec0008e0d12fd0b5e00f82d7099341743d284cb039d0b5e00f84fd053e0b5c0f393f7063a0c6c36142ff9c7634e216bc01f040a07143b2896e838b003c0e2842d166a10d416b824109920f94304931285af007c28884e705fe18dc16b42ff8d7e141c64d41c5803e1444007918109fa07149c982ff245a0b6428d86c3063a17d4273451b803e07149c984fd0a220bfc91682d925f2139a0e2c01f0a2213f490981c5245a263437e9376838b007c28892130a3614ac0e286868a57042c2958693260914ae8e69322899f0804267451b853e007c3d2905d2896139a288c00f119d141e35f88d285ff05ac132939324260a7c55c82ff272a4b5c24e92d326ed13f627e86c1127d13f6360888489f746fc64b44ed82ea22ac35085890a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x116c01d8830808b008c3028a29069a18042db859300224034015802900e605d411d826504c20e0c1f080b120ae0c0427d84a904561fac01dc8990075008e008900d02ea008c31385dd2549008e04b926f002201140648023008216ec1f2880d05ee152c188880e812f004402280c9008240342ef811d0b7604b4995835a808b008c0208011201a05d401f907b00ea09942ef8045094d008e008900d02ea00fc314862d007a032c03a8503254a008c29e86a120b24fda020c01102ea00fc04b85b50082122c0d54041812e16bc02083e505fa203204bc011219a00a40398175007e057c26f808b814629ea020c011219a40342d783e50566004440685b905ee43342b78023019202541e683c1145100ee90e8040804705d483d8011007e0bdc40781a10bee02b2008c02900e605d401f80970136008c83d807504ca09840fe85df0116129c00890cd0b6a432c44082c50266072401d8a008117177c311848b0b75004601f8175004601d404b907b04ca00a4039809b04c207f42ef84a701164334008807907c217ec82b81c90131022e01f8175004601d40148073013641ec13081fd0b6a22042b792291071008e04d8097005201cc0ba803f0116143c51e87e909be177c16282fd019a008c277809c819b022c04d80730052137c2ef8a3d0a1e025c72e84a725b605ac500833d25cd028606a92db2549008e0458a3d0fd2143c04d8097005201cc0ba803f09da0bf40118d57013b01e41f180d68047022c51e90cd00460042045c02900e6026c937826102ea00fc03c83c10115026e0ba803f0136033403a409b807e05d404d861f0bbe0ed204dc09d04b6026c84f81752196025c16282f70141033604e825b0136427c0ba802107e602862a5808a813b026c84f87bd0047008c0e7409b812e05d401f809b013a189c31692a7076a16e4253826502d631743de409d8136025c0ba803f254a0ed42ee853d06024fdc350834720ad026e04b8175007e187c31085b702be183c9528a7b0a7a4be418b4097825a025c04d80450c4216dc83b837909fa1a8417b880f079a0b2c1104045807e05d4022849b00ea144c203409b825a1124078837920ee16c42db80d90812067c2034097825a00a403981fd012e2ffc2da85aa812f00a4039812d03fa180c16e40419d2a1c9474d4029807e05d404b815f0052010404d853714520dfca184097812e171204dc041213e2804455834314d6102204bc041005205d401f900d0142026c0af80971cba14dc952409b8052010484f80a10a5a0dac1c58175007a01cc0d1809510fa40fc1664097814200a40ba803f2862057a020c02902ea00fc04b8a010d420104704924106da494c1bf828720ee28a417d85b1013614f403a862d094d010604b86a1140200a40398175007e033402093eb04320dac1ba812f0c4e17942ee853924de0b1c0af9069079a0d1404e412f8052025c500804104320dd41b586a102ea00fc09787bd24de06342f084a7079a491417d809b0a7a39740af412f8052025c500804104320dd41b586a102ea00fc1258259079a0bec29e862d1cba129c0ad815e8083033404b8a01005205d401f89f10082096418b85448083025c350803f02ea033450089f10052151c29e8301024a0bec039926f031a0c7c02084a6819b025c3508a01005205d401f900d213e078c2968375019e151c29e82fb079a092c06640cf8c3e17741da40978052025c806909f067a04c470481e3034e14b204bc02902ea00fc04b8259019e382418b83b50b7639744f892a4819f025c12a824b0052076406781350395033e0ec812f019e025c1258147069600a40ba803f254a02740af85dd286102760148175254a0864117901704b2092c01f81a3027e02f412886970c32027403a425195ee483c0d540bda7be02f210cd0771452177494441d9a02e04bc06780970496051c1a58175007e49041bf903306ee0a6c5148343026a22ac6a8813f01790286920837f1452028487c41cb9cba0f341ba9076827f405c09f807501aa42341f2850d0cd9056e03a813f812a43e204bc02902ea1ef4937818d01aa129c9228483012e43e2097c02902ea094436e926f031a0cf425380d58c4e179495240cf82ea00fc09293eb2616094419e89e4805305d401f8219005241dc0af9137077e4bba014c219007e16d4014815b05c900a6514837512ba16bc10c832d219a0354a0d82510496007c1e6802900220acc5ff88dd0ade04d45008533109d00a6514837512ba0354a0d824b079a0c9c10c8251003e01b4196924526ce08ec1a685b50b5e164c866807302ea00fc0778013098609ec09882e107d60d1417d8a010a42227401d879b00ea033c01483e50ace04bc27d89b9038e1f4c44b813f1d7a1c94762413f8766475a097c1d9215a071c4d284f70faa219432386450c7615dc21787b50d9a259c41189651f3a2cf459f8db90bae153442b403b947a22dc01d40d594520dd41a6895d0b6a0864196807302ea00fc029814101de08bc3de926f058211c424884971102120c1e680d50026130c85e813304f60c9c17d81cb04ee2804170834500da1484097813f03b3191c1d0413f8b22431440d88170c8e07643fb886505aa3c9c7958f3314963cba097c56709f626e42c890ad218a205c15a88650d9e1b3432881fb0fc21f7c3d987bf111a04bc09f87090dd2) (ReplayFast.packedGroup 6 0x28c04d86c1024a12c435e8205145a06a2059cd5101361b0406580c9014602cc25881f8819303240658d5101361b0474884b125c10326065809b019212c42e540cb9aa2049490e86c1024a354474840b39aa21b040518e908137026c20680b30d82354405188fe813702cc0658d510135032e6a880b30d82292405980c99aa24872059ce3b0d821af44ef86c10d7a075405180b30c564372059c63707ed02c60ff81ce815b1af476140a39c460cec90e40a19706124c766409f881a174c31c8eca813b101c204849910f9026e8cd8eaa813303b47494097987230d431e8c36812b0f7c1e288f68117338c0738cac80eb4d7c33340738c863a62037c145137a260c0a98988808b35941c08ce3112a47c2020ce9f097a004402586c1112a0dec5f98ec506a21aec01d84fb1d56448c5c0820b0d7e3b0c23b8a311d76010473a80b522ea043c8e8879703de1094433863d0cd244e475f86a51d7901067618af90c7a1f5c4338ebf038e070c89c82e103de10a475e403d8d7613ea01dc40d23d600a635f8ec2804b044c747402385e613f40824021a5fe027a008c073005200943de818d0046008400886a100760cf4514892501ae01041f0803c8083004401286a1067a05d401d80730052008c9428a28802300840118025031a49bc3de802900e601d42ef83e50c0a28a434a88ef07c6004419e803d01ad00460118073005201d4012818d004249bc2ef83e50c0a28a4008869507360c1436c8a008043008c012926f0c4e188440680751cba12440228021145201bc5008533008206b2037c0211452008c012926f0c42203403a806f114100860228023004a49bc310880d00ea22843de8011005201cc34a839b11de0c141f185330e5600845004045901a011403ac023005201cc83b839b03f901164068073004a1884011926f0052228484983c111dd008e0088125004a063493780230bbe16dc1f2880d00ea40340ba85e127ea16e404580450b2611c404b8521116e161c09286bd0cd6354425e90110129025e0088073004a063493780230bbe16dc1f286b900ea2034166839b2126427a045c075004616dc012818d002201cc84f887d21260e2c1b782cc80eb00940c680230b6e0044039807510fa0e2c13e4075804a49bc2388011024a008c2dc8d51097a164c22d882b102201cc35c827d0a420ffc4dc4045804a063493780230bbe16dc1f2880d0b721ef40088073202e13bc06b911906aa4e8c1c584a6804700fc0ba815f00760094011909f008a2804037c3430a910116012818d0c2221f201dc025031a49bc3de88ab0d4220342f2833d07ca068c06b83ed2095008e83b836f002201cc011803b0d720b3201dd07706f20dbc01f817502be00940c6926f0f7a004403985e500760f3418282cf0a664e8c1f284a70c1e29ea01dc02524de179417d8c450a79008e01f817502be009401187bc804b00a4039802507be00ec83b837903f900ee301803a807b4034825403b82ea00fc01d86270bba177c50080750ac2008484f403b80760044014802507be0f8c135803d06f228a40d082d30d7201061f083df002201cc18282c480770044014802507be0f8c13583e100e605d401f90cd024e125c91b85af0b6a01d40c9850900420f9450086a10a66419a012c02900e605d401f803b02c60e741c18597004a01bc238803b002204940398175007e058c1ce802907063544402834d065608ec25e80410b26057c1da860f008a0b4c1c5829702ae0b24277869707aa41449fe404582ea00fc01d807300520044092823b02c60d341ce83831aa2009423884bd0082164c1da86210c3e022c253825f0d7214f48a54025811600ec008807302ea00fc0b1839d00520e0c03a82c7254e09ac1e6909f0042009450086a1019e0bec29e86210089022e01d807302ea00fc0b1839d00520e0c31180458e6e0ed2020d04f27f900f601480730b7607f201dc175007a00a4806807314524a141a68011024a00ec170823b013235440e380b30fa500f68068175007e00f406a809a807b068c0088125201a00ec37582e1202e08ec0398175007e0104022808b0a820f94290803d019614f403a82fb0dbe11c424e8503211a14342ca866d0d2e025c6a890ad02f612f204bccd31991022e020804500220494039900d00761bac1d182e102ea00fc316808b115a1ae41a282cd0a4214c42c280970137008c03a4099802201cc6874097a02e08ec008807308e219fc33686bd024a343c6a890ad012b03dc74e408b802200a4039817502ae278c1c58554808b022c866404183460044092807300760e8c8069017005205d401f81fd0b76433404a80a300ea48dc440815713c614cc17d82c9140229ac2c78665051e02f201dd00d002200a403981751156203401d853920ae0fb41f3826b0d720e0c51482190346131a01dd00d002200a4039817502ae099c01d80d51bfd00ee455802900e605d401f8075019600ec84f887d012a40cc1c18a28807700fc0ba80751156203429e85dd02be008e04a909e802305d401f80110046057c0d0803b101e0bdc14a86a08077008c83b8175002200fc0af81a100524034039928506de03fc93785e10fd203541e682f70589008e0208011201a00ac014807302ea00fc2c980230c4216dc302860114520d34022926f0fd211c40968383016212f427d80a10202)) (q (ReplayFast.packedGroup 6 0x33cc0578e8302720492057c6450779021604280af033a0a84741419d815e068a09cc6bf05e63c1ca1d8f0e815f25140428ae1024a1afc179943b040d02160ce8139024a021410280af13310216092944b03521aec35f82f3010a08520d4ccf50c6e1afc67c41398272068c2e041a7a80e3a020d1c0eb027106760ce899903430494909944b05e650ec0e881d320ae0ea442e8ab9041e102c203829f001248ec05d853122ce106c34b419d827203ac0caccf3004e3a0a09cc2231be503367778cf31d061aec179944b010b003c867812080370d741b08df4802f04e47d3401590d6033400a801b002e222c04288cc803f4c6c00f8ab913ae0f320bbc6af059202c200cc019100905ce91d801e824f1e9455c81ce81971a940658127232d057e09281a904e2277a0a9c38d02a5056e55c8220826704cc0e781d1262e1a0484783e32325055e145829d079903ee036926916f503d68cf822881b31cec33a404f8d3e11b2025c00700963bb40ad81d5009e04f2025c15b00963f8203bc0df0509013e35f8020809702a400381d51c8a012c03b804f277e0dec12690488097001c0ea81571dda391407a81571dda001c01581d500964efc82480fb1cf5012e02580d901ba038471b40fb81f6092c9a782aa82af055c94a40fb800e075472280f500564efc8248e7b214a092c18682aa81eb055c91e800703aa056c81c815b000e03d435b8d3481eb001c320800700560c2419b804f01f6056c07a806d01b23d647af8f631e8e0b9c39d852714f234d40dc854282b7037c06c40f581b2214400380df027903ce12280f501e6071c5f68b0682af191c003415181c20366405804b8c82001a022c5730eb5002618d89a8800f001c0b98008807701142674009800e3f8400380d9231202a400490fb01b2012c45f803a800f03648c48006824304fc2f440078012001c45780d8800f0544000800901b2001c1ef83e10522055c090820e82af05440008009052208d406c81c902a20004004829104720eec0f341518006012c06c80090c2a06ec92588af24260f4c1078291077647b206cc1250011021e0228205232e4eb40bb9206808b01d49af93ad25c900ee44a815a806306841ab4009806200246b2803b23e1010635e81a2807b32b40088bca8063039c0768d5d0012190c13c40098012039c0048087097a20ec36080b3007900260188463010e12f406c8041008a002487c8bf308f63af435f86bb019e272c8c18ebe801301142388041010e12f4018846301b20d440048e7523b635945c08ebb142a15ac203842501b604bc105844f038501160208087097a00c423180d9008a00240068e751aca2e040718dfb02a2116422d84b30b261afc32e90491d861e3482091e682a320ac3c88381025e082c8ba404593ce428c6fd40418062021c23184bd01b20eb40438041074d00c62318087038204340af8ce3008a00c40ac414781ca20ea086c0e1070103e659d8df681ab47ac761404584663a4407480451bf5030e8578eba810f021c06180d51d8603e427c8eaa81f3021c06180d50c863b0a06ac08701861afc0b640cf8c7a00a2061c125019e026c06140cf819e06540ce40cf824a4c2c08680cf01aa01d40a340cf824a095c06784b9244d021e07c808680eb080403a40f9824a033c12b84b91779033e0678124810f021c0d391ae810f46bc04390f2818b03ac7008e3f0c86042c6fb4087810e1afc0a880c524ca038407c41519dda0afc01040f98aa216d40ab899712ba474c0858ce102a6004407c8e7a818b1afc22640878d7613ec35f804f0d82055c0a8840d0aa2154c2c9883d01c2109c3218b8302a60084674900b010e03120a8d1af0606055c21e8151034f0dec879415188aa013c0a886c124ce499415e81a704e600440ba41a787be0f9c1d183d082c704bc6fd41538ba6027c75940ad803e354440280ad097a058c3eb901923fa3aac36080d8815b02b400f8d51100a01b40858ebf02a60a04741823d083e08a40eb81ef0fda2e043cb88190012018415783fa815b007c6a88eab0c8602b20b1c01f1aa2201403686c101b23aac8fe882b0c8620444318ec301363af40d381630eed069e122809b1d79068e44d8e98825f2fcc0088ce281f3026c07c4121825e048209fc13f209506861a784d0833f18ec153419b87da066a0c9c4610ef504be025812e813f191c04f409587c20252046c2d10119063603e806c831703b4089417b83a60fbc0e74175a056124447181f282d735c470180db002233aa0b1c6b707fe071c36584fa82bf23a40ab806c82b7062c8834157a35e03ac07380e1195a225469441538d8213520a3c9f906d624b20a2c421131d04fe826858324c104d60e481eb09e607a208fc2a9023e02c2099c3ed07ce09bc9954055933629fc546890f12b62a3c02a87a88263183c3059312825f093c1184127843a105c1f1846a823b35740898d72820312f431d8dc081ff1cec12187790a3903c60928d4281b31be474840d7a0d2083a06ad30b009e13840ca8253021a4c5410286670e8a4d7c3d540cf84ae1c4a066c9c9043e2452065c3e107da0a9423540c9a81a42349d292c506925102052c0a5017502ce1448d708147039c144409b816603b4051840d01361b04064812509621af40d440c98d82354406540a39aa2028c36080c9019746b405940c99aa2) (q (ReplayFast.packedGroup 6 0xbf416e85c5006600041da830b00ae079c34b81c900d62da402a806e80af04940f08873039d00ce092861509ae07b2018c0330036049482e80090c42188c2288407002e1afc013800720ae0bf401886bd16361d8c02b87671572047c0f34057824a214c18e80b1026a0004024c0790e2500c6092801700624422019c01b024a0024310862308a2102400b8027000e1cbc018c7670991008660e86351841002600d8017004e001c007905f004200240188051006618344e14033885a10cc0aa8024806310b4219812502aa28b42fe84db07f22ae443e81832549009605383e48013006c0138007002e003c0aa8009004738ec4e380e7198e3d2a004c12500120bcc0d580228043006c216843302aa042c3d8931300421574297402190fa1064205401b80f600c400d8027000e06f401086bf00663a04076802480670084013801b00621afc34e863f236e110415d4021803600c401381bd0042012434e40318036009c0628507018a009c019801b006201b480a8056806303142068027097a006c01884fb0166028e36080a3049102ce013801b016603b488f40b380361b9405940d58176035407cc6bf02a501ce01286bd00e50326013800707ea021473f40c5804e006c8de801b0c8602ce07380c4814b009c05280b31d29031601382468113001c04440338036005c0138a930036009c0038405004e006c01986bd0d6e13ec12488fb000e1afc073811c816709040558046814b3a5c31f8024806701ec00d8027016612f406480210066102420385310832012622080c48067009c03d80c90042006c00b8447006603ac05290b10882050c4f94033918e065c024908d083212342da8003030a00cc53540c9886e43b427540b380f6006c01380b31706190c2838b7e816708f403d801b004e04043218105100a03e430980c922ea1e44076882b004a046c05940c9804e11c423d840b21923abc04d80c8820b245c32180272379040600d8027089903e6013850681671b04124407b80f602cc00d40d581da02fe52480248167009c8d740a790fa05e4952407b8036009c35d802d89f6039c6b386c10c72067c05981008037009c00d89cb1d76009c35f82b71d21006e013801b1bf6005c5f9807b005a0d4435f8e91014e3afc31f8eab01ca089a053c0270d7e3a4410b8031000e03bc0ca86bd014e11c42058407281a110c75e887d08f6110425e40a784920d7427d80ff1d7a02fc0bd87a5097a08ec59b92aa80f7005c0138ec301aa18f421b91db11d63afc87689730a6e042c0d2402d802e009c5f9800701de065435e86b7049213ec47d86bf1d21006e01389e6802f009c008801702e6006c01689e7002e05cc01380110036015e075802c80733aec31c8eaa805b02048308dfd021618e46fb401b802e05cc0088027003600b4040847501f100b600d801702e6009c0758ebf0c7e3aac07182268037005c0b980270036004407786bd075e05ac35b8df9005a020427d80eb000e065475e8743000e065454e83508037005c0b98011004e01ec1d780810036245c01c401b80ae11c403d801b1236005c0b98027075e12f40088081000e01b4053816b090e485441a877d1dd2134a053c0270022005c0b984ae80af005c0b9802700f60ebc008808123b600e200dc0570476006c3af807b9d1a005c0b98021086e43b4957843e8037005c0b9801b134e128c0bf91db281a008200dce8d002e05cc00d8021086e43b421f401b804e005c0b9816b00220ebc0408df9003623ac01cc0eb01a9006e00b8173004e001c077853b09f603ac0ca87431d79005e0968017042e029c2ec8057003650ec98a83010ece1da4043401b802e015c30f80a70022009c01884fb083a01ec0b580390d7e006a01cc0270062005c02b8621042e004438c81390072015c3108217025a17641f18011122e23ac2c0843723b61294335904b0dd62174082413981aa03ac052cdf70c86380202bce8d00ae21f48be407b8022009c257401780f61af403d86bf004e005c01884fb014a04b4008816b0eaa006e00d804302e9006e003830b06b237e400d81391be63a1c1af84ca82730d740768a910e763af205dc007034d006e6fc8359000e006c73f407b804e005c01884fb014a004400381532372272c1b190170232117c085892f0c3e136420e875f02d60d646fc80ed00360bcc0e892110a2e1a5a00dc0070616006c548873b1d29005e0968011004e001c91d905d017600bc0a2858b02b601ec2b183950342186c0818761002e0c2c3aa83591c4a156c0da8a8f15222a2c39d86e71f61040e1ec810880f704b482e815b028a162c0178011004e001c35f807b000248ec05d86bd06161d945b48177020605d4712855b06b20ab45428a8f151a192c0a5410381d62a6203dd05d242604b40018139026a073c0588ab910a60f2c0f6406b8dda03b454c405586b238942ad8054805f48ec516842d005e055482f800f20ba484c09c813500d64a94831807a80d7040c035840a8273074c034905680130bcc004408581de115404280110346009c09c8195024a1afc179943b037104e6013801102720bcc35f81b928763a2c32185071d0106e617991b9042a512c909800f20ae00240d5c4c922f504e601381388347171c057419d8d7602bc0428caf0022171c5658ef30a46082407386c11b0d04e60928404815f) (ReplayFast.packedGroup 6 0xb60048015000200a4320802d03163b92016c001001200b408980851d9d00b60048015000203b4014ce9f1dce00ac32081130df209a2000c0150012001c01586410c8a000401482691efe115435f8fa88053001c322800901da039c6d586bf1b110006003802b000200440148e59000200540858011000e190452980eb005300540008011000e19143208029005a042c5a5402d9f8e053c6df40298022001c322802b08aa1be404086730d7e2b52000c015000e1914015802d0066042c0008c31184e1be435f8c088003005401988e9021600b400380291aa219140158009006a272c7e38c9b11a21be423b8baf1e96223c0f886bb1fc6043c11d84f508da00041b38236806b042c01a8dbf0216053a01ac8e9021600a40038d510c7600ac37c84770d7e056463a8b8b1e86223c0f886b71b1e3d1408780e30476013c0404033805a001c32286411fd21afc94e402d800e00546a8864501ce00b408580330d7e1aec5f08ded1bd60fa46e440338216039c07680071aa219146c68bcf1b3636642cf86b71042365a016c0e7000e19047b88169000d00a6003802b11d201b200ac029005a191c00a91d6805b00a4323801523f500a600a816d002a46ba010c0ef002d00560cc8014803704bc1d3401781ce00f4879401588c6190c01484630d7e190c2264009802a009c00484c1002e024423140178012130400b8363012602f200bc0090982009c0038015002e3a0401080bf0d76006a010c009098200540138017056e3ab200dc0090982009c00a8017005a3aaa00bc009002e10e408a88bb0069005600484c1002e009c003840d0c72005401b803901f2026200ac009004e005403690df006500560138007002e00242608015047e006c22590ed167214dc1368643008e0b44024804109f60b8c003823f049200841be8bf68093103400380891d0e1af40104047881a00242608027000e011c04486bf1cfd011e0138007002e00242608015047e006c59c8537089643b4136840d008e00840d740478d8201ca010c4fb04921d4c39d8a5d0822104c533865b14d1006e00a8639081a00242608027143600e405d8ec70042227c023801b081a03b401c4047804e1aec35c8c3d1d25008600484c1013e009c01086b709f5008601380090982103405d80390d8a0b8c00dc02d017d005631c80090982009c00a801b0042286c04f86bf0d6e3a4c17184fa8043006c00a863f0c8600242608013002e009c863844b091e43b425e84fb014200cc17180c900421afc5f740338982004c1a880fb1cb1008601380090982190c31f8013089643b405086bd049213ec863848f097a11c400d80150cde1034171823d08ba02049348805096e3f6c13a86bf0149006e00a863f0c8600242608013002e009c00380ef0036431c2258471091e43b425e84fb01421af41248021010203ac0ca8bf306a208f422e40218982006c863848f097a2ce42908471089618fc009800701f649a440284b708b220ac3e7885b0d9a1c0c33593a503de2fe49f08e88803718e42068a1b013e02ec5fa86bd0d7e02fc1be8248802b103400484c1002e009c003803701aa00e2004c01b024a0024a1d84e505e600542648241008e0084355863f157e1d42010c29f0155005600d8009024a005ca1d82fd262a009c003908f28d6081402a868105921bcc3334009801200541ca801b024a417400b8027000e0084146829f006500860048015072a006c092905d002e008401380070092015428c82fd05e62ae43b086c280ab0494013800703a20bcc09940498036049426483c7001200541ca801b024a13240248017004207b400084a10ec217143b483c10d860b740b281a08093002400a83950036049482e8d0b263606841e38322802b005c00d8125004241740138007002a45fc2fe8033899200c602b83cc8043009c003853b069e39e200ac049002e0054449801b024a417401886bf0012009c003904d0d7a171403c83df07c60f2c3b283c10066079c98f80010042282493e812b01ad00861eb8125068241742c586bf0dca005c013800701de09bc02d872f081611c428584e910d60154010820d0c6a3bd47968fad1f6a03fc7dc405b802e009c003810702ba14dc45b85bf03e62da4035806f0ab638940108a8100b6266a03cc12520ba13243838057003d012600d812520ba005c0138007063a1324024805785fa1462024c01b024a0024018834120ba0054826831d099245e400b88930b161afc3728027000e03bc4298ab9016207442ca813500020124397840b08e2142c2f6885d095a1af41c1839f08ca15d41eb886b00aa008410686351f5a3bd45ce8f2d1f720d7430b40558c7e18e43e286ed00aa0d747fa40498036049418e8ab903a21afc42980b1026a000401380070d7a012202ac6390106243420a811701822a1a00ac01b024a41742c58031002e009c00384070812027429b887d083a1cbc286877300aa0c748bc905705fa214c0588595026a000435e801b024a41740138007002e1024018809d0e5e415c17e8ab90a6200242af84fd080e106451d84310d7e1b9416e928500f2015c31c88c3002a22d202bc55b1c4a27ac5488a7f15162a144cd895b0362176c08b840e80ab006c09284070062102443e850d0a6210640138007002e02743978a3b086241742c586bf00120fd427e90570d7a)))) (q (q (ReplayFast.packedGroup 6 0x36c0b1400388fe07040038e43001a00440008031003a000c3e98815038e0ffc67386c50066219c3cb8b0727ca1aec66e40338fa6071c0e1832f08fe20541ff83fb0ab219dc1cb865910ee1fe407982e8800711fc3ca900510c244fc0db8b070452482c33b90430a020ac41c883b10006016c19890b9065e4112001c47f227e0ac4280864d0aca21b443a87f510020a0c83c8003085e20642b883fe801b014c337863500190066008804e801b11fc003823f0022013c00e800d097a04a43cb881900c60fec01983ff084a13fc2b893a7085e2014414827f237602dc3f1841f0fca07ec3e7832f038d0036008804f08fe0c8400c800d220a47d443380b90a29016e23f805f0c9e42e202cc14711fd015e04d8248800b001409d4055a8962364177815a809f000494a4005824a0bac002820300364c74505815702920792024cf3f0d823f52023c0071d0901063d286bd08ad00f628881248073049410287c1264648bc9db403781be00040b84031802200043a3921d0c820b44000803102164a0a018c02b136d008e036800d11d2137472691c51ca5007600384a880230044323800101160044323810c8023191c0038011024a007435f86b7040a000446781d100164c5c4bb83070da60f840a686910551007632180010876190c000876e802b038467a4011802218e43218001002a347435f89be802b0384008c00125150026029801680071fb43eb93e112be482c28a832f071e0ec45824001803a000c00080090d7e03ac0844009800200440c8801c800300740048001002218fc001812528760bcc3a880e3006d002600e8003028200240118ac8802303a4001c0111c76000a008c001002a000c711863f024a50ec17e82170062004455f4031800200540018e230c7e190c092943b05fa081407280ed1baa374442986f3124d0046092801f28d5000e00480030022411c011c001024a002435f82f3287603da008c015000204940048f130d7e0bcc7b7943b0c6e3db2001c01500060044355401d802200543554011802a000409286bf05e650ec28280e71431000e000812500061afc179943b0205000e000863f0006005409281d5000e0644a1d931506021d44008819b02be1a02008c0010c7e07540038751006e00440738ed48023000c35e80370022039c6044011800200dc092819128760c0400880e71e91004600080230c8618e400880371a16039c63a8b8b0002008c3218639002200dc0928191262a08ec10b88cf006250ec18082e101de109c0738b2f003a1484083816702f22874238847f11623d1200ec0b507fa204c40a88170f121e548028865264200748ba805d04521b3c199847d073206ca01bc001024a0644a1d830105c2081401186390c86000c0ea800901de2f3c6cb8b6b18d60e2421380b507fa204c40b878910ca007406086cc8023212409286bf05e650ec71e400380020494008800328760bcc01c8037109100e600883dd00020494001943b05e62fc201bc01107b900c60928a6b06964b92001c001024a000c008803111b1000e0008011024a00dc0014031800200dc09240038002049491d83e307c200c43168011004600549c990570d6a07440e9807100d2000c0f08039072a1afc38940398c4e1d8434b81f30b3100c600880310d761c4a018c001024a0044018800912a200de1798712803f0a7c00f403180460004092904b28961c4a011c4c100010056000801500360e1c389401b824a0bcc867401580460004092800f119e0024018801511e2000400a80090062008c092800f119e006c15b924c803718dc0008015001200c4011801b056e304a00ac001024a003c4678e3b002a18d431b801100120004018803701d63d1c00d8f4a806f00c470c801b1c350056000800f002200240188125119e005402c401b801e04948c0821b00520f7c959801a8053003c092918110a648b4896927280470004092921300a6000400781250052460401191310035008e0048001024a003c4678031004500a6004800100620054092800f119e00a446a4031801e0494a2586bb05e60482014c0150002049400788cf0d7e32cc4b1401b824a132400781d5000e00c40ea8007024a0f9c13784ce802b0cec000c015003600ac0008113011a00a40ac80370072354407686f9174a3f240f8833480730234089802b097d00de014801b0002044c015801501d2020400880ed0df2309a014c01b0002044c00a810b0c822afa000c015081a000400d86410052042c93a8455030203b435f81108053000400480ef005202bc0ce8d788053006c0158001002a13c436b401b8002006c254402181ca23fa00dc01b11fe051c00dc021006e12f400d80290d821aec12483e909f500de00a810b003600d635f80348043008400d403387f645d421293a71009006e00a801b005b12f408580328037006c1a8802901de279c6fd812f005a20141908ebf08ee02b412480110002005435f86bb139613ec46880cb17020edc75e402d93ce37ec80a8014803703bc016801b004200b600a802d097a042c01986bf021600d607391028067033c75f402d8d7613ec179802908ee00b436086bf03a6092411d83e90f5a272c761882b042e18f422c87a50cc63afa016c6c10d7613ec014824907d21afc4e5805305e6000400a8065042e1462014c02d0012005400083030051) (q (ReplayFast.packedGroup 6 0xc45d480df171618dc1e14031801e00c406f8b8a8067000c00a800f0002484c3378033084a00e4930932325ea12cc023803b00a6090c23f804b175218d45d6810b23022e9425580d1210a3f6c326891900fe27f2025c42b00ad011e5ac842b192500ee000800f24260054019866f084a00e401d8b53085630a2019d213002a0004019800f0152427c5e0403380060c4c019824308fe09d434c83fb0d1a20543ca882f00c21224085869709664b241dc40338006090c0fa40158002005407e8940802b0054019831b008900560078001002a00ee84f80a8805b0c6c02a401580020054085851101da0384073803b005a2efa01dc0010d7e330c31b8056805b000c01d8d031192341200ac511001e0004909802d0d7e0bfc31693770966005400180e101ce3b8c65e87c9177500b601d8003031210ac01680e103de03b43e08bbf0546340a016c0e101da2efc1b88cfc803f0024013801f005a011a00fc001008e081435f8201003248b4054852f0532007a023d273003100ee03b8d00805b0814025400b8006009c004804900764c6c005938b247600b40008019245a09d40ab92270d7e0bbc16f834d10a208b47858dad008d00ee01d82d9009600ec016800b2332055c1778001201d00ee016800b00b208148cc81cd22be0a743d2803b0d7e1aec043403b80b208140e6802d0016466414e87a5247609d490980010646000c11d915f06a600ec192805d00be03d202ecb4f01ca2d4201dc03b084a004402e405f884a109c02ec039009d0166000804b0d7e015c02c80e701b6016e31b8d1a80b318e429790030a09015e22984028097000491340478022011c04b403b800608a418987ed0b6649c2016c001005a00ec0258003067e4b941008339039a01d40059199084a19f413a823b289608a43f68819006e0ff429086e30a49012e000944b244d00ee005944b00024e2c913402d8402457ca25800b000200ec913401b89920f7c82e801b05e64e4c0164049800212d46864047a006013a022d44b04c60bbc09340318d761afca25820523324e2c8cb831b05861e9417781cc804f00240138001006100d601591ae80630024015843c804f00040158ce300560e0200bc35101ce03c2009c003011a343a003c2250007004c00b8003000e00d40138031208d00d601a816f01da00d67f080178026000c003801703b6000c00380170026191423c40178006001c013801702a2006408c8003000e006400b8027006a084c003863b0c8a00ac474806d0d76009c36086bf079208ec0708b651a46349468e91c123062c343e98d210d32218406c4017800600640038027006a1b0401581d5002e020402288e90d761afc1e4806d047619144e58d1b1fda3fbc8c18b0d05ce3f8c34c873b05ad01161948006802f000c003802701ba0f6a00acb5f20a9004e0018013002a005c0228011009e011c003802b01d648d2023c007000219141c98469000d0116022800120a9011600380010c8a038435f8b64806b042c02540158026000c01885ad002a001c261813c8063000c00381d50061005600381d5006200440c7804e8027000c0098015006700045de4013800e0054008804f0d7e004c000864511d227d2009c007005606340f8807d0d7e005c36082d1002a004c0ea80010c8a18ec019808106f60f2482486bb047609d415e81c30fa21f4c3ea87db10c221940ee830f05be0b841d186eb061a0f341558345006a01242668fd314960f3c7e7403581c234746918d25079e44e4690403381d6005200bc011002e013a00ac011009e005400bc10b0002012a00ac007002a00440ea8017000200c467f80db009e36fc1b28d8e802f1afc35d8007002a07c400b87d70002191468d92571fd9005e0038e111032001c35d8017000219149358d1b1fda456c2948fe307fe019c23b8466802f001c0ea89ca802b001c01580098002201a001c0190066000c00088f3000200cc0158485001e233c004801508461afc01b906e802b1e7400b40098002042c019801507ea038400492be80672b3c35d8d7b002a0fd40018e51006600ac741804f019a03bc00786bf28963c143a48543006a3bfc032820504ba24145c2813f05de169c09181cd12ae25841d586c8806b1afc2a740338d7e4cfa00ac015159e005435f8f071e1e00540018e5100563a0c35f8f07119e003c321804e805b0e141314023945a08040ff800f062a011436d8912803b003c09880950359005e78686bf006e3b5a00ac0150c92000495f800101c206a200ac0170022013c0008ae3003a003c32f8014803b141c02340178022013c001802b0c8218ec0118e548007005c56786bf038204944858002802f00046574009833a33c2001c059003200240708009002e007400180c70011007601684bd001200cc00e86bb09f6038441086bb0002337c35f9183032500ce25e859f00ad00b6085801d806a002600c802d0d7e3b0c0048e9f0022013c27380031d7a1afc35d9183139500260e084550012001c741801d070204ba00ec477047a1aec27d87d9003900264f380808007000c17c8009235e05b4004c033001212f400886bb014613ea019c381003b0004671400d800210f41d640098022013c35d866f021600340008008801b042c0df81bd030e10fa004c43d0185000e000800d00062a6c006800901c200366b2800301c6) (ReplayFast.packedGroup 4 0x3d645c88f3b08f61e4a013c0070032003c09288cf145a07fc842905f003601440ef842d086610d40119213004d00c60928019145a08040ff800f119e026c01891c905261b0c0fb831d008100960928019145a07fc2168433086a003c467823b004a026c370849f07ca00c424092ce806300640928a2d03be2abc3a84025800e000c092801920be006c0288a2d03be07fc2168433086a003c4679213210a00b41218f451eb21a5c07084d9004a340a016c0070032003c09288cf145a07fc842905f003601440ef842d086610d40119213181e009e34b83f109b2009418c801f803a058200dc003024a28b40f7842d084a003c467905f24261034085804d0086023c3a0801f003615f41218c0f0006090c91f401f824a042c00788cf18ee18d463c401b800646748dd87e70f121314990923e802b001c092905d05e60c6c00d80550a31002e00c8027001e00244678009004e0124005801f006200540008033005a2f02019c009004e0124005801f0062005400080331c7633fa019c00f0152037c9124031806600540008aed0062000400a803d1a2a4b6435f805a806300049098015006600c40e280b500a600e436285290a86037c01e8f85001e1afc09b82ff0c5a034c45c81230ee100e600a80390d7611ca01cc01501be3e12018cbab16c6))) (q (ReplayFast.packedGroup 3 0x342c00280150151001e00381250032484c00d831b00aa011400a801d06321b0400fc01f0151006e0928019001e233c71d801a803f049482f8023009a058416e85ff0c024c4a00dc007024a006451681df03fe10b400788cf20be008c00d8025038a31dc84286350c6e31e463d8697004e07dc01483f100a205f400f40258032006c6968003005e0064012802d04fe1a2c0928a2d03de10b4212800f119e12ec92680b50eb24c82017c1250032009400788cf24261312016c125001e233c84f802f0151009601280278032049400788cf005e427c2ce4025806200b401880250032006c0928a2d03de10b42129213004e) (q (ReplayFast.packedGroup 2 0x1afc0058009005600140104001800e00040094007802e00060058011009e00ac0028007044e039c0008ac4800f0014000819301c2272a002c001000a417c00c4005800a00fc0544005800a342c0544005800a0494008804f001e007480789a90d820bbc108801e800b00140038d0b0e25001609280072476) (ReplayFast.packedGroup 1 0x1b80010226000a000c00d024a070400080070d7e002c004802b000a00d46b240078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34977 : (runProg 6 (evenMask 217) (s34977,get4 s34977 0) p34977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h75 h105 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s34977 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7852,(R u65 Z24 65)⟩,⟨Z1017,Z5288,Z1017,Z1017⟩,⟨Z1749,(R Z6975 u105 105),Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z7421,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,⟨Z1167,Z5720,Z1167,Z1167⟩,⟨Z1946,(R Z7138 u105 105),Z1946,Z1946⟩,⟨Z2780,Z7569,Z2780,Z2780⟩⟩,⟨⟨Z501,Z4811,Z501,Z501⟩,⟨Z1353,Z6326,Z1353,Z1353⟩,⟨(R u48 Z2050 48),Z7242,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3044 127),(R Z7668 u105 105),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z715,Z5089,Z715,Z715⟩,⟨Z1513,(R Z6811 u105 105),Z1513,Z1513⟩,⟨(R u112 Z2274 112),(R Z7339 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3335,(R Z7753 u105 105),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z172,Z3653,Z172,Z172⟩,⟨Z1040,Z5330,Z1040,Z1040⟩,⟨(R (R Z1815 u97 97) u115 115),Z7005,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2473 112),Z7451,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨Z1193,(R Z5966 u75 75),Z1193,Z1193⟩,⟨Z1968,Z7161,Z1968,Z1968⟩,⟨Z2865,Z7591,Z2865,Z2865⟩⟩,⟨⟨Z565,Z4896,Z565,Z565⟩,⟨Z1408,(R Z6466 u105 105),Z1408,Z1408⟩,⟨Z2136,Z7285,Z2136,Z2136⟩,⟨Z3115,Z7695,Z3115,Z3115⟩⟩,⟨⟨Z764,Z5146,Z764,Z764⟩,⟨(R u96 Z1549 96),Z6854,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,(R (R Z7355 u75 75) u105 105),Z2313,Z2313⟩,⟨Z3388,(R Z7781 u105 105),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3703,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1104,Z5438,Z1104,Z1104⟩,⟨Z1854,Z7047,Z1854,Z1854⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7488,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z377,Z4754,Z377,Z377⟩,⟨(R u96 Z1235 96),(R Z6142 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2002,(R Z7185 u75 75),Z2002,Z2002⟩,⟨(R u121 (R u113 Z2937 113) 121),(R Z7615 u105 105),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R u96 Z1450 96),Z6606,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2185 u105 105),(R Z7306 u75 75),(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3166,Z7711,Z3166,Z3166⟩⟩,⟨⟨Z883,Z5214,Z883,Z883⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6910 u105 105),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2345,(R Z7371 u75 75),Z2345,Z2345⟩,⟨Z3458,(R Z7798 u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3764,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1138,Z5476,Z1138,Z1138⟩,⟨Z1901,(R Z7075 u105 105),Z1901,Z1901⟩,⟨Z2673,(R Z7524 u105 105),Z2673,Z2673⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4780,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1307,(R Z6254 u75 75),Z1307,Z1307⟩,⟨Z2024,Z7218,Z2024,Z2024⟩,⟨Z2991,Z7642,Z2991,Z2991⟩⟩,⟨⟨(R Z667 u73 73),Z5039,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1486,Z6753,Z1486,Z1486⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7323 u75 75),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R u127 Z3252 127),Z7728,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z968,Z5253,Z968,Z968⟩,⟨(R u96 Z1644 96),(R Z6930 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),(R Z7388 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3514,(R Z7824 u105 105),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,Z5296,Z1022,Z1022⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6985 u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7425,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3860,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1178,Z5733,Z1178,Z1178⟩,⟨Z1953,Z7143,Z1953,Z1953⟩,⟨(R (R Z2785 u114 114) u117 117),Z7574,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z508 u73 73),Z4843,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1357,Z6342,Z1357,Z1357⟩,⟨(R u112 Z2065 112),Z7246,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3077,(R Z7672 u105 105),Z3077,Z3077⟩⟩,⟨⟨Z721,Z5097,Z721,Z721⟩,⟨Z1517,Z6830,Z1517,Z1517⟩,⟨(R u112 Z2281 112),(R Z7343 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3352,Z7766,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3660,Z176,Z176⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5418,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1831,(R Z7016 u105 105),Z1831,Z1831⟩,⟨(R u112 Z2478 112),Z7455,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z348,Z3879,Z348,Z348⟩,⟨Z1198,Z6014,Z1198,Z1198⟩,⟨Z1972,(R Z7173 u75 75),Z1972,Z1972⟩,⟨Z2870,Z7597,Z2870,Z2870⟩⟩,⟨⟨Z587,Z4909,Z587,Z587⟩,⟨(R u32 Z1418 32),Z6503,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2156,(R Z7294 u75 75),Z2156,Z2156⟩,⟨(R u127 (R u121 Z3132 121) 127),Z7699,(R u127 (R u121 Z3132 121) 127),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨(R Z773 u75 75),Z5160,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1559 96),(R Z6863 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R Z7359 u75 75),Z2318,Z2318⟩,⟨Z3399,Z7785,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,Z5454,Z1122,Z1122⟩,⟨Z1859,(R Z7057 u75 75),Z1859,Z1859⟩,⟨Z2628,Z7495,Z2628,Z2628⟩⟩,⟨⟨Z382,Z4761,Z382,Z382⟩,⟨(R u96 Z1242 96),Z6175,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,Z7191,Z2009,Z2009⟩,⟨Z2959,Z7619,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z624 9),Z4953,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1457 96),(R Z6642 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,(R Z7311 u75 75),Z2189,Z2189⟩,⟨Z3191,(R Z7715 u105 105),Z3191,Z3191⟩⟩,⟨⟨Z920,Z5225,Z920,Z920⟩,⟨(R u96 Z1606 96),(R Z6918 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R Z7375 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3464,(R Z7802 u105 105),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z281,Z3817,Z281,Z281⟩,⟨Z1142,Z5497,Z1142,Z1142⟩,⟨(R Z1919 u97 97),(R Z7100 u105 105),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7534,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4791,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1330,(R Z6282 u75 75),Z1330,Z1330⟩,⟨Z2028,Z7225,Z2028,Z2028⟩,⟨(R u51 Z3008 51),Z7648,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z676,Z5058,Z676,Z676⟩,⟨Z1498,(R Z6767 u75 75),Z1498,Z1498⟩,⟨(R u48 Z2243 48),(R Z7327 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3257 127),Z7732,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5262,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z6950,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R Z7394 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3521,(R Z7828 u105 105),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3632,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1027,Z5305,Z1027,Z1027⟩,⟨(R u51 Z1771 51),Z6989,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7436,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨Z329,Z3864,Z329,Z329⟩,⟨Z1185,Z5745,Z1185,Z1185⟩,⟨Z1957,Z7150,Z1957,Z1957⟩,⟨(R u127 Z2822 127),(R Z7581 u105 105),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u9 Z515 9),Z4857,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1374,Z6405,Z1374,Z1374⟩,⟨(R u112 Z2073 112),(R Z7258 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3087,Z7687,Z3087,Z3087⟩⟩,⟨⟨Z736,Z5107,Z736,Z736⟩,⟨(R u32 Z1522 32),Z6835,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R Z7347 u75 75),Z2292,Z2292⟩,⟨Z3372,Z7773,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z187,Z3666,Z187,Z187⟩,⟨(R Z1089 u81 81),Z5426,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1844,(R Z7020 u105 105),Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R Z7461 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z352,Z4736,Z352,Z352⟩,⟨(R u32 Z1209 32),Z6054,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1976,(R Z7177 u75 75),Z1976,Z1976⟩,⟨(R Z2890 u128 128),Z7601,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z605,Z4915,Z605,Z605⟩,⟨(R u32 Z1425 32),(R Z6542 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,(R Z7298 u75 75),Z2177,Z2177⟩,⟨(R u127 (R u121 Z3143 121) 127),Z7703,(R u127 (R u121 Z3143 121) 127),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5183,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1574 32),(R Z6868 u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2331,(R (R Z7363 u75 75) u105 105),Z2331,Z2331⟩,⟨Z3436,Z7789,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z244,Z3741,Z244,Z244⟩,⟨Z1127,Z5460,Z1127,Z1127⟩,⟨Z1869,(R (R Z7061 u75 75) u105 105),Z1869,Z1869⟩,⟨(R u51 Z2637 51),(R Z7505 u105 105),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z400,Z4770,Z400,Z400⟩,⟨Z1254,(R Z6206 u105 105),Z1254,Z1254⟩,⟨Z2016,Z7200,Z2016,Z2016⟩,⟨(R u121 Z2973 121),Z7634,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u9 Z631 9),Z4961,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1476,Z6720,Z1476,Z1476⟩,⟨Z2204,(R Z7315 u75 75),Z2204,Z2204⟩,⟨Z3203,Z7719,Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5232,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1628 32),(R Z6922 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R (R Z7379 u75 75) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3489,Z7813,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z293,Z3829,Z293,Z293⟩,⟨Z1146,Z5537,Z1146,Z1146⟩,⟨Z1924,Z7118,Z1924,Z1924⟩,⟨Z2749,(R Z7547 u105 105),Z2749,Z2749⟩⟩,⟨⟨(R u9 Z460 9),Z4802,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1339,Z6302,Z1339,Z1339⟩,⟨(R u48 Z2035 48),Z7230,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3028 121),Z7654,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z695,Z5064,Z695,Z695⟩,⟨Z1503,(R (R Z6772 u75 75) u105 105),Z1503,Z1503⟩,⟨(R u48 Z2253 48),(R Z7331 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R u127 Z3262 127) u128 128),Z7740,(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨Z992,Z5266,Z992,Z992⟩,⟨(R u96 Z1655 96),Z6962,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R Z7404 u105 105),Z2401,Z2401⟩,⟨Z3528,Z7833,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨Z1031,Z5314,Z1031,Z1031⟩,⟨Z1796,Z6999,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z7440,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z333,Z3870,Z333,Z333⟩,⟨Z1189,Z5879,Z1189,Z1189⟩,⟨Z1962,(R Z7155 u105 105),Z1962,Z1962⟩,⟨Z2840,Z7586,Z2840,Z2840⟩⟩,⟨⟨Z522,Z4872,Z522,Z522⟩,⟨Z1395,(R Z6422 u105 105),Z1395,Z1395⟩,⟨(R u9 Z2087 9),(R Z7274 u105 105),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3101 u128 128),Z7691,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z740,Z5140,Z740,Z740⟩,⟨(R u32 Z1535 32),Z6846,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,(R Z7351 u75 75),Z2306,Z2306⟩,⟨Z3380,(R Z7777 u105 105),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3677,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5434,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1848,Z7032,Z1848,Z1848⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7472 u105 105),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z357,Z4744,Z357,Z357⟩,⟨(R u32 Z1219 32),(R Z6106 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1992,(R (R Z7181 u75 75) u105 105),Z1992,Z1992⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7611,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R Z613 u75 75),Z4928,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1440 96),(R Z6575 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2181,(R Z7302 u75 75),Z2181,Z2181⟩,⟨Z3158,Z7707,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5208,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),(R Z6894 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R Z7367 u75 75),Z2341,Z2341⟩,⟨Z3452,Z7793,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3760,Z263,Z263⟩,⟨Z1131,Z5469,Z1131,Z1131⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7066 u75 75),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2647,Z7513,Z2647,Z2647⟩⟩,⟨⟨Z405,Z4775,Z405,Z405⟩,⟨(R u121 Z1284 121),(R Z6246 u75 75),(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2020,Z7209,Z2020,Z2020⟩,⟨(R u121 Z2982 121),Z7638,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z659,Z4993,Z659,Z659⟩,⟨Z1482,(R Z6741 u105 105),Z1482,Z1482⟩,⟨Z2214,(R Z7319 u75 75),Z2214,Z2214⟩,⟨(R Z3208 u128 128),Z7723,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u51 Z945 51),Z5242,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1638 32),(R Z6926 u75 75),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),(R Z7384 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R Z7819 u105 105),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3842,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1160,Z5636,Z1160,Z1160⟩,⟨Z1933,Z7124,Z1933,Z1933⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7551 u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4807,Z472,Z472⟩,⟨Z1348,Z6315,Z1348,Z1348⟩,⟨(R u48 Z2044 48),Z7236,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3035,Z7659,Z3035,Z3035⟩⟩,⟨⟨Z704,Z5068,Z704,Z704⟩,⟨Z1508,(R Z6786 u105 105),Z1508,Z1508⟩,⟨(R u48 Z2260 48),(R Z7335 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3318,(R Z7749 u105 105),Z3318,Z3318⟩⟩,⟨⟨Z1005,Z5279,Z1005,Z1005⟩,⟨(R (R Z1734 u2 2) u33 33),Z6967,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2406 48),Z7415,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3570,Z7842,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3614,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1018,Z5289,Z1018,Z1018⟩,⟨(R (R Z1759 u97 97) u114 114),Z6982,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7422,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨Z310,Z3855,Z310,Z310⟩,⟨Z1173,Z5726,Z1173,Z1173⟩,⟨Z1948,Z7139,Z1948,Z1948⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7571 u105 105),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z504,Z4816,Z504,Z504⟩,⟨Z1354,Z6330,Z1354,Z1354⟩,⟨(R u112 Z2058 112),Z7243,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3052,(R Z7669 u105 105),Z3052,Z3052⟩⟩,⟨⟨Z716,Z5091,Z716,Z716⟩,⟨Z1514,Z6816,Z1514,Z1514⟩,⟨(R u112 Z2275 112),(R Z7340 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3337,Z7757,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z173,Z3654,Z173,Z173⟩,⟨Z1041,Z5338,Z1041,Z1041⟩,⟨(R (R Z1817 u97 97) u115 115),Z7007,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z7452,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z344,Z3876,Z344,Z344⟩,⟨Z1194,Z5970,Z1194,Z1194⟩,⟨Z1969,Z7168,Z1969,Z1969⟩,⟨Z2866,Z7592,Z2866,Z2866⟩⟩,⟨⟨Z567,Z4901,Z567,Z567⟩,⟨(R Z1409 u75 75),Z6474,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2144,Z7290,Z2144,Z2144⟩,⟨(R (R (R Z3126 u53 53) u57 57) u63 63),Z7696,(R (R (R Z3126 u53 53) u57 57) u63 63),(R (R (R Z3126 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z765,Z5148,Z765,Z765⟩,⟨(R u96 Z1556 96),Z6855,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,(R Z7356 u75 75),Z2314,Z2314⟩,⟨Z3392,Z7782,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5439,Z1105,Z1105⟩,⟨Z1856,Z7051,Z1856,Z1856⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7489,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z378,Z4757,Z378,Z378⟩,⟨(R u96 Z1236 96),Z6150,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,(R Z7186 u75 75),Z2004,Z2004⟩,⟨(R u121 (R Z2942 u105 105) 121),(R Z7616 u105 105),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨(R u9 Z619 9),Z4938,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1451 96),Z6610,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2186 u105 105),(R Z7307 u75 75),(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3181,(R Z7712 u105 105),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5217,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1603 96),Z6914,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u105 105),(R Z7372 u75 75),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3460,(R Z7799 u105 105),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3810,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1139,Z5479,Z1139,Z1139⟩,⟨Z1906,Z7081,Z1906,Z1906⟩,⟨Z2674,Z7527,Z2674,Z2674⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4781,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1316,(R Z6258 u75 75),Z1316,Z1316⟩,⟨Z2025,(R Z7220 u105 105),Z2025,Z2025⟩,⟨(R Z2998 u114 114),Z7643,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z669 u73 73),Z5040,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1489,(R Z6757 u105 105),Z1489,Z1489⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7324 u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R u127 Z3254 127),Z7729,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z979,Z5254,Z979,Z979⟩,⟨(R u96 Z1645 96),(R Z6931 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),(R Z7390 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3515,(R Z7825 u105 105),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6986,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z7427 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3861,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1180,Z5738,Z1180,Z1180⟩,⟨Z1954,Z7144,Z1954,Z1954⟩,⟨Z2787,Z7576,Z2787,Z2787⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4847,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1358,Z6346,Z1358,Z1358⟩,⟨(R u112 Z2067 112),Z7247,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3078,Z7674,Z3078,Z3078⟩⟩,⟨⟨Z723,Z5103,Z723,Z723⟩,⟨Z1518,(R Z6832 u105 105),Z1518,Z1518⟩,⟨(R u112 Z2285 112),(R Z7344 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3353,Z7768,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z184,Z3661,Z184,Z184⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5420,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1834,(R Z7017 u105 105),Z1834,Z1834⟩,⟨(R u112 Z2480 112),Z7457,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z349,Z3881,Z349,Z349⟩,⟨Z1199,Z6035,Z1199,Z1199⟩,⟨Z1973,(R Z7174 u75 75),Z1973,Z1973⟩,⟨Z2872,(R Z7598 u105 105),Z2872,Z2872⟩⟩,⟨⟨Z588,Z4910,Z588,Z588⟩,⟨(R u32 Z1419 32),(R Z6505 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2158,(R Z7295 u75 75),Z2158,Z2158⟩,⟨(R u127 Z3134 127),Z7700,(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z774,Z5166,Z774,Z774⟩,⟨(R u96 Z1560 96),(R Z6864 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R Z7360 u75 75),Z2319,Z2319⟩,⟨Z3432,Z7786,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1124,Z5455,Z1124,Z1124⟩,⟨Z1860,(R Z7058 u75 75),Z1860,Z1860⟩,⟨(R u51 Z2633 51),Z7499,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z383,Z4763,Z383,Z383⟩,⟨(R u96 Z1244 96),Z6178,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,Z7192,Z2010,Z2010⟩,⟨Z2965,Z7621,Z2965,Z2965⟩⟩,⟨⟨(R u9 Z625 9),Z4955,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1458 96),(R Z6650 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2200,(R Z7312 u75 75),Z2200,Z2200⟩,⟨Z3193,(R Z7716 u105 105),Z3193,Z3193⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5227,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6919 u75 75),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2350 48),(R Z7376 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3465,Z7804,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z282,Z3823,Z282,Z282⟩,⟨Z1143,Z5499,Z1143,Z1143⟩,⟨(R (R Z1920 u97 97) u117 117),Z7101,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7537,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4799,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1335,(R Z6285 u75 75),Z1335,Z1335⟩,⟨Z2029,Z7226,Z2029,Z2029⟩,⟨Z3009,Z7649,Z3009,Z3009⟩⟩,⟨⟨Z680,Z5059,Z680,Z680⟩,⟨Z1500,(R Z6768 u75 75),Z1500,Z1500⟩,⟨(R u48 Z2247 48),(R Z7328 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R u127 Z3258 127) u128 128),(R Z7734 u105 105),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5263,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),(R Z6952 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R Z7395 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3522,(R Z7829 u105 105),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1028,Z5307,Z1028,Z1028⟩,⟨(R u51 Z1773 51),Z6990,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2456 48),(R Z7437 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨Z1186,Z5772,Z1186,Z1186⟩,⟨Z1958,(R Z7152 u105 105),Z1958,Z1958⟩,⟨Z2823,Z7582,Z2823,Z2823⟩⟩,⟨⟨(R u9 Z516 9),Z4859,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1375,Z6407,Z1375,Z1375⟩,⟨(R u112 Z2074 112),Z7263,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3092,Z7688,Z3092,Z3092⟩⟩,⟨⟨Z737,Z5110,Z737,Z737⟩,⟨(R u32 Z1523 32),Z6836,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z7348 u75 75),Z2295,Z2295⟩,⟨Z3373,Z7774,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3668,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5431,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1845,(R Z7021 u105 105),Z1845,Z1845⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7468 u105 105),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨Z353,Z4737,Z353,Z353⟩,⟨(R u32 Z1210 32),Z6063,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,(R Z7178 u75 75),Z1977,Z1977⟩,⟨(R Z2891 u128 128),Z7603,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z606,Z4916,Z606,Z606⟩,⟨(R u32 Z1430 32),Z6570,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2178,(R Z7299 u75 75),Z2178,Z2178⟩,⟨(R u127 (R u121 Z3144 121) 127),Z7704,(R u127 (R u121 Z3144 121) 127),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5184,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1575 32),Z6872,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,(R Z7364 u75 75),Z2335,Z2335⟩,⟨Z3437,Z7790,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1128,Z5464,Z1128,Z1128⟩,⟨Z1870,(R Z7062 u75 75),Z1870,Z1870⟩,⟨(R u51 Z2638 51),Z7506,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z401,Z4771,Z401,Z401⟩,⟨(R u9 Z1257 9),(R Z6234 u75 75),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2017,Z7203,Z2017,Z2017⟩,⟨(R u121 Z2976 121),Z7635,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z634,Z4969,Z634,Z634⟩,⟨Z1479,(R Z6724 u105 105),Z1479,Z1479⟩,⟨Z2205,(R Z7316 u75 75),Z2205,Z2205⟩,⟨(R Z3205 u128 128),Z7720,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5233,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1629 32),(R Z6923 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),(R (R Z7380 u75 75) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,Z7815,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3830,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1147,Z5543,Z1147,Z1147⟩,⟨Z1927,Z7119,Z1927,Z1927⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7548 u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u9 Z466 9),Z4803,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1341,Z6306,Z1341,Z1341⟩,⟨(R u48 Z2038 48),(R Z7231 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z3029 121),Z7655,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z697,Z5065,Z697,Z697⟩,⟨Z1504,(R Z6773 u75 75),Z1504,Z1504⟩,⟨(R u48 Z2254 48),(R Z7332 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7741 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z993,Z5269,Z993,Z993⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6964 u105 105),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2402 48),Z7411,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3533,Z7838,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨Z1035,Z5316,Z1035,Z1035⟩,⟨Z1798,(R Z7002 u105 105),Z1798,Z1798⟩,⟨(R u48 Z2466 48),Z7442,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z334,Z3871,Z334,Z334⟩,⟨Z1190,(R Z5891 u75 75),Z1190,Z1190⟩,⟨Z1963,(R Z7156 u105 105),Z1963,Z1963⟩,⟨Z2841,Z7587,Z2841,Z2841⟩⟩,⟨⟨(R u9 Z524 9),Z4884,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1397,Z6434,Z1397,Z1397⟩,⟨(R u9 Z2090 9),(R Z7276 u105 105),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3103 u128 128),Z7692,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z746,Z5143,Z746,Z746⟩,⟨(R u96 Z1546 96),(R Z6849 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,(R Z7352 u75 75),Z2307,Z2307⟩,⟨Z3382,(R Z7778 u105 105),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3680,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1095,Z5435,Z1095,Z1095⟩,⟨Z1850,(R Z7037 u75 75),Z1850,Z1850⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7475,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z360,Z4745,Z360,Z360⟩,⟨(R u32 Z1221 32),Z6110,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1993,(R Z7182 u75 75),Z1993,Z1993⟩,⟨(R u121 (R u113 Z2928 113) 121),(R Z7612 u105 105),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨(R Z614 u75 75),Z4929,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1444 96),Z6586,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2182,(R Z7303 u75 75),Z2182,Z2182⟩,⟨Z3163,Z7708,Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5209,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),(R Z6901 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u105 105),(R Z7368 u75 75),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3454,Z7794,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z267,Z3761,Z267,Z267⟩,⟨Z1133,Z5470,Z1133,Z1133⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7067 u75 75),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2648,(R Z7515 u105 105),Z2648,Z2648⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4776,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u121 Z1287 121),(R Z6249 u75 75),(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2021,Z7215,Z2021,Z2021⟩,⟨Z2984,Z7639,Z2984,Z2984⟩⟩,⟨⟨Z660,Z5007,Z660,Z660⟩,⟨Z1483,Z6744,Z1483,Z1483⟩,⟨Z2223,(R Z7320 u75 75),Z2223,Z2223⟩,⟨(R Z3210 u128 128),Z7725,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u51 Z954 51),Z5243,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u32 Z1640 32),(R Z6927 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2364 48),(R Z7385 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3500,(R Z7820 u105 105),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3847,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1161,Z5645,Z1161,Z1161⟩,⟨Z1934,Z7126,Z1934,Z1934⟩,⟨Z2774,Z7553,Z2774,Z2774⟩⟩,⟨⟨Z475,Z4808,Z475,Z475⟩,⟨Z1349,Z6318,Z1349,Z1349⟩,⟨(R u48 Z2045 48),Z7238,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 (R u121 Z3037 121) 127),(R Z7660 u105 105),(R u127 (R u121 Z3037 121) 127),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨Z706,Z5069,Z706,Z706⟩,⟨Z1509,Z6793,Z1509,Z1509⟩,⟨(R u48 Z2261 48),(R (R Z7336 u75 75) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3322,(R Z7750 u105 105),Z3322,Z3322⟩⟩,⟨⟨Z1014,Z5280,Z1014,Z1014⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6969,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z7416 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3572,Z7846,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z5290,Z1019,Z1019⟩,⟨(R (R Z1760 u66 66) u97 97),Z6983,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2431 112),Z7423,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z320,Z3858,Z320,Z320⟩,⟨Z1175,Z5727,Z1175,Z1175⟩,⟨Z1950,Z7141,Z1950,Z1950⟩,⟨(R (R Z2782 u114 114) u117 117),Z7572,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4817,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1355,Z6334,Z1355,Z1355⟩,⟨(R u112 Z2061 112),Z7244,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3054,(R Z7670 u105 105),Z3054,Z3054⟩⟩,⟨⟨Z719,Z5092,Z719,Z719⟩,⟨Z1515,(R Z6822 u105 105),Z1515,Z1515⟩,⟨(R u112 Z2279 112),(R Z7341 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3339,Z7760,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z174,Z3656,Z174,Z174⟩,⟨Z1042,Z5368,Z1042,Z1042⟩,⟨Z1818,Z7008,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z7453,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z346,Z3877,Z346,Z346⟩,⟨Z1195,Z5998,Z1195,Z1195⟩,⟨Z1970,Z7170,Z1970,Z1970⟩,⟨Z2867,Z7593,Z2867,Z2867⟩⟩,⟨⟨Z574,Z4904,Z574,Z574⟩,⟨(R Z1411 u75 75),Z6494,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2145,Z7292,Z2145,Z2145⟩,⟨(R (R Z3130 u53 53) u57 57),Z7697,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z771 u75 75),Z5152,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1557 96),(R Z6856 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,(R Z7357 u75 75),Z2315,Z2315⟩,⟨Z3395,Z7783,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3706,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,Z5440,Z1114,Z1114⟩,⟨Z1857,(R Z7053 u75 75),Z1857,Z1857⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7490,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z379,Z4758,Z379,Z379⟩,⟨(R u96 Z1238 96),(R Z6170 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,(R Z7187 u75 75),Z2006,Z2006⟩,⟨Z2946,(R Z7617 u105 105),Z2946,Z2946⟩⟩,⟨⟨Z621,Z4944,Z621,Z621⟩,⟨(R u96 Z1452 96),Z6614,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2187 u105 105),(R Z7309 u75 75),(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3182,(R Z7713 u105 105),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5222,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1604 96),Z6916,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u105 105),(R Z7373 u75 75),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3462,(R Z7800 u105 105),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z276,Z3813,Z276,Z276⟩,⟨Z1140,Z5483,Z1140,Z1140⟩,⟨Z1912,(R Z7088 u105 105),Z1912,Z1912⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7532 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4782,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1325,(R Z6262 u75 75),Z1325,Z1325⟩,⟨Z2026,Z7221,Z2026,Z2026⟩,⟨Z2999,Z7644,Z2999,Z2999⟩⟩,⟨⟨(R Z670 u73 73),Z5044,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1490,Z6762,Z1490,Z1490⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z7325 u75 75) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R u127 Z3255 127),Z7730,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z983 u81 81),Z5256,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1646 96),(R Z6939 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),(R Z7392 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3517,(R Z7826 u105 105),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z5303,Z1024,Z1024⟩,⟨Z1765,Z6987,Z1765,Z1765⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7434,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3862,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1181,Z5743,Z1181,Z1181⟩,⟨Z1955,(R Z7145 u105 105),Z1955,Z1955⟩,⟨(R u51 Z2794 51),Z7578,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4853,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1359,Z6370,Z1359,Z1359⟩,⟨(R u112 Z2070 112),(R Z7250 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3080,Z7676,Z3080,Z3080⟩⟩,⟨⟨Z724,Z5104,Z724,Z724⟩,⟨Z1519,Z6833,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R Z7345 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3357,(R Z7769 u105 105),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z185,Z3663,Z185,Z185⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5422,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1840,(R Z7018 u105 105),Z1840,Z1840⟩,⟨(R u112 Z2481 112),Z7459,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z350,Z4733,Z350,Z350⟩,⟨Z1200,(R Z6038 u75 75),Z1200,Z1200⟩,⟨Z1974,(R Z7175 u75 75),Z1974,Z1974⟩,⟨Z2873,Z7599,Z2873,Z2873⟩⟩,⟨⟨Z590,Z4912,Z590,Z590⟩,⟨(R u32 Z1420 32),(R Z6506 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,(R Z7296 u75 75),Z2162,Z2162⟩,⟨(R u121 Z3137 121),Z7701,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z775 u75 75),Z5167,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1561 96),(R Z6865 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,(R Z7361 u75 75),Z2329,Z2329⟩,⟨Z3433,Z7787,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3733,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1125,Z5456,Z1125,Z1125⟩,⟨Z1865,(R Z7059 u75 75),Z1865,Z1865⟩,⟨(R u51 Z2634 51),Z7502,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z391,Z4768,Z391,Z391⟩,⟨(R u96 Z1245 96),Z6186,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2014,(R Z7195 u105 105),Z2014,Z2014⟩,⟨(R (R Z2970 u50 50) u57 57),Z7628,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z628,Z4957,Z628,Z628⟩,⟨Z1466,Z6678,Z1466,Z1466⟩,⟨Z2202,(R (R Z7313 u75 75) u105 105),Z2202,Z2202⟩,⟨Z3194,(R Z7717 u105 105),Z3194,Z3194⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5230,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6920 u75 75),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2351 48),(R (R Z7377 u75 75) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3467,Z7806,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z283,Z3826,Z283,Z283⟩,⟨Z1144,Z5503,Z1144,Z1144⟩,⟨(R (R Z1922 u97 97) u117 117),Z7105,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2680 u114 114),(R Z7539 u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4800,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1336,Z6294,Z1336,Z1336⟩,⟨Z2030,Z7227,Z2030,Z2030⟩,⟨(R (R Z3022 u57 57) u63 63),Z7651,(R (R Z3022 u57 57) u63 63),(R (R Z3022 u57 57) u63 63)⟩⟩,⟨⟨Z692,Z5060,Z692,Z692⟩,⟨Z1501,(R Z6769 u75 75),Z1501,Z1501⟩,⟨(R u48 Z2248 48),(R Z7329 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R u127 Z3260 127) u128 128),Z7735,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5264,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z6959,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),(R Z7397 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3524,(R Z7830 u105 105),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3635,Z158,Z158⟩,⟨Z1029,Z5308,Z1029,Z1029⟩,⟨(R u51 Z1782 51),Z6991,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2459 48),Z7438,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨Z1187,Z5809,Z1187,Z1187⟩,⟨Z1959,(R Z7153 u105 105),Z1959,Z1959⟩,⟨(R u127 Z2833 127),Z7583,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z518,Z4860,Z518,Z518⟩,⟨Z1383,Z6414,Z1383,Z1383⟩,⟨(R u112 Z2076 112),(R Z7272 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3093,Z7689,Z3093,Z3093⟩⟩,⟨⟨Z738,Z5116,Z738,Z738⟩,⟨(R u32 Z1531 32),Z6837,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,(R Z7349 u75 75),Z2300,Z2300⟩,⟨Z3375,Z7775,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3670,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5432,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1846,Z7023,Z1846,Z1846⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z7469 u105 105),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z354,Z4742,Z354,Z354⟩,⟨(R u32 Z1212 32),(R Z6074 u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1989,(R Z7179 u75 75),Z1989,Z1989⟩,⟨(R Z2892 u128 128),(R Z7605 u105 105),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z607,Z4923,Z607,Z607⟩,⟨(R u32 Z1431 32),(R Z6573 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R (R Z7300 u75 75) u105 105),Z2179,Z2179⟩,⟨(R u127 Z3147 127),(R Z7705 u105 105),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5185,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1577 32),Z6883,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,(R Z7365 u75 75),Z2336,Z2336⟩,⟨Z3439,Z7791,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z261,Z3758,Z261,Z261⟩,⟨Z1129,Z5467,Z1129,Z1129⟩,⟨Z1871,(R Z7064 u75 75),Z1871,Z1871⟩,⟨Z2645,Z7508,Z2645,Z2645⟩⟩,⟨⟨Z403,Z4773,Z403,Z403⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6238 u75 75),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2018,Z7205,Z2018,Z2018⟩,⟨(R u121 Z2978 121),(R Z7636 u105 105),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4971,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1480,Z6729,Z1480,Z1480⟩,⟨Z2206,(R Z7317 u75 75),Z2206,Z2206⟩,⟨(R Z3206 u128 128),Z7721,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z936,Z5236,Z936,Z936⟩,⟨(R u32 Z1631 32),(R Z6924 u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2361 48),(R (R Z7381 u75 75) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,Z7817,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3831,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1148,Z5579,Z1148,Z1148⟩,⟨Z1930,(R Z7121 u105 105),Z1930,Z1930⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7549 u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u9 Z469 9),Z4804,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1343,Z6310,Z1343,Z1343⟩,⟨(R u48 Z2039 48),Z7232,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3031 127),Z7656,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z702,Z5066,Z702,Z702⟩,⟨Z1506,(R Z6775 u75 75),Z1506,Z1506⟩,⟨(R u48 Z2255 48),(R Z7333 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7746,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z999,Z5272,Z999,Z999⟩,⟨Z1712,Z6965,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z7412,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3536,Z7839,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3642,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1036,Z5322,Z1036,Z1036⟩,⟨(R (R Z1812 u97 97) u115 115),Z7003,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2471 48),Z7443,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z335,Z3872,Z335,Z335⟩,⟨Z1191,Z5895,Z1191,Z1191⟩,⟨Z1966,(R Z7157 u105 105),Z1966,Z1966⟩,⟨Z2861,Z7588,Z2861,Z2861⟩⟩,⟨⟨(R u9 Z525 9),Z4887,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1404,Z6454,Z1404,Z1404⟩,⟨(R u9 Z2096 9),Z7281,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3104 u128 128),Z7693,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z747,Z5144,Z747,Z747⟩,⟨(R u96 Z1547 96),Z6852,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,(R Z7353 u75 75),Z2311,Z2311⟩,⟨Z3384,(R Z7779 u105 105),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,Z5436,Z1101,Z1101⟩,⟨Z1851,Z7042,Z1851,Z1851⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7477,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z365,Z4749,Z365,Z365⟩,⟨(R u96 Z1229 96),Z6114,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1996,(R Z7183 u75 75),Z1996,Z1996⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7613 u105 105),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R Z616 u75 75),Z4932,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1445 96),Z6589,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2183 u105 105),(R Z7304 u75 75),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3164,Z7709,Z3164,Z3164⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5211,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z6904,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u105 105),(R Z7369 u75 75),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3455,Z7796,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3762,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1134,Z5471,Z1134,Z1134⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7070,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2671,Z7516,Z2671,Z2671⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4778,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u121 Z1293 121),(R Z6250 u75 75),(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z2022,Z7216,Z2022,Z2022⟩,⟨Z2985,Z7640,Z2985,Z2985⟩⟩,⟨⟨(R Z665 u73 73),Z5023,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1484,Z6746,Z1484,Z1484⟩,⟨Z2232,(R Z7321 u75 75),Z2232,Z2232⟩,⟨(R u127 Z3248 127),Z7726,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5245,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1642 32),(R Z6928 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),(R Z7386 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3510,(R Z7821 u105 105),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z300,Z3848,Z300,Z300⟩,⟨Z1162,Z5658,Z1162,Z1162⟩,⟨Z1942,(R Z7130 u105 105),Z1942,Z1942⟩,⟨Z2775,Z7555,Z2775,Z2775⟩⟩,⟨⟨Z478,Z4809,Z478,Z478⟩,⟨Z1350,Z6319,Z1350,Z1350⟩,⟨(R u48 Z2047 48),Z7240,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 (R u121 Z3038 121) 127),Z7665,(R u127 (R u121 Z3038 121) 127),(R u127 (R u121 Z3038 121) 127)⟩⟩,⟨⟨Z707,Z5070,Z707,Z707⟩,⟨Z1511,(R Z6799 u105 105),Z1511,Z1511⟩,⟨(R u112 Z2269 112),(R Z7337 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,(R Z7751 u105 105),Z3328,Z3328⟩⟩,⟨⟨Z1015,Z5281,Z1015,Z1015⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6971,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z7417,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3589,Z7848,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z5293,Z1021,Z1021⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6984,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2432 112),Z7424,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3859,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1177,Z5729,Z1177,Z1177⟩,⟨Z1951,Z7142,Z1951,Z1951⟩,⟨(R (R Z2783 u114 114) u117 117),Z7573,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4827,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1356,Z6338,Z1356,Z1356⟩,⟨(R u112 Z2064 112),Z7245,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R Z7671 u105 105),Z3075,Z3075⟩⟩,⟨⟨Z720,Z5093,Z720,Z720⟩,⟨Z1516,Z6829,Z1516,Z1516⟩,⟨(R u112 Z2280 112),(R Z7342 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3351,Z7761,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3658,Z175,Z175⟩,⟨(R (R Z1064 u17 17) u53 53),Z5374,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1822,(R Z7009 u105 105),Z1822,Z1822⟩,⟨(R u112 Z2477 112),(R Z7454 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z347,Z3878,Z347,Z347⟩,⟨Z1197,(R Z6002 u105 105),Z1197,Z1197⟩,⟨Z1971,Z7172,Z1971,Z1971⟩,⟨Z2869,Z7596,Z2869,Z2869⟩⟩,⟨⟨Z581,Z4906,Z581,Z581⟩,⟨Z1413,Z6501,Z1413,Z1413⟩,⟨Z2146,(R Z7293 u75 75),Z2146,Z2146⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R Z7698 u105 105),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨(R Z772 u75 75),Z5157,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1558 96),Z6861,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2317,(R Z7358 u75 75),Z2317,Z2317⟩,⟨Z3397,Z7784,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1119,Z5441,Z1119,Z1119⟩,⟨Z1858,(R Z7055 u75 75),Z1858,Z1858⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7494 u105 105),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z380,Z4760,Z380,Z380⟩,⟨(R u96 Z1241 96),Z6174,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z7190,Z2007,Z2007⟩,⟨Z2958,Z7618,Z2958,Z2958⟩⟩,⟨⟨Z622,Z4952,Z622,Z622⟩,⟨(R u96 Z1456 96),(R Z6634 u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2188,(R Z7310 u75 75),Z2188,Z2188⟩,⟨Z3189,(R Z7714 u105 105),Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5224,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6917 u75 75),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2348,(R Z7374 u75 75),Z2348,Z2348⟩,⟨Z3463,(R Z7801 u105 105),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z277,Z3816,Z277,Z277⟩,⟨Z1141,Z5486,Z1141,Z1141⟩,⟨(R (R Z1918 u97 97) u117 117),Z7096,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7533,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4785,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1327,(R (R Z6266 u75 75) u105 105),Z1327,Z1327⟩,⟨Z2027,Z7224,Z2027,Z2027⟩,⟨(R u51 Z3007 51),(R Z7645 u105 105),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z671,Z5054,Z671,Z671⟩,⟨Z1497,(R Z6766 u75 75),Z1497,Z1497⟩,⟨Z2242,(R Z7326 u75 75),Z2242,Z2242⟩,⟨(R u127 Z3256 127),Z7731,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5260,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z6940,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R Z7393 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3519,(R Z7827 u105 105),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5304,Z1025,Z1025⟩,⟨Z1770,Z6988,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z7435,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z328,Z3863,Z328,Z328⟩,⟨Z1184,Z5744,Z1184,Z1184⟩,⟨Z1956,Z7146,Z1956,Z1956⟩,⟨(R u127 Z2821 127),Z7579,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u9 Z513 9),Z4854,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1360,(R Z6374 u105 105),Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z7252,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3086,Z7683,Z3086,Z3086⟩⟩,⟨⟨Z735,Z5106,Z735,Z735⟩,⟨(R u32 Z1520 32),Z6834,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R Z7346 u75 75) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3359,Z7770,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z186,Z3665,Z186,Z186⟩,⟨Z1070,Z5423,Z1070,Z1070⟩,⟨Z1843,(R Z7019 u105 105),Z1843,Z1843⟩,⟨(R u112 Z2483 112),Z7460,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z351,Z4734,Z351,Z351⟩,⟨(R u32 Z1206 32),Z6042,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1975,(R Z7176 u75 75),Z1975,Z1975⟩,⟨(R Z2888 u128 128),Z7600,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z591,Z4913,Z591,Z591⟩,⟨(R u32 Z1424 32),(R Z6507 u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R Z7297 u75 75),Z2176,Z2176⟩,⟨(R u121 Z3138 121),Z7702,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,Z5178,Z777,Z777⟩,⟨(R u32 Z1573 32),(R Z6867 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2330,(R Z7362 u75 75),Z2330,Z2330⟩,⟨Z3434,Z7788,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1126,Z5459,Z1126,Z1126⟩,⟨Z1866,(R Z7060 u75 75),Z1866,Z1866⟩,⟨(R u51 Z2635 51),Z7503,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z392,Z4769,Z392,Z392⟩,⟨(R u96 Z1247 96),Z6202,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2015,Z7198,Z2015,Z2015⟩,⟨(R (R Z2971 u50 50) u57 57),Z7633,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u9 Z630 9),Z4959,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1475,(R Z6715 u75 75),Z1475,Z1475⟩,⟨Z2203,(R Z7314 u75 75),Z2203,Z2203⟩,⟨Z3202,Z7718,Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5231,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1627 32),(R Z6921 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),(R (R Z7378 u75 75) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,Z7810,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z289,Z3827,Z289,Z289⟩,⟨Z1145,Z5530,Z1145,Z1145⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7111 u105 105),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2734,(R Z7546 u105 105),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4801,Z459,Z459⟩,⟨Z1338,Z6298,Z1338,Z1338⟩,⟨(R u48 Z2032 48),Z7228,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 (R u121 Z3026 121) 127),(R Z7653 u105 105),(R u127 (R u121 Z3026 121) 127),(R u127 (R u121 Z3026 121) 127)⟩⟩,⟨⟨Z694,Z5062,Z694,Z694⟩,⟨Z1502,(R Z6770 u75 75),Z1502,Z1502⟩,⟨(R u48 Z2249 48),(R Z7330 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R u127 Z3261 127) u128 128),Z7739,(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨Z989,Z5265,Z989,Z989⟩,⟨(R u96 Z1653 96),Z6960,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),Z7400,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3525,(R Z7832 u105 105),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3637,Z159,Z159⟩,⟨Z1030,Z5310,Z1030,Z1030⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6994 u105 105),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2461 48),Z7439,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z332,Z3869,Z332,Z332⟩,⟨Z1188,Z5869,Z1188,Z1188⟩,⟨Z1960,(R Z7154 u105 105),Z1960,Z1960⟩,⟨(R (R Z2836 u115 115) u117 117),Z7584,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z519,Z4868,Z519,Z519⟩,⟨Z1388,Z6418,Z1388,Z1388⟩,⟨Z2084,(R Z7273 u105 105),Z2084,Z2084⟩,⟨(R Z3100 u128 128),(R Z7690 u105 105),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z739,Z5122,Z739,Z739⟩,⟨(R u32 Z1532 32),(R Z6841 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,(R Z7350 u75 75),Z2305,Z2305⟩,⟨Z3378,(R Z7776 u105 105),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3675,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5433,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1847,Z7025,Z1847,Z1847⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7470 u105 105),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z356,Z4743,Z356,Z356⟩,⟨(R u32 Z1218 32),Z6102,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,(R Z7180 u75 75),Z1990,Z1990⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7608,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R Z612 u75 75),Z4926,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1432 32),(R Z6574 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,(R Z7301 u75 75),Z2180,Z2180⟩,⟨(R u121 Z3150 121),Z7706,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5203,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1578 32),(R Z6885 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,(R Z7366 u75 75),Z2337,Z2337⟩,⟨Z3451,Z7792,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3759,Z262,Z262⟩,⟨Z1130,Z5468,Z1130,Z1130⟩,⟨Z1873,(R Z7065 u75 75),Z1873,Z1873⟩,⟨Z2646,Z7512,Z2646,Z2646⟩⟩,⟨⟨Z404,Z4774,Z404,Z404⟩,⟨Z1281,(R Z6242 u75 75),Z1281,Z1281⟩,⟨Z2019,(R Z7208 u105 105),Z2019,Z2019⟩,⟨(R u121 Z2979 121),Z7637,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z654,Z4984,Z654,Z654⟩,⟨Z1481,(R Z6732 u75 75),Z1481,Z1481⟩,⟨Z2209,(R Z7318 u75 75),Z2209,Z2209⟩,⟨(R Z3207 u128 128),Z7722,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u51 Z943 51),Z5239,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1636 32),(R (R Z6925 u75 75) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R (R Z7382 u75 75) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,(R Z7818 u105 105),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3832,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1151,Z5603,Z1151,Z1151⟩,⟨Z1931,Z7122,Z1931,Z1931⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7550 u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z4805,Z471,Z471⟩,⟨Z1347,Z6314,Z1347,Z1347⟩,⟨(R u48 Z2041 48),Z7235,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z3032 127),Z7658,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z703,Z5067,Z703,Z703⟩,⟨Z1507,(R Z6777 u75 75),Z1507,Z1507⟩,⟨(R u48 Z2259 48),(R Z7334 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7748 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1003,Z5277,Z1003,Z1003⟩,⟨Z1723,Z6966,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z7414,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3561,Z7840,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3644,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1037,Z5323,Z1037,Z1037⟩,⟨(R (R Z1814 u97 97) u115 115),Z7004,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2472 112),(R Z7446 u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z336,Z3874,Z336,Z336⟩,⟨Z1192,Z5951,Z1192,Z1192⟩,⟨Z1967,Z7159,Z1967,Z1967⟩,⟨Z2864,(R Z7590 u105 105),Z2864,Z2864⟩⟩,⟨⟨Z531,Z4892,Z531,Z531⟩,⟨(R Z1407 u75 75),Z6462,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7284,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3105,Z7694,Z3105,Z3105⟩⟩,⟨⟨Z748,Z5145,Z748,Z748⟩,⟨(R u96 Z1548 96),Z6853,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z7354 u75 75),Z2312,Z2312⟩,⟨Z3386,(R Z7780 u105 105),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1102,Z5437,Z1102,Z1102⟩,⟨Z1852,Z7044,Z1852,Z1852⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7484,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z366,Z4751,Z366,Z366⟩,⟨(R u96 Z1232 96),Z6138,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1997,(R Z7184 u75 75),Z1997,Z1997⟩,⟨(R u121 (R u113 Z2934 113) 121),(R Z7614 u105 105),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z617,Z4933,Z617,Z617⟩,⟨(R u96 Z1446 96),Z6591,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2184 u105 105),(R Z7305 u75 75),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3165,Z7710,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5213,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z6906,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u105 105),(R (R Z7370 u75 75) u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3456,(R Z7797 u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3763,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1137,Z5473,Z1137,Z1137⟩,⟨Z1899,Z7071,Z1899,Z1899⟩,⟨Z2672,Z7518,Z2672,Z2672⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4779,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z6251 u75 75),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2023,Z7217,Z2023,Z2023⟩,⟨Z2988,Z7641,Z2988,Z2988⟩⟩,⟨⟨(R Z666 u73 73),Z5024,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1485,(R Z6748 u75 75),Z1485,Z1485⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7322 u75 75),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u127 Z3251 127),Z7727,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z967,Z5249,Z967,Z967⟩,⟨(R u96 Z1643 96),(R Z6929 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),(R Z7387 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3512,(R Z7823 u105 105),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z308,Z3853,Z308,Z308⟩,⟨Z1164,Z5712,Z1164,Z1164⟩,⟨Z1943,Z7135,Z1943,Z1943⟩,⟨Z2776,Z7567,Z2776,Z2776⟩⟩,⟨⟨Z498,Z4810,Z498,Z498⟩,⟨Z1351,(R Z6322 u105 105),Z1351,Z1351⟩,⟨(R u48 Z2048 48),(R Z7241 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z3041 121),(R Z7667 u105 105),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z714,Z5071,Z714,Z714⟩,⟨Z1512,Z6809,Z1512,Z1512⟩,⟨(R u112 Z2273 112),(R Z7338 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,(R Z7752 u105 105),Z3333,Z3333⟩⟩,⟨⟨Z1016,Z5287,Z1016,Z1016⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6973,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7419,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3595,Z7851,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34977 ok34977)
