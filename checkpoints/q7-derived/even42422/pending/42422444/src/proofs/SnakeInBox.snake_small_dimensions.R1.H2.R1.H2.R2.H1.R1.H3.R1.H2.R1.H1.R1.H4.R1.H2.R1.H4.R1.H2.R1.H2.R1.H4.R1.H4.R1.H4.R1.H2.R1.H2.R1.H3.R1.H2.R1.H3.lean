import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s32538 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 141296371138568) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 891789699952721932) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1062942978467528746) (lf 1941613) (lf 1941613))) (node (node (lf 1206988891270283277) (lf 7822320292945868685340) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8707655931444491223180) (lf 1157518573728776228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 111060204470286) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329169461) (lf 130857722298476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 9150395803058917769260) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12349513892) (lf 1157555961688080488) (lf 12349513892) (lf 12349513892)) (node (lf 1744981) (lf 1044943972181000212) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 85837127663781805736280084) (lf 9372080996614564446262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 1044909887320375304) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 93469494558756) (lf 14832738461) (lf 14832738461)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 738678858970333196) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 1062927584632930318) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554573168844) (lf 1062958370958917682) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 112711552835717) (lf 9371765731446508404766) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 1157536166049300518) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 84670180179988) (lf 52232104501263) (lf 52232104501263)) (lf 113643749955258445950812216)) (node (node (lf 46732801187861) (lf 9372026947921477763116) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 7231754255613330292744) (lf 8120639529) (lf 8120639529)) (node (lf 1827031) (lf 1071986461069115412) (lf 1827031) (lf 1827031)) (lf 3408153)) (node (node (lf 10551960982613844549646) (lf 9372026955618059157562) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 516153) (lf 130851011411976) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 7453250308979743342630) (lf 14967038111) (lf 14967038111)) (lf 3457353))) (node (node (node (lf 110512261111943) (lf 7527046280379342618640) (lf 110512261111943) (lf 110512261111943)) (node (lf 837765199746654346) (lf 1157509776159227918) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1486246157188972619) (lf 8560036925811680657422) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13503521126143666798638) (lf 129750291808306) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96216999387275) (lf 9372080983420424912926) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719401) (lf 111055640870945) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 1062940778772611092) (lf 131406606491847) (lf 131406606491847)) (lf 1153060608667254972)) (node (node (lf 12416393353) (lf 9371846805035894243374) (lf 12416393353) (lf 12416393353)) (node (lf 103916399583387) (lf 74770146295816) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885013) (lf 91269800181786) (lf 16711885013) (lf 16711885013)) (lf 3309861)) (node (node (lf 1351717) (lf 9372081006510169096264) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 1071933684510261260) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 8781532975879558823974) (lf 2105565) (lf 2105565)) (lf 3539287))) (node (node (node (lf 9597722763) (lf 7600869289869380583448) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 141302814277652) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 7305793436785970806798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111225898279995991730552880) (lf 13154287684) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7600842263877932630150) (lf 9298077839840896450600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 1157555959272161348) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 111055640870932) (lf 7583965201) (lf 7583965201)) (lf 2105593)) (node (node (lf 120407194837147) (lf 8855364995867386429492) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 7231862342004387381256) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 107762474844186) (lf 8389369947) (lf 8389369947)) (lf 3391789)) (node (node (lf 161631296618535) (lf 9150666042126304673878) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 765688905822715916) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 93466407616554) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3211625)))) (node (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678582280) (lf 141296371384328) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 111060070252556) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564993069) (lf 11409457194) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112709673787531) (lf 8855419025868775440412) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 1157536165915082788) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 130851414065166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675407238955171892) (lf 966772) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 221205) (lf 9150485875051465343020) (lf 221205) (lf 221205)) (node (lf 31339772796967) (lf 1157555961956515948) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 108859570569236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326221)) (node (node (lf 121508719730829) (lf 9298059835337991585850) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341855) (lf 9127215112) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 1044925280483164196) (lf 6376054863) (lf 6376054863)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 76969169657868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 9529622542) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135039063399170220) (lf 1044946171204288562) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7527046280383705464964) (lf 8043699237328807100446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 141298385190950) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858300615) (lf 765702099425329172) (lf 114912858300615) (lf 114912858300615)) (lf 140754200363192)) (node (node (lf 14429905049) (lf 6863008546213539004462) (lf 14429905049) (lf 14429905049)) (node (lf 12416639129) (lf 7231763262812585050120) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 130849803452436) (lf 5973401673) (lf 5973401673)) (lf 3522841)) (node (node (lf 12819095695) (lf 9298077857433082495048) (lf 12819095695) (lf 12819095695)) (node (lf 1564857) (lf 8707502790911056789516) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 765703204037279782) (lf 778333) (lf 778333)) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 7379535378184181071888) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266259726474) (lf 882794047180668942) (lf 102266259726474) (lf 102266259726474)) (node (lf 119860593524939) (lf 7305676343195658960910) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203773255855) (lf 7919796274) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113809185431687) (lf 7600842277067709333544) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703085) (lf 141303082745906) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 93461844148244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 115457138711701987074490430)) (node (node (lf 1269787) (lf 9298086850338686091310) (lf 1269787) (lf 1269787)) (node (lf 104466222637210) (lf 1044909887320129544) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711884953) (lf 8707628899397204787226) (lf 16711884953) (lf 16711884953)) (lf 3227943)) (node (node (lf 160532187643941) (lf 9150666036628746534988) (lf 160532187643941) (lf 160532187643941)) (node (lf 46734412161093) (lf 6272586616372495335436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777825) (lf 108862791794726) (lf 1777825) (lf 1777825)) (lf 3440993))) (node (node (node (lf 10403045515) (lf 9371864807339775852568) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 17247944724) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 8781532962685419290638) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192107185) (lf 130855172161606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187857) (lf 8855401018067335692328) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1157552660871446598) (lf 3959873587) (lf 3959873587)) (node (lf 14027448465) (lf 7785037844) (lf 14027448465) (lf 14027448465)) (lf 3318163)) (node (node (lf 120407194820747) (lf 9372062981116543303732) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058221) (lf 7231871349203642138632) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 111061009776666) (lf 6241820701) (lf 6241820701)) (lf 3195187)) (node (node (lf 96218610196615) (lf 9372063014101892137072) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167279687) (lf 8781415867995595816972) (lf 179226167279687) (lf 179226167279687)) (node (lf 136355549880488) (lf 8781532978078582079530) (lf 136355549880488) (lf 136355549880488)) (lf 3359083)))) (node (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 1157552656710696968) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 693632409685622798) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 1044942872669356082) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321394720901) (lf 9372026939125384740892) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 141298250973220) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 765696601867108372) (lf 44535523139655) (lf 44535523139655)) (lf 69826975031351)) (node (node (lf 3556974613) (lf 9150503889449974857772) (lf 3556974613) (lf 3556974613)) (node (lf 104465954168998) (lf 141303217045614) (lf 104465954168998) (lf 104465954168998)) (node (lf 1761367) (lf 1071967769371164692) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 990895282853224588) (lf 8043708259921224646714) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 882780301540491272) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 891802893958037540) (lf 6375989279) (lf 6375989279)) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034107016) (lf 1157533965281181708) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560226109437932765320) (lf 8707556835206096961550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856929839) (lf 111058593857586) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 9371873817837565493278) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1157536166317735978) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 1071946878649925652) (lf 114912858267791) (lf 114912858267791)) (lf 68727329366077)) (node (node (lf 117659959279768) (lf 7600896323561772761134) (lf 117659959279768) (lf 117659959279768)) (node (lf 16711622837) (lf 8707502788712033533960) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 966676) (lf 5973286937) (lf 5973286937)) (lf 3473693)) (node (node (lf 270367) (lf 9371873840927309676616) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 747674506507747340) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 909818389160411174) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375437))) (node (node (node (lf 110511187435657) (lf 9150503874056812068880) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 1157552657113350158) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 891790796242960398) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 111063828348996) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 96217938911371) (lf 9371765736944066543656) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702701) (lf 17247944754) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 1044928579017981972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153061708313116862)) (node (node (lf 3959660571) (lf 9150666020136072118318) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 9126969352) (lf 4094124061) (lf 4094124061)) (node (lf 14832853147) (lf 882790193923768346) (lf 14832853147) (lf 14832853147)) (lf 3506473)) (node (node (lf 99517145063557) (lf 9372081008709192351820) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 84671790792716) (lf 117111747322053) (lf 117111747322053)) (node (lf 2900074) (lf 130853024677926) (lf 2900074) (lf 2900074)) (lf 3539297))) (node (node (node (lf 13624369291) (lf 6862900449926877265948) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 1157552657918656538) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 7453376396575170412558) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107210014928) (lf 129755928952906) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 26939175854089) (lf 9372062974519473537064) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 17248600134) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 909834881834975252) (lf 16174948553) (lf 16174948553)) (lf 3482023)) (node (node (lf 981886983952629915) (lf 8855364996966898057270) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091053) (lf 8707628889501600137224) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 130852219371546) (lf 14832853205) (lf 14832853205)) (lf 3424565)) (node (node (lf 95668787273862) (lf 88520082333708) (lf 95668787273862) (lf 95668787273862)) (node (lf 118210990497927) (lf 891789696731332620) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621220008) (lf 891806192627138602) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342701)))) (node (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 141296371941384) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 882783596853755918) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091597) (lf 107760058925106) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112710479126669) (lf 8043555122140730982430) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221931) (lf 765703206922960934) (lf 131403519221931) (lf 131403519221931)) (node (lf 43435743043599) (lf 909811792090447892) (lf 43435743043599) (lf 43435743043599)) (lf 2039929)) (node (node (lf 5704687637) (lf 9298086849239174463532) (lf 5704687637) (lf 5704687637)) (node (lf 8120639543) (lf 5239505895649074839560) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 1062977062656868372) (lf 14564384967) (lf 14564384967)) (lf 3457297)) (node (node (lf 52231030431771) (lf 9150566947541339553850) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 8560199052099731406856) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 130852890460196) (lf 17114587355) (lf 17114587355)) (lf 3293511))) (node (node (node (lf 1188989886728962057) (lf 9371648630159615164432) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1342130966965354539) (lf 141296640360460) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1663051) (lf 738668407570071566) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 127551134302258) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1215997190170869775) (lf 9150566932148176764958) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8781505959783715651726) (lf 141298653626410) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 882796790993436692) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792886373586534460)) (node (node (lf 48929945329673) (lf 9371783754641110941742) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 693629111150739464) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 90170288537626) (lf 14564384969) (lf 14564384969)) (lf 3408159)) (node (node (lf 1319071) (lf 9298239987019668127816) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 891789696731086860) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 91267250143270) (lf 2105567) (lf 2105567)) (lf 3457359))) (node (node (node (lf 7379454313395251101828) (lf 8043483061248158040088) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90671650296583557193433100) (lf 17248141326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59929625469003) (lf 1071934784022134798) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856913457) (lf 129755526299716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113811198697607) (lf 8855337967672552390696) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879686313) (lf 1157533969039278148) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 93466407550996) (lf 7583965261) (lf 7583965261)) (lf 1056889)) (node (node (lf 6107160603) (lf 9372080992216517935150) (lf 6107160603) (lf 6107160603)) (node (lf 8389107765) (lf 7305604282303086018568) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 1062934181702942746) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 98967322140804) (lf 9372062995410194464846) (lf 98967322140804) (lf 98967322140804)) (node (lf 954875284611965060) (lf 747674507313201164) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62129453998121) (lf 1044928579018047530) (lf 62129453998121) (lf 62129453998121)) (lf 3260771))) (node (node (node (lf 24740957921293) (lf 7600842270470639566876) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 141297579900954) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 108861181181966) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818463007429755056) (lf 13556957258) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 82209907429036952849072136) (lf 8855220876281263800364) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 141300801110090) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761493) (lf 107759924707348) (lf 1761493) (lf 1761493)) (lf 3178761)) (node (node (lf 15944730714125) (lf 9371909859828724056118) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 93467615510536) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 7231871364596804927524) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 26940786663461) (lf 141303216980001) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661167575174) (lf 1071933684510507020) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449960523) (lf 111062083518506) (lf 7449960523) (lf 7449960523)) (lf 3408241))))) (node (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1157515273314795528) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 8781559983183671934988) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 129753781469226) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1207006484530069517) (lf 9150485866255372320796) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8707709976289488486540) (lf 141298250432548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 1044913186795225102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1675407239156768852) (lf 15838642284) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7674638256168252850316) (lf 9297969755648862617644) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12617949348) (lf 141302814376040) (lf 12617949348) (lf 12617949348)) (node (lf 64327672045637) (lf 1062958370958917652) (lf 64327672045637) (lf 64327672045637)) (lf 3195149)) (node (node (lf 85837127663781805736280076) (lf 7527172404258653405242) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 1062924286098292744) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 882795691481907236) (lf 16980353181) (lf 16980353181)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 1157515273583230988) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 1071934784021889038) (lf 128107668906181) (lf 128107668906181)) (node (lf 138554573168812) (lf 1071965570347876402) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 112711552966797) (lf 8043618172535514284062) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971431) (lf 1157552658723962918) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 84670314397716) (lf 61028197523471) (lf 61028197523471)) (lf 113643749955258445145505848)) (node (node (lf 12282224793) (lf 9298276000423524368428) (lf 12282224793) (lf 12282224793)) (node (lf 8120639513) (lf 76974940848136) (lf 8120639513) (lf 8120639513)) (node (lf 1761479) (lf 129750157590548) (lf 1761479) (lf 1761479)) (lf 3424537)) (node (node (lf 10671579279) (lf 7600977402648716738632) (lf 10671579279) (lf 10671579279)) (node (lf 516145) (lf 639588114242846732) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 8560054953404329705510) (lf 17114587343) (lf 17114587343)) (lf 3490121))) (node (node (node (lf 84122371432581) (lf 9371720687753653223440) (lf 84122371432581) (lf 84122371432581)) (node (lf 102266259734699) (lf 1157515273717448718) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410416455883) (lf 91268994875406) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735759) (lf 15838576690) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113809185431691) (lf 7527046293573482151976) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288719377) (lf 111059332055090) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1071947978161569812) (lf 122609439662223) (lf 122609439662223)) (lf 2089087)) (node (node (lf 14563877001) (lf 9371864819434403758126) (lf 14563877001) (lf 14563877001)) (node (lf 105015911211163) (lf 882780298318872584) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 765696602404110362) (lf 14564368537) (lf 14564368537)) (lf 3326245)) (node (node (lf 29140078370853) (lf 8855365009061525962828) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 76973598736396) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 882796794214907942) (lf 1810593) (lf 1810593)) (lf 3211609))) (node (node (node (lf 10403029131) (lf 9371765728147973521432) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577771) (lf 141303082745876) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 7453367389375915655182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279994892218925104) (lf 13154304068) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7600842271574581174410) (lf 9371864816135868874792) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16174686353) (lf 141300398456900) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 127550328553492) (lf 14027448525) (lf 14027448525)) (lf 2105585)) (node (node (lf 102814874558603) (lf 9150512901047276126260) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107373) (lf 738665113464373256) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 8560181047596826542106) (lf 6241869853) (lf 6241869853)) (lf 3457325)) (node (node (lf 161631833489447) (lf 9372026971011221946454) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 7231889365801174908940) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 11408916522) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260777)))) (node (node (node (node (lf 11074084997) (lf 3342709) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678565896) (lf 1157532865501102088) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 127552744914956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930637) (lf 11409473578) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049483) (lf 9150566931048665137180) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 1157552658589745188) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 78073245368334) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69827109511255)) (node (node (lf 417813) (lf 7600977387255553949740) (lf 417813) (lf 417813)) (node (lf 65424633258023) (lf 141303082811500) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368581) (lf 13288128532) (lf 14564368581) (lf 14564368581)) (lf 3211535)) (node (node (lf 846764701413228684) (lf 8043699252721969889338) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325111) (lf 8560172030501967134728) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 11006263332) (lf 8523604055) (lf 8523604055)) (lf 3260741))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 76974471397388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906121) (lf 6051225688587089690638) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 1062960569982206002) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 9371864810638310735902) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 17248337958) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967755) (lf 882795691481792532) (lf 131405666967755) (lf 131405666967755)) (lf 140754200232120)) (node (node (lf 14429905055) (lf 7896026214343152943150) (lf 14429905055) (lf 14429905055)) (node (lf 16711622839) (lf 7305550239107557474312) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 15972810772) (lf 8120901719) (lf 8120901719)) (lf 3375389)) (node (node (lf 14966579343) (lf 9371864833728054919240) (lf 14966579343) (lf 14966579343)) (node (lf 1564849) (lf 78074720927756) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 93469628776486) (lf 778329) (lf 778329)) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 8043618164838932889616) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 1157532865903755278) (lf 1417261) (lf 1417261)) (node (lf 113263389532298) (lf 765690009897746446) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654084813006) (lf 950322) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 96217938927759) (lf 8855220874082240544808) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 141303216980018) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 882798990016725012) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140203773386943)) (node (node (lf 2080612379) (lf 9371873826633658515502) (lf 2080612379) (lf 2080612379)) (node (lf 855787295844155546) (lf 1062924286098046984) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9150562459341049888920) (lf 8781415875692177211418) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3309863)) (node (node (lf 160532187676709) (lf 9372026965513663807564) (lf 160532187676709) (lf 160532187676709)) (node (lf 178125984563269) (lf 693631311784656908) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105553) (lf 111061815083046) (lf 2105553) (lf 2105553)) (lf 3473761))) (node (node (node (lf 11476787339) (lf 9372026936926361485336) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 2105364) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 882783600075374606) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 13288505414) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9346855575561) (lf 9150548923247225389096) (lf 9346855575561) (lf 9346855575561)) (node (lf 1378133375436881971) (lf 1157554859894734918) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432137) (lf 7919255572) (lf 14027432137) (lf 14027432137)) (lf 3350935)) (node (node (lf 120409073901723) (lf 9372080995515052818484) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 91268592222216) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 127553684439066) (lf 8389369933) (lf 8389369933)) (lf 3277107)) (node (node (lf 100617059360903) (lf 9372081028500401651824) (lf 100617059360903) (lf 100617059360903)) (node (lf 179226167328839) (lf 765688910386118668) (lf 179226167328839) (lf 179226167328839)) (node (lf 131957033337000) (lf 107763548586026) (lf 131957033337000) (lf 131957033337000)) (lf 3178861)))) (node (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 1157554855733985288) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 747675606019375118) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314407980) (lf 1062957271447273522) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95117487743109) (lf 9372080982320913285148) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 141298250989604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523106831) (lf 84665750994964) (lf 44535523106831) (lf 44535523106831)) (lf 1684415537923154006)) (node (node (lf 5704458261) (lf 9298077842039919706156) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 17248927854) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 111058459639828) (lf 65426915254343) (lf 65426915254343)) (lf 3375377)) (node (node (lf 1302559) (lf 8855364999165921312826) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 107761266884616) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 111061680865316) (lf 8523603999) (lf 8523603999)) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 1157552656979132428) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 693632415725469710) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574799) (lf 13556596786) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603766799) (lf 8043735266125826129950) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 1157552658992398378) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 11006148628) (lf 131405666967695) (lf 131405666967695)) (lf 14020102025498824900668)) (node (node (lf 117659959230598) (lf 8043618181331607306286) (lf 117659959230598) (lf 117659959230598)) (node (lf 12416524441) (lf 8781289765007005958152) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 6272631660065350516762) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 270365) (lf 8855401035659521736776) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 765688905285664780) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 1044926379994791974) (lf 1827037) (lf 1827037)) (lf 3391821))) (node (node (node (lf 110512261177481) (lf 9371864802941729341456) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964965) (lf 1157554856136638478) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162635) (lf 909805195020877838) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654017433774) (lf 127556503011396) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 113810124955787) (lf 7527172394363048755240) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702697) (lf 409633) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 1062942977795899412) (lf 7583965263) (lf 7583965263)) (lf 2105473)) (node (node (lf 6107144219) (lf 9298239972726016966702) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 6272586614173472079880) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 891797393312727066) (lf 121510733373595) (lf 121510733373595)) (lf 3522857)) (node (node (lf 810742502202318980) (lf 9150666037728258162766) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112713432342661) (lf 738667308058443788) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 882798990016790570) (lf 1908841) (lf 1908841)) (lf 3162467))) (node (node (node (lf 13624500363) (lf 8043492070646436053020) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 1157554856941944858) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 8560181040999756775438) (lf 130306960629963) (lf 130306960629963)) (node (lf 9445818464107210014896) (lf 1071967769774112842) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 82208726765350394861289480) (lf 9372080988917983051816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64324987412501) (lf 1157552661139882058) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 1044942872669356052) (lf 14027399313) (lf 14027399313)) (lf 3514795)) (node (node (lf 981886983818403978) (lf 9150512902146787754038) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091037) (lf 8781415865796572561416) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 10335731738) (lf 14832853197) (lf 14832853197)) (lf 3473717)) (node (node (lf 100066833784966) (lf 141298653020193) (lf 100066833784966) (lf 100066833784966)) (node (lf 117661570236615) (lf 909804095509250060) (lf 117661570236615) (lf 117661570236615)) (node (lf 7449976939) (lf 108863060230186) (lf 7449976939) (lf 7449976939)) (lf 3211631)))) (node (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 17248092168) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 891790796242714638) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 13153894450) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552868493) (lf 7600842271570151194654) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 1157518573862993958) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 1044919782924828692) (lf 52232104534031) (lf 52232104534031)) (lf 66528440393833)) (node (node (lf 29139004497941) (lf 9371873825534146887724) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 630578715964833800) (lf 3825639465) (lf 3825639465)) (node (lf 1777879) (lf 1071984262045827092) (lf 1777879) (lf 1777879)) (lf 3490065)) (node (node (lf 10551816850933027127310) (lf 9298140900131284402234) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 17114325167) (lf 111059801817096) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 765703199473877030) (lf 14967070879) (lf 14967070879)) (lf 3342663))) (node (node (node (lf 92918464454791) (lf 8043492064049366286352) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342130966965370923) (lf 10805673996) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 58829174317131) (lf 738668412133474318) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324271) (lf 15570108466) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1216014782356914191) (lf 9298140884738121613342) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8781505959783715618958) (lf 11409825834) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491851) (lf 891803990382395412) (lf 131406606491851) (lf 131406606491851)) (lf 139104127525053)) (node (node (lf 10330573028833030774804) (lf 7600959373956556062766) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 34638576050203) (lf 738665108095533064) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 747682203894595610) (lf 16711885015) (lf 16711885015)) (lf 3178789)) (node (node (lf 1319069) (lf 9372026963314640552008) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 909804095509004300) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 11140481062) (lf 1826977) (lf 1826977)) (lf 3391829))) (node (node (node (lf 7379454317793297612932) (lf 8043492068447412797464) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90673421238059478307651596) (lf 141298384551956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 78073110609934) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991999184976) (lf 1071964471373447236) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 113811198828687) (lf 9371846801737359360040) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686289) (lf 1157536168062566468) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 11408850964) (lf 5436448785) (lf 5436448785)) (lf 1056881)) (node (node (lf 50031738740763) (lf 9371765743541136310324) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 8559982879317617229832) (lf 4094009373) (lf 4094009373)) (node (lf 14698504347) (lf 1071941381091901466) (lf 14698504347) (lf 14698504347)) (lf 3309867)) (node (node (lf 98967590576260) (lf 9372081009808703979598) (lf 98967590576260) (lf 98967590576260)) (node (lf 112163609419908) (lf 7231871351402665394188) (lf 112163609419908) (lf 112163609419908)) (node (lf 66527500509225) (lf 1062942977795964970) (lf 66527500509225) (lf 66527500509225)) (lf 3309923))) (node (node (node (lf 42333143965709) (lf 9371765730346996776988) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 10805788698) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 8707773007988211138574) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727597867093) (lf 129757942218856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849055752) (lf 9297942734051098345516) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103366442524836) (lf 141300801126474) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794261) (lf 107760058925076) (lf 1794261) (lf 1794261)) (lf 3211529)) (node (node (lf 51129237069845) (lf 9150666024534118629430) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 882780298319118344) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 747687705881919524) (lf 16980353237) (lf 16980353237)) (lf 3440961)) (node (node (lf 31338833174565) (lf 17247928353) (lf 31338833174565) (lf 31338833174565)) (node (lf 117661570228358) (lf 76973598982156) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449960491) (lf 8781695107665167712298) (lf 7449960491) (lf 7449960491)) (lf 3441009))))) (node (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 1157516372826439688) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 909804098328018956) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 1071950177722286122) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1207006484530167821) (lf 8043699236229295472668) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8707709974640019669132) (lf 1157532867380150308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 8781713106670514438158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1675407239156768820) (lf 15838658668) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674638256168252850312) (lf 9371765739143089799212) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103366442524836) (lf 141302814392424) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135043605) (lf 1071965570347876372) (lf 64327135043605) (lf 64327135043605)) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 8855337977568157040698) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 1071931485487251464) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 891802890870865956) (lf 6376087639) (lf 6376087639)) (lf 3178821))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 128105521160329) (lf 1157516373094875148) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 78073110364174) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957301805228) (lf 108859436351538) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 6346382602072256233604) (lf 9371783745845017919518) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015105904783) (lf 1157554857747251238) (lf 105015105904783) (lf 105015105904783)) (node (lf 61029271330831) (lf 10334978068) (lf 61029271330831) (lf 61029271330831)) (lf 113643749955257345633878072)) (node (node (lf 14429708441) (lf 9372080991117006307372) (lf 14429708441) (lf 14429708441)) (node (lf 12416639157) (lf 639585915219591176) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 15838576660) (lf 14967038151) (lf 14967038151)) (lf 3473689)) (node (node (lf 12819095707) (lf 8855355999663247949896) (lf 12819095707) (lf 12819095707)) (node (lf 96718788214909369626001440) (lf 6272532573176966791180) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 8707628905994274553894) (lf 14966972575) (lf 14966972575)) (lf 3539273))) (node (node (node (lf 92918464454789) (lf 7600842263873569800208) (lf 92918464454789) (lf 92918464454789)) (node (lf 95669055742090) (lf 1157516373229092878) (lf 95669055742090) (lf 95669055742090)) (node (lf 113813212455051) (lf 765690005334343694) (lf 113813212455051) (lf 113813212455051)) (node (lf 140203907735727) (lf 130849669234738) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87420906365063) (lf 7379481348182792060968) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583703087) (lf 141300800766002) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 91267250044948) (lf 131405532684431) (lf 131405532684431)) (lf 14093889002893308969054)) (node (node (lf 14564139161) (lf 8855364992568851546158) (lf 14564139161) (lf 14564139161)) (node (lf 855787295844155546) (lf 891787497707831304) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885001) (lf 7231889373497756303386) (lf 16711885001) (lf 16711885001)) (lf 3162407)) (node (node (lf 1315079681447624741) (lf 9298086866831360507980) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 9395404812) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 107763280150566) (lf 1777873) (lf 1777873)) (lf 3318163))) (node (node (node (lf 11476770955) (lf 8043618169236979400728) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 141303216979988) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114897932) (lf 8560172033800502018062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192107241) (lf 111063962566726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600842271574581174406) (lf 8855364989270316662824) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3691421747) (lf 17248583748) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 129749620244500) (lf 14027448521) (lf 14027448521)) (lf 3187075)) (node (node (lf 120409073885339) (lf 9150666023434607001652) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 6272640657369000624136) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 8781541976481743814682) (lf 6241820749) (lf 6241820749)) (lf 3506477)) (node (node (lf 161631833538599) (lf 9372026973210245202010) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 7305676342096147333132) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132506789159081) (lf 7453367404769078444074) (lf 132506789159081) (lf 132506789159081)) (lf 3309929)))) (node (node (node (node (lf 13221568645) (lf 3211639) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 1157533965012746248) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 130851279847436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930605) (lf 891820483057057842) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093899) (lf 9298140883638609985564) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049810471) (lf 1157554857613033508) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898083468) (lf 9530425358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69827109511223)) (node (node (lf 417819) (lf 7896125292435443646508) (lf 417819) (lf 417819)) (node (lf 12416639143) (lf 17248911468) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 1044946171204288532) (lf 14832804037) (lf 14832804037)) (lf 3244303)) (node (node (lf 990895282853224602) (lf 9150503897146556252218) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 8707745983091911983112) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 8560172045895129923620) (lf 6376054815) (lf 6376054815)) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118005452542083208) (lf 882794047046451212) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769540) (lf 693632411296284686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574827) (lf 1071967769371164722) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980775231620) (lf 8043708244528061857822) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 1157532867782803498) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300559) (lf 891802890870751252) (lf 114912858300559) (lf 114912858300559)) (lf 2072701)) (node (node (lf 100066162573446) (lf 9150404811357684154414) (lf 100066162573446) (lf 100066162573446)) (node (lf 12416622761) (lf 7453124191697502322696) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 7919796244) (lf 8120901717) (lf 8120901717)) (lf 3391773)) (node (node (lf 8191210140627843104910) (lf 8855365006862502707272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 693631310173995020) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 882796790993535014) (lf 761937) (lf 761937)) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 7600959357463881646096) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941055131685) (lf 1157533965415399438) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860459298954) (lf 93468018163726) (lf 119860459298954) (lf 119860459298954)) (node (lf 139654084812974) (lf 966706) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 113810124972175) (lf 9150368779262130241576) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703081) (lf 7785037857) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 891806189405683732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140754603065566)) (node (node (lf 32437673631771) (lf 9150548926545760272430) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366643761306) (lf 1071931485487005704) (lf 103366643761306) (lf 103366643761306)) (node (lf 1794139) (lf 765696606833295386) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 99517413531813) (lf 9298276018015710412876) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521434181) (lf 8707556834106585333772) (lf 178126521434181) (lf 178126521434181)) (node (lf 1712289) (lf 127554489745446) (lf 1712289) (lf 1712289)) (lf 3490145))) (node (node (node (lf 13624270987) (lf 9372080980121890029592) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884139) (lf 1157533966220705818) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793849541) (lf 882783600209592334) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074417) (lf 13288521798) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26939175854093) (lf 9298239969427482083368) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 1157555959406379078) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 409620) (lf 16174948557) (lf 16174948557)) (lf 3416479)) (node (node (lf 837756402579759242) (lf 9371846809433940754486) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091061) (lf 765686706799460360) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1062934182374506522) (lf 6241755165) (lf 6241755165)) (lf 3326259)) (node (node (lf 819750800968704134) (lf 9372081032898448162936) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393167559) (lf 93467883945996) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355079848104) (lf 8560181056392919564330) (lf 136355079848104) (lf 136355079848104)) (lf 3244397)))) (node (node (node (node (lf 882795696314450053) (lf 3424633) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 128104984289447) (lf 1157555955245629448) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 765690004797292558) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749316948012) (lf 1071964470836232242) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112709673787525) (lf 8043537107742221467678) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510375) (lf 11007172644) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534087) (lf 882790193923571732) (lf 52232104534087) (lf 52232104534087)) (lf 1684415537923153974)) (node (node (lf 3557007381) (lf 9371864818334892130348) (lf 3557007381) (lf 3557007381)) (node (lf 3825655849) (lf 2105460) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907527) (lf 111058593857556) (lf 65427317907527) (lf 65427317907527)) (lf 3408145)) (node (node (lf 34636696870927) (lf 9371873833230728282170) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 8560181037701221892104) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1062939679932645412) (lf 14967070935) (lf 14967070935)) (lf 3227975))) (node (node (node (lf 1188972293469110281) (lf 3506559) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 32438747504683) (lf 1157554856002420748) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769480) (lf 693632415859687438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574767) (lf 1062977062656868402) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789811215) (lf 8043744273325080887326) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 1157554858015686698) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 765703198936973332) (lf 122609439695047) (lf 122609439695047)) (lf 14020102025498824769596)) (node (node (lf 117659959279750) (lf 8855274920576303972398) (lf 117659959279750) (lf 117659959279750)) (node (lf 16711622825) (lf 639585921796259848) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 8707601877799440515098) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522845)) (node (node (lf 270361) (lf 9150548940839411433544) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 76969169551372) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 1062940778772709414) (lf 1827033) (lf 1827033)) (lf 3457357))) (node (node (node (lf 110512261243017) (lf 9372026932528314974224) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964941) (lf 1157555955648282638) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 1044913185855258638) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 1062957271984472132) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697611) (lf 7600959370658021179432) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 1318962) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 1071950177184858132) (lf 5436465169) (lf 5436465169)) (lf 1056895)) (node (node (lf 50031738724379) (lf 9372026949020989390894) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 693629112761401352) (lf 4094074925) (lf 4094074925)) (node (lf 14967070923) (lf 909811792090644506) (lf 14967070923) (lf 14967070923)) (lf 3162411)) (node (node (lf 98967590600869) (lf 9298239990318203011150) (lf 98967590600869) (lf 98967590600869)) (node (lf 117111478853765) (lf 738667312487628812) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 891806189405749290) (lf 66528037642313) (lf 66528037642313)) (lf 3195235))) (node (node (node (lf 7453250302387237781643) (lf 9371657643955939688476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1157555956453589018) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 8781541969884674048014) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445818464107209818288) (lf 130855440597066) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 82209907356971112272592904) (lf 7527055302971760164908) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 1157554860163170378) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 1062957271447273492) (lf 16174948497) (lf 16174948497)) (lf 3547567)) (node (node (lf 981886983952621706) (lf 9371873831031705026614) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9298010295745849426076) (lf 765686711228645384) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 6272640672762163413028) (lf 16980353243) (lf 16980353243)) (lf 3359035)) (node (node (lf 100067236438150) (lf 141302814277665) (lf 100067236438150) (lf 100067236438150)) (node (lf 963883583378350214) (lf 1044912086343630860) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7315742795) (lf 909820591002435626) (lf 7315742795) (lf 7315742795)) (lf 3244399)))) (node (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289445) (lf 1157503178955145228) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 909805195020632078) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 909835981346619442) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293049477) (lf 8043564129339985739806) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221927) (lf 1157532867514368038) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556239) (lf 1062934181702746132) (lf 61028197556239) (lf 61028197556239)) (lf 66528306077785)) (node (node (lf 46731190542357) (lf 9150539918246993887276) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 6272523563778688778248) (lf 8120639541) (lf 8120639541)) (node (lf 14564384967) (lf 127551134302228) (lf 14564384967) (lf 14564384967)) (lf 3522833)) (node (node (lf 10551960966121102983182) (lf 9371927876426256826426) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 17114325151) (lf 127552476479496) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 7231889380094826070054) (lf 14967038159) (lf 14967038159)) (lf 3375433))) (node (node (node (lf 110510650499207) (lf 6641584550441164013584) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816082665643) (lf 17248124940) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246156383649867) (lf 6272640660667535507470) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 69826438094895) (lf 1071986461069115442) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1216014783430656015) (lf 9371927861033094037534) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8781505959233624260750) (lf 17248370730) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439694991) (lf 909818389160312852) (lf 122609439694991) (lf 122609439694991)) (lf 140754468831452)) (node (node (lf 10330573028833030774792) (lf 8855337970971087274030) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 32439015923739) (lf 747672307484491784) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 7231871359099246788634) (lf 14564384921) (lf 14564384921)) (lf 3195173)) (node (node (lf 1319065) (lf 9298276015816687157320) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 1044912086343385100) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 8560172046994641551398) (lf 1810649) (lf 1810649)) (lf 3539285))) (node (node (node (lf 7379454317793767399558) (lf 7527046284777389129752) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90673421238059478307602444) (lf 141300398063636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 78073244827662) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991999184944) (lf 130855037943876) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6420178585566483398790) (lf 8855355982071061905448) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686381) (lf 1157552660737228868) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 107756703334420) (lf 7583965257) (lf 7583965257)) (lf 2105599)) (node (node (lf 6107389979) (lf 7527172400960118521908) (lf 6107389979) (lf 6107389979)) (node (lf 8389107757) (lf 84671522357256) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253801626) (lf 84670180376602) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326251)) (node (node (lf 1368103) (lf 9372026969911710318676) (lf 1368103) (lf 1368103)) (node (lf 116561655931012) (lf 8560036924712169029644) (lf 116561655931012) (lf 116561655931012)) (node (lf 1621361844068098120) (lf 1071950177184923690) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3342691))) (node (node (node (lf 42334217707533) (lf 8043618171436002656284) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 17248239642) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 909805197839646734) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867061) (lf 130857453863016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 9371729710346070769708) (lf 79724190736521) (lf 79724190736521)) (node (lf 103366442524836) (lf 17248632906) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794263) (lf 13153894420) (lf 1794263) (lf 1794263)) (lf 3293449)) (node (node (lf 51129237069837) (lf 9372026953419035902006) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 891787497708077064) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 91270471270436) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 22542605918217) (lf 1319041) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 9395650572) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 127554758180906) (lf 7181262891) (lf 7181262891)) (lf 3457393))))) (node (node (node (node (node (lf 9262121092) (lf 3277173) (lf 9262121092) (lf 9262121092)) (node (lf 89462576903014139050622984) (lf 1157518571849728008) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259986953) (lf 909804098462236684) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 130853293113386) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95117487743115) (lf 9371864809538799108124) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 1157533966891794468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 1062927585304739854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1675405039931916340) (lf 15972860014) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252833928) (lf 7527172396562072010796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 17248878696) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230484) (lf 108859436351508) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3293453)) (node (node (lf 121508719730843) (lf 9150485882748046737466) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 74774575726600) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 909817289648783396) (lf 6376087583) (lf 6376087583)) (lf 3195205))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 1157518572118163468) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 78073244581902) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554371571884) (lf 13288128562) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7526974222789667537028) (lf 8043681222930297585694) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458746027) (lf 1157555957258895398) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929465358) (lf 747687700647411732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140754200363224)) (node (node (lf 14429659271) (lf 7600869301964008489006) (lf 14429659271) (lf 14429659271)) (node (lf 12416639145) (lf 639585917232857096) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 130849669234708) (lf 5973401685) (lf 5973401685)) (lf 3490073)) (node (node (lf 14966579355) (lf 9150503904843137646664) (lf 14966579355) (lf 14966579355)) (node (lf 1564861) (lf 639588116256112652) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 8781415882289246978086) (lf 17114587295) (lf 17114587295)) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 9371765723749927010320) (lf 110510650499205) (lf 110510650499205)) (node (lf 102266125508746) (lf 1157518572252381198) (lf 102266125508746) (lf 102266125508746)) (node (lf 120410282221707) (lf 7231889366900686536718) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507191861423) (lf 15972810802) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96216999387271) (lf 7527055300772736909352) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 141302814277682) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 11140382740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14093889002892771967038)) (node (node (lf 972878685320454280) (lf 9150512897748741242926) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 104466222637226) (lf 909801896485748744) (lf 104466222637226) (lf 104466222637226)) (node (lf 14564270233) (lf 7305676349792728727578) (lf 14564270233) (lf 14564270233)) (lf 3211559)) (node (node (lf 160531650773029) (lf 9371927886321861476428) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 6051225687487578062860) (lf 1613893) (lf 1613893)) (node (lf 2105561) (lf 8560181054193896308774) (lf 2105561) (lf 2105561)) (lf 3408225))) (node (node (node (lf 13624254603) (lf 9150503878454858579992) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 17247928340) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 8707745986390446866446) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107217) (lf 127556637229126) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600842271574514024582) (lf 9150512894450206359592) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959857203) (lf 1157536168196784198) (lf 3959857203) (lf 3959857203)) (node (lf 16174948559) (lf 130849266090004) (lf 16174948559) (lf 16174948559)) (lf 3219847)) (node (node (lf 102815008776331) (lf 9372026952319524274228) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 747672308289945608) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 108861986488346) (lf 8389369941) (lf 8389369941)) (lf 3457327)) (node (node (lf 100617059377319) (lf 9372081016405773746266) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 7453250294686092181516) (lf 179225630408775) (lf 179225630408775)) (node (lf 136355549880520) (lf 8707746001783609655338) (lf 136355549880520) (lf 136355549880520)) (lf 3342697)))) (node (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 1157536164036034568) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 9396207628) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722466349) (lf 909834881834975282) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835723) (lf 9371927859933582409756) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049810447) (lf 1157555957124677668) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 747682203089190932) (lf 1695823) (lf 1695823)) (lf 66528440148023)) (node (node (lf 1946361877) (lf 8855355984270085161004) (lf 1946361877) (lf 1946361877)) (node (lf 12819292327) (lf 141303217029230) (lf 12819292327) (lf 12819292327)) (node (lf 120960776315076) (lf 1062960569982205972) (lf 120960776315076) (lf 120960776315076)) (lf 3293455)) (node (node (lf 8117414157133615939724) (lf 9371864826031473524794) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 8781532959386884407304) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 882795694837497892) (lf 8523604047) (lf 8523604047)) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034123400) (lf 1157532865769537548) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7969930299079227113608) (lf 7231817309306648477710) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856929871) (lf 111058459639858) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046286980976582788) (lf 8855364983772758523934) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 1157533967294447658) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 909817289648668692) (lf 131405666967751) (lf 131405666967751)) (lf 68727329366109)) (node (node (lf 117658348617862) (lf 9371765740242601426990) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416622745) (lf 8559928836122088685576) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 950292) (lf 8120901705) (lf 8120901705)) (lf 3440925)) (node (node (lf 1318945) (lf 9150512912042392404040) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 738667307118788620) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 891803990382493734) (lf 729169) (lf 729169)) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 9150485859658302554128) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124898341) (lf 1157536164438687758) (lf 33538124898341) (lf 33538124898341)) (node (lf 119860593516682) (lf 882783596854001678) (lf 119860593516682) (lf 119860593516682)) (node (lf 131957436039342) (lf 8781560013969997512772) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 113811198713999) (lf 9150404808059149271080) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703057) (lf 17247928370) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 909820588183601172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140754602934462)) (node (node (lf 50029859676187) (lf 9371909855430677545006) (lf 50029859676187) (lf 50029859676187)) (node (lf 104466155389082) (lf 74774575480840) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853195) (lf 93468823470106) (lf 14832853195) (lf 14832853195)) (lf 3457321)) (node (node (lf 95119098552453) (lf 9372062994310682837068) (lf 95119098552453) (lf 95119098552453)) (node (lf 178126521466949) (lf 8781343810401557757964) (lf 178126521466949) (lf 178126521466949)) (node (lf 9445732885817342951584) (lf 129753513033766) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3514795))) (node (node (node (lf 11476885643) (lf 6346391615862070296604) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 1157536165243994138) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 107761669537806) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057856721) (lf 127556905664586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361898509) (lf 9372026945722454507560) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 141300532674630) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 891820483057057812) (lf 14027432081) (lf 14027432081)) (lf 3449251)) (node (node (lf 981871590655615114) (lf 9371864823832450269238) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12684992669) (lf 7231889363602151653384) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 129752707727386) (lf 8389369885) (lf 8389369885)) (lf 3391797)) (node (node (lf 100067236446375) (lf 141296371245064) (lf 100067236446375) (lf 100067236446375)) (node (lf 113812943986823) (lf 882782497342373900) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621220008) (lf 891806192492920874) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309933)))) (node (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 141296371925000) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 78068681179150) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845393964) (lf 107759924707378) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 95118293082253) (lf 6862963501421172195358) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510351) (lf 17248321572) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197556295) (lf 891797393312530452) (lf 61028197556295) (lf 61028197556295)) (lf 1684412239320891446)) (node (node (lf 5704491029) (lf 8855364991469339918380) (lf 5704491029) (lf 5704491029)) (node (lf 3825655833) (lf 2105462) (lf 3825655833) (lf 3825655833)) (node (lf 1540295950055702615) (lf 13556596756) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 3440913)) (node (node (lf 52228882915343) (lf 8855419042361449857082) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 108860778528776) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 129753378816036) (lf 14967070927) (lf 14967070927)) (lf 3260743))) (node (node (node (lf 1188989886728896521) (lf 3539327) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1342130966160048171) (lf 1157555955514064908) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8560262142083443753096) (lf 84671925010446) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856700463) (lf 1071984262045827122) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863553039) (lf 8855419026968287068190) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 1157555957527330858) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717255) (lf 91262820859924) (lf 131405532717255) (lf 131405532717255)) (lf 14020102025498287898684)) (node (node (lf 1253401) (lf 9150422825756193669166) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 78074452492296) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 8781388854094412939290) (lf 14564384981) (lf 14564384981)) (lf 3359007)) (node (node (lf 270353) (lf 9150666034429723279432) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 882782497342128140) (lf 2105533) (lf 2105533)) (node (lf 1827025) (lf 1071947978161668134) (lf 1827025) (lf 1827025)) (lf 3490125))) (node (node (node (lf 6198790635083801870468) (lf 9372080975723843518480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 141296774578190) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1062927584633176078) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 1062957272118689860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113810124955783) (lf 7896107275837910876200) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686383) (lf 2105394) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 93466273333268) (lf 5436448841) (lf 5436448841)) (lf 1056893)) (node (node (lf 3959676955) (lf 9372062977818008420398) (lf 3959676955) (lf 3959676955)) (node (lf 4094074909) (lf 7231817306008113594376) (lf 4094074909) (lf 4094074909)) (node (lf 14967070875) (lf 1044919782925025306) (lf 14967070875) (lf 14967070875)) (lf 3195179)) (node (node (lf 94569275629700) (lf 9372026966613175435342) (lf 94569275629700) (lf 94569275629700)) (node (lf 116561924391109) (lf 6272640659568023879692) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642281) (lf 909820588183666730) (lf 66528037642281) (lf 66528037642281)) (lf 3228003))) (node (node (node (lf 1155085) (lf 9371720694350722990108) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 141297579884570) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 891790799464349710) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464106941382832) (lf 13556940874) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 82209907429036952849072140) (lf 7600842279266732589100) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93091568025198314593337364) (lf 1157555959674814538) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602709) (lf 1071964470836232212) (lf 14698602709) (lf 14698602709)) (lf 3383707)) (node (node (lf 1286173) (lf 9371900852629469298742) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 765686711362863112) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 747687701452734500) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 1384489) (lf 141303082745889) (lf 1384489) (lf 1384489)) (node (lf 113263121064070) (lf 1062926485121548300) (lf 113263121064070) (lf 113263121064070)) (node (lf 7315742763) (lf 909820591136653354) (lf 7315742763) (lf 7315742763)) (lf 3285391)))) (node (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 101716168319113) (lf 141296639574028) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 1044913185855012878) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 1044943972181000242) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 8043600158137004769310) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015105904807) (lf 1157533967026012198) (lf 105015105904807) (lf 105015105904807)) (node (lf 61029271330887) (lf 1071941381091704852) (lf 61029271330887) (lf 61029271330887)) (lf 66528306077753)) (node (node (lf 46732801155093) (lf 9298113870836938735660) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 630578717978099720) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 15570108436) (lf 14967038151) (lf 14967038151)) (lf 3375385)) (node (node (lf 10551960982613844549658) (lf 9150666026733141884986) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 9371806279240076607646) (lf 129751499767816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587351) (lf 7305676356389798494246) (lf 17114587351) (lf 17114587351)) (lf 3424585))) (node (node (node (lf 92919001325703) (lf 6641602564839673528336) (lf 92919001325703) (lf 92919001325703)) (node (lf 96218878664843) (lf 141296773791758) (lf 96218878664843) (lf 96218878664843)) (node (lf 1486246157188956235) (lf 747675606824828942) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13503584177088541573198) (lf 129750157590578) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1216014783430770703) (lf 9372026940224896368670) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288719405) (lf 141300532297778) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 1044926379994693652) (lf 131405532717199) (lf 131405532717199)) (lf 140754468700348)) (node (node (lf 84628054252200188107194376) (lf 9150485876150976970798) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11584834534455804051482) (lf 765686706262409224) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368585) (lf 8560036932408750424090) (lf 14564368585) (lf 14564368585)) (lf 3227941)) (node (node (lf 1319057) (lf 9372062992111659581512) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1062926485121302540) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 8707745999584586399782) (lf 1810641) (lf 1810641)) (lf 3424599))) (node (node (node (lf 7379454317793767399556) (lf 7600842268271616311320) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292645) (lf 141300532297748) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 9529868302) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991998988336) (lf 107760059318340) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7600770206283894702214) (lf 9150503887250951602216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879653521) (lf 1157554859760517188) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 108856349179924) (lf 5436416017) (lf 5436416017)) (lf 2105597)) (node (node (lf 102815008792731) (lf 9371864822732938641460) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 738665109035188232) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 10335174682) (lf 6241869901) (lf 6241869901)) (lf 3375405)) (node (node (lf 30239724216359) (lf 9372081013107238862932) (lf 30239724216359) (lf 30239724216359)) (node (lf 116561924366468) (lf 91268860657676) (lf 116561924366468) (lf 116561924366468)) (node (lf 1621361844068098088) (lf 93466273398826) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178857))) (node (node (node (lf 42334217805837) (lf 9371783744745506291740) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1157516374705487908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 909805197973864462) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528305913909) (lf 15570206824) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6493974569610265067656) (lf 7822230229749414133804) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12617973941) (lf 1157554862176436328) (lf 12617973941) (lf 12617973941)) (node (lf 14631485652) (lf 909835981346619412) (lf 14631485652) (lf 14631485652)) (lf 3326217)) (node (node (lf 51129237020685) (lf 9372062982216054931510) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 909801896485994504) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 765702099962249252) (lf 16980353229) (lf 16980353229)) (lf 3506497)) (node (node (lf 57727112241189) (lf 1157502079175065608) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 107761535320076) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535279146) (lf 8781713122063677227050) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p32538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec37788151f723edc4bb867b0a5a1a927dec3cd1f773adc3c84fb986420c8c468805510c53ede7918a1315fe109c7d7465d9e461b74371897d0da6172c2e085b90cc6197426c84d309c218ac4b78975108e123407e84ce9f6b0b3416788d100a6211a7d9c5c707860ef40a34fb19e461b74371897d0dbe26041e8896f0c16284c2138afe9f5f171c2e0850e9f5b138407d4fab8e4204ea7d4c2cf09c2198a7d3c3590d713e9643d80a303213e8e1af856f0d4a1ae44098f71904a208a791c6e30dbe18843118f710c021b74370897f12fa260436985c107860edc79188d106420b347d08fa30d4a204c40a86ed0dde208c3fd86630b5a138435c884706be026c7c24fa38dba1b844bf852b0a5a25e427c89769f431b7c36e86e112fe26041de83b70cfa0bfc4ad4f9f9d3208e27cecf99108e00b47cdc14710c53e662e583c30782026c0834f978ba21f4c372873b03953e563c78f939dde072a7c8cf0903c53e3e3a08f058f8a1e323a1c7431e0a0f3a7c6c67d0bce2c0a791c6e30dbe188c36e86e112fe26041de8f229ee31b74370897f0dbe2604371897d0bae23441de86231e473c8c4ad867d16292b3e33e8acf1ee22a427c5c65f016218ac15c4f898dbe1b744c086e112fe25dc33d8a569f0f1bd43944f85832221ea7c1c041009a001a7c0c0691d5d29a6534869b14c13dfe4ba859111413df61e58f7b8ba21e147bcc81f0fa53dd655a8a3504a22a3253bc6e30dbe188a52bc6dd076e17041e1819110f628e4533817914ee295c53386dd076e17041e1819110f63b4c08788629da7171c1e183bd0032051a52bc6dd0b820f0c1de83b714ce064443d8a57000e3b4c548830512b60bbc5674ed38dba171c1e183bd1da6002c4bb8147023a218a52bca390dba172c1e183c1076e295c037806902063dd40f98847042201e413e89049eef01bc0034a5795521b741e083af00de01a455c8a5705660a2c4974f7594ae1b742e583c30782285c08280eb108d3dce1db83af06913dc61778a669edf2bc424b8b129edb01a40ba4f6b834605ba7b4c6e30dba192a7b3c063000d2b462e585c70022002421b46f9903e1be23a6c74d15a20fa27b2c3c1075e00a401182b29ec70f041d78025003e0aca7b0c52307f53d7e01383fa9ebb01a40034f5b85ea072a7acca6502162b2a7abc6e30dbe18827aac38f02ce06b27a9c2d9039a089a36cc6d90a5616142d84f2f8a561b6418c83810d1e0e943518f2f0ef53d162758f449e6b16e436e8f349ea32f8c1458bda9e9f0ebc2dc81ac82c7058c0034f4d80c602a27a5c1bb06ca0e2c1e24f4985a20a0a7a2c3d1085d110e27285971e8a3ce42e78443145f14fc1ef46798dc613c433c4a2d945a28bc1e24f478dc619e27a2c5710ae60f7a7a1c77907493a5e2e88e97046d3d0632b86409e73139479c85ce9e7f157427f4f3d83ea089a79dc1cd04613ce620884c89e6f0fbc0034f358c9a133a799c06301493cc637a87d09e5f1bbc40a47cd904a1d82379c6f30f9a16c2796c5b509913cae2b5861104ba11943b287b78f9e1eda417c831105d3ca6412876e9e4f08bc01484349e4b0b641b481cd1443288c51083c4952b0b641b481cd04f91dc654a8a9707891cbe0c282f90e5e205c3b84f23839a0da417e4a9995322a6c1e24f218052001a78fc5fd0bea334a76dc5d11db6078278ec7490e1b203c386477590621dd2364c6d50d913c6e412872c9e330e943fe87ff0ef93c5e36b86db0c253c5641287f887e7104c1f947eb903e1faa789c28d0522291a788c5cb0b820064003800d00121232787c3c1076e004c00882869def3bdc1f347998f8a1e62786c28b04753c2e0f081c91e133b443a249e180c23b5a3aec6e30dc22782375c6eb0eb93c1e3ae83cb1e0b1bac3c74f03800e002c13e4ec18bfa1104760823a9d773aec1f34f018dd61d3277fc74d07d62b46375879a8e1720843854a7994f22b4277ec523004e04d253cc10d14f13bee00581d69df31b8c37085e70bd20ff40fb83e703c23bde3cc87c50e953bd600683da94db04345364ef3801a001a778c6e30dc217642ed897a93c317642ed89e09d673acc2e847ab901e1eaa777c6eb0e853bb637186df1db13bae37186df07820edc033801108e2188413f80ac9dd3094c773c1cb1dcb3b443aa4ee18dc61b7c77049718c7a18d44b84ee38032001a770c2690c453b7e20985e69dbb174476dc74710421f5276cc46f0c413b5e00880069dab047c5334ed38b8e1704009850e8ed33a443b44a6f821a29ba768c81f0e7529d653a810d15951c0640f87009d9f3afc21f4ecd9d2a1eaa3b5c7f70ed53b2e01e81049d9303f400b8ec780c20382762c5f90bf62ac24abc69112ad3b0e34789d89d671f6c3d6844091f71b8c36f8eb311f53ae675c83ca9d831d6c3d6c7c50f593afe3d685d10dd21f6a75ec0610046001a75dce9f0f513ae63d38eb7903e1e1275ac1f703c13ace37186df0c1e18444a948fb91f6182c47c4eb18eae1b9c3a381e09d5f007c0034ead82f20212755c0611d53005c0034ea780c2001a752c455079d3a8e12981ca9d431f5474fc8210f253a762e88e9704751d6640787588faf1f5c2e84e9b8dce1d1c0f24e998ba23a5e3ac8e95901e1f5a749c7571d2320843a34e8f8dc61b74151864c9d1b2acc1468b009d17137416685d90cc1) (ReplayFast.packedGroup 6 0x2a4411185f08f3f283450584031421197601d8006818f004c0068230811f0f041de8229045e002c754403f8dc61b8436f86dd0da6171c2e0898112fa25fc063896d09ba14bc2ea803f0cba2414164860d0cc61fec377879f011e2344206408f914201dc36e808f10c6031c4b685cb07860f04015802f020e211a450c6dd0dc625f4063896d09ba1b844bf85d50dbe260432e89050c1a1b4c16486630ff21bb43b08f23161619f44ad835d077a0edc12e81c10609197636e86e312fa1b844bf80c712da175479186df13020ef41db865d0cfa256c450896f0c162bfc182892f8dc61b840e685f091a30f1c28748a18dba1b844bf808f10c60c8c0da80c712da14bc371897d1142234404d8847059e3efc7d648d191421b74370897f0dbe260432e867d12b6023c43183230dc625f4063896d0baa14bc26e8f230b9617041e083b7091a0a1c1e381c1039a103446887a5059a082c3d0c6f50ea5197636e86e112fe023c43183230dc625f4063896d0baa14bc26e8f230dbe260436985cb0b822c2c352860b103225bc37887a11142103432e83c70919228636e808f10c6031c4b6802b005e3e64423408f8dba1b8c4be86df13023c8c7d08b0b0c1625bc450803f0b8e17042878ed31e1e001c0478a56914300fc36e86e312fa1b844bf80c712da175479186df1302171c2e083c3077a0edc482860d15fe2c2c33e895b0a1e0c140a3800d10f7088c0eb465d80ee1b74371897d0dc225fc063896d0baa14bc26e86d306461a9440a86ef0cba06d438b887b012e211c16780fa8cbb01dc36e86e312fa1b844bf80c712da175429786df13021b4c7d18f890c16211c04d896e81973b4c003403f8dba1b8c4be86e112fe031c4b685d51e461b7c4c0803f07ba3c3c48285670c1a2bfa01fc6dd12ee031c2b385c10b963c8c36e86df13021b8c4be80c712da032c4b7848d00ee120c03386e112fe17541e083bd15fe1834482809b0142028c423887b1f4a0c84191831d11a2218c4ad81cd046200fc00345678dc61b842f340cb8c160f2456f40c79e461b74370897f0dc625f436f89810ace25bc30580c712ee19ec58540c78dba1b8c4be856712de136436f89810c1615ac32e802b0da6172c2e385c107860edc4bc83c7019610d42e988a1018e211c16786630ff21bb43d9846500ee01ec7c240c78dba1b8c4be86df1302159c4b7860b0cba00ac79185cb07860f0408280c7019224bc4ba86510c6e2c22450c5cb0cba00ac2e380cb086a174c4bc83d5078e1b74371897d0ace25bc26c86df1302182c2b586d307860f04790807708ca1ecc37687f90cc60b3c42383f193c20412065c97907aa0f1c79186dd0dc625f436f89810ace25bc30589f709b215ac32e802b0dc225fc36983c1077a0ebc209802715fe175c4688231045e07d47908077114211941f887b30dda1c543e387f90b62032c42380a9059e03dc1338f8a81971b742e583c30782041406780cb1efd3c8636e856712de197401585cb07860f040838fc5108d25e632e802b0b8e172c217802707860ef40a385230265228601386dd0dc625f436f89810ace25bc305865d00563c8c2e583c30782018c0308f4f020a294c4508847016a25d41f681348acf197401586e30dc2172c2e3856712f20f442f4843692f31b74371897d0ace234432e802b0dbe26042e383c3077a25e43068f9d120925e636f86dd13021b844bf89770cf63c8c58545678ace3c8c58586dd0dc225fc36f89810b8e170433d897707a2143a2b3c65d00563c8c36e86e112fe1b8c4be86df1302172c2e385c1077a18347cd89051f32211c2b38483091a10dc217806700ee028405185d310f60fc47c4867d12b63c847a943f18dba1b844bf852b12f20fc40034f898dbe1b744c0835f0ade1b8c4be84e1059e06dc370897f0da60f0c7c44fa58dbe1b744c0835f0ade1b8c4be84e1059e06dc370897f0da60f0c33d852d1f131a9440988150dda1bbc39687170f92060c07b85b10292065c0588f4f1141159e36e86e312fa1b7c4c0860d120a3e6c32e802b0dc225fc36985c70b820f0c1de83b7078e0f444bb867b0a5a159c7c485d30d4a204c37687bb0a12051c431811d1f493e2636f86dd13020f444bb86e112fe19ec1e986e312fa1974015860d120a3c8c2e585c707820ef41db8435045e00a40fa8b030cae2c3c1518fb70505197679186dd0dc225fc371897d0dbe26041e083bd0cba174c2eb88d11f12284c118860d120a07344ad867d142d3e2636e86e312fa1b844bf865d0bae23447da8fb900aa0104029804d10c6211c0da853309c23e244b78fc31f8b1b74371897d0dbe26043058f230b820f0c1e083b7146a01ec03e887b120a063c7bb82829f131b74371897d0dc225fc32e85d711a2014c423805510c63ee47da8f230b9617047e2848d07a23e227e3c071000d3f1636e86e312fa1384370897f0a6606d47e1c0771f8303ec7dfc7170dde3ec6391813c8cbb3e6c32e8fb11f5d3e6e36e86e112fe171c1e183bd06463ee47cd4fb7811e001a32ec6dd0dc225fc4bb86df130219ec50b86dd0dc225fc4bb852d0dbe260433d86d30d4a205437787170dc625f432e860b12de18344828f230b9617047da8fad091a109c5814fad80ee026c42381b71f59197679186dd0dc225fc371897d0dbe26043698a1315fe10742138fb50cba)) (q (ReplayFast.packedGroup 6 0xf0c1e083b7020e0a1c42b892500fa183c51a48878dc61b7444348e3880a2ba2450c6e30dc217c436e89e910d623bc4dd85db00662842443c60b0c222482434c6e30dc2172c2e3842f0bcd218e1a4824890a719f476a40978dba1b7c4e880970dc2273c1de83b705fa2b3c4af481d804a001a40ac3bd076e0bea397c42707b51ba67c781c882ef1b8c370821b0bd1057e0af80971eae1b7436f89d10dc6272c2e083c307820edc14389150c1a3dd4374885302ee221c0c7806f000e00640af80971eae1b8c36e89cb0dbe27441db83c1050e24543068f750b820f0c374885302ee221c0c7806f000e28d454683bd142603ac5298021044e2a940fe88e28dd3025c7ab86e30dba272c36f89d1076e0f0414389150c1a3dd40af85cb0786041c08186b380d63aa20afc6b3012e3d5c36e86df13a21b8c4e586e10b820f0c1e083b702be1ba414389150c1a28d45098191110e01e442986f5808a011c2f846e982be1acc2e980971eae1b8436e89cf0dbe274437189cb0da6171c1e183bd00ee00244ad8a1313de051c3068869122a14cc19180930d4a214c40e82cf09c203ec373c6f50e39057e04b8f570dba1b7c4e886e31396171c1e183bd076e00ac0af814710d21b9c429809301222454443860d14c6046c48246e78dc21b744e783c3077a00ac2e3815f028e21a41918533002201dc35986e70ba63d5c36f89d10dc6272c16784e1005e1ba448a809d110e1cbc4af867d0236299a397c3b7012e0ef417d46e98da61834397866315be1fec1e586ef0f1a205437486a50e8219f40e4415f80560ef41e080970dba1b9c4718227000600047ab86df13a21b8c4e585cb0b820f0c1db8287020e2454429860d1eea28d403c80eb110e294c0c782a10482057c06e46e78dc207dc37386b3812e3d5c37086dd139e1b8c4e583c1076e1acc14388a111c6175c4318ad10012024c4d58a110062214a431c6e10dba273c37189cb1142238c2eb809715163d5c3598863000e009455181fd00322842455c02d1421228604b8f570d66218c1db83c1050e0ef4118822900361d7e00480068d67025c7ab86dd0dc2273c36f89d10dc6272c2e083c307820ef41db89150c1a2bfc2ea85d71356238c4c082310056014c026885302ee221c3598f751eee063a359c6e30dba272c42984e11eae1b7c4e889150c1a27dc1ae82c9012e1b4c03b895b01f61c5437688230d65180e75085d0812f1b8436e89cf0dc6272c04b88e30bae2c1c37086e30bd2025e301807703821b7437089cf0dbe274437189cb0da6025c4d584dd0baa1cbc48a81cd1f1a257a397c2c90c1a0d7412e866302c33c543b040978c0601dc0e086dd0dbe274437189cb012e00ac0298853036e0b3c27080fb0e2a1bb43b0816112be073448a860d06ba09720b0c6dd012e0154434805310a61b844e786df13a219f40b040978c06003c36e86e1139e1b7c4e885cb0b820f0c1e083b7012e19f44af81cd0ac2063403180a9000e007c08245618b960f0c1e080af015a018408240978c06003c03b81c10dc21b744e786df13a2172c2e383c307820ef42b08853020a018404b8887015a15bc1af81cd12be0c74397811b11411cbe0d9872e812f172c1e083c3020a02c4301807703823d5c36e86df13a21b8c4e586d30b820edc04b8915059218341ae89f704ba1d7c3b186f70de21cdc414818d0d7205242d4819d034622aa2b0c603001e17041e183b701d215840e680af0152250e031818c8ac31b742e383c3077a257c45081618dc21b744e7831d0dbe27441ac86e313960b3c0db80e90c06003c36985c107860edc29989790236221c0c680630152099c4fd86ed104605841d2877b0dde20544bf41618dba1b7c4e886d3128622ac0b089c70ac21ad24a1c6dd06fa0e144c789431ec6058a4fdc6e10dba273c18e86d3102625fe35285d31302001a4bcc6e10dba273c299831d0dbe27441ac81b703820be43b786ed1f55180e0e08f570dc21b744e786df13a21b8c4e585c70b820f0c1e083bd076e180c2e985d50bae26ac471897d10a625fc0db8979050607344af83590322221c4fd822f028e21a4747811b14ca195c53149fb863a00ac02a88690a66046c09f82f91e521c824c0c5cb0b8e0f041de80411e4d25e636e86e1139e1b8c4e586030baa26ac2eb88e312fa214c7ab86df13a217041e183b7122a183451a807912f125fe36e86e1139e1b8c4e586030baa26ac2eb88e312fa214c7ab86df13a217041e183b70cfa257c0e681d1122a05dc4bc497d8b960f0c1e08053020d25e60c888868f0b1b84373c6e30bd1180e58386dd0dc21b8c2e083c3076e064444385e90dba180c4af8b071eae1b7c4e886e31396172c1e183c1039a07441118915020e05dc42946e58dc61b8410985e88c073d5c37086dd139e1b7c4e8867d16161b7436f89d10dc6272c30185d10faa1b9c3c987470fa61b943c286e10dba273c36f89d10cfa27ec1ac8b070dc6272c2e583c3078217a42f381f70446084c1fe81071552214c0f081e3059e0f2c7978ae307d2104c5774977958e043453849758ba23b3421e496f8042001a4b6c3cb1f1e071a4adc6e10dba273c36f89d1077a0edc33e8905860a257a412c72d104a1c82468c6f10ff922860a3886890c70f041db828700ca09fa0bbc1770496183403c80af1469211e37186e11606) (ReplayFast.packedGroup 6 0x2c445f8f4f02d2001a079c0870dc61b742e383c3077a0b2c16382c311de24844aa8a95047e051c02480ca81e31b7437187790dbe27ac1af81b30dc227a436981250252049c45f803f06320e0c1d286dd0dc603b44b387390366021c37089e90b96171c1e183c1077a051c07880f310aa013c08182fb0be202c45308a3302f2066a079c0870dc61b7416582c7058623bc490895500922a5411f800681e31b8c36e805100aa215416588ee81db1de439c87210dbe1b7437189eb06be06cc04386e113d21b4c2e583c307820c74079886b01ea16ac29589e3024a04a445f803f07060e940d080b10206215407886e30dba0e8c07681a1024a22fa078c6dd0dc61b844f480f50a5e26ec29589e30b561c84079886b063a1de439c86df13d60d7c0d980870da6049409488bf007e0e0c1d281a1059603c4477805513fd03d636e86e30dc227a439080f310d60c7436f89eb0cfa0bb4409871503661b4c2e383c3077a1a9415f8121028e3b4c4ee802b0306001c0ce82fb10aa0d7407a80fa86bb021c37186dd09b6137c0af89bb07a2290207ac02b010e1b8c36e83c1076e0ebc16582c7058623bc490895500aa08fc4dd827d09be271c07a80b105650bee027805111b506761e186dd0dc61b844f4872101e621ac15f831d0dbe27ac33e86d310261a843bc873906be06cc04385cb078205e407789e3024a04a445f803f0706066c1d280b101da0bea077c7c70e721b7c36e86e313d615bc0d980870dc227a436985cb07860f04347803f024622fc2c685b1033a02c407782fb8206215215fc6dd0dc21b8c4f486df13d619f453341838096012446d40f3863a06cc299811b0275021e36f86dd0dc627ac37089e900ee060c43581b50a660c8c0438967104a17041e183b7031a214c0798f66840f29a453340878dc61b8415f85e90dc61b7415f82fb06ba23bc40a81c1010e077407986dd0dc21b8c4f4818310d60c8c29981b507e2215401682cb027a081c39287ff0e9d0fc62e583c307820fc217dc2bf10a603cc0c183bd076e015c17d82bf10a603cc794435d857e0d7442980f30306172c2e383bd076e10dc02b82fb1e5324540eb49cb836a272a567c3bd076e0bfa1aec85301e6060c02d88a0857f1b743718acf01e6060c1de83b705f607040e68921025a1b7c36e86e313d60d744298acf117e021c07986e113d2060c4358323036a01dc36983b7075e079c4aa8385057e0e943bc86ed0ec20964119823513420d167b383448ef70e9409e877b15df205c39148538dba1b8c4294acf8e6e03cc36e86e3000e214e008800f030621ac36f89eb0dc227a42e385c1077a0edc42949ab959e2bba412c8910ade046c50988250275250e3bd83a48e6f0f0c03089aa810f03cc4a180070dc61b7c36e83c307820ebc032806100c61cdc1598f4f12aa22fc05988550112021c04b8629110e2ad42ae8aa492871b8c0c186e107820ef40078009044e22842f48ad090a7143c18289dd10a6259a39bc06114b11bc637186dd0c99157637186dd07820ebc058828b05662552079c0f3003e172c1e183c100320412079c01901e5127e37186dd0b963cd432840f381e61b7437188550b960f041de80270aba26ec26f801f0ace08bc3cf81e91e6a127a2aec01f0dc603cc01385c70b9610bc00280010b720f041de83af0aba127c2648f3508e207a415980a904ce089a24fc0f30dba1b8c42a86e113d2060c4358533036a01dc36f89eb0da6275c37b89550ca202dc1618a55149a03dc24f84970e32293c37884710f96025c2b585b08def1b8c36e83c1075e07a4377c64b057503ce36e86e310aa0014000818310d606d403b88ef005a0b2c00c88a10dee1bbc38b80fb01e6135405889d71e6e157237bc02d0dba1b8437189e9064614cc0da8fb08abb1b7437185cb07820f0c08288550b8e16e426a84df09b6275c4dd8097099211c421741839da63c8c03b86e30dba0f0c1db83af000e0194030806300ce250c7a78891117e157401f812913c616340c1814d1e510df61478aa683071b7c36e86e313d60d7c2b781b3076e0ebc0c1872b0dee1cdc0cf837d1e530d2c4d0455d8dbe1b7437189eb06be15bc0d985c10b720e0c79481830e561bdc39b819f0b0e1572794c6dd0dc617042dc814f0abb15744f24f278cfa0bfc4b34f238b8e0f0c1de8009028d250e2e083c3076e250a520c6e30dba172c2e083c307820edc242844700da01c422289e50206063c7a789d710aa224445f80b5029e2902790c7cf0e4d3a367668f1508063a345514f15953e2abc1468aec9dab0a345034ecd955a2b841468a9c959f285c2028ae2955301b44b740318bb200c2546c6e30dba0abc3264a5795d22bcc24b8b0094270d7c0c248e38cfa3e9a3cfc8e30f3e2b642038adc92bf179c02085e891b71b8c36e88db0baa257a46dc6e30dba236c4dd4a0b87820ef479d48ab8bae22aa4fdc723102e1f224fbc6f10e3127be4188736939f01cc00349cb827e20940c2480d904220324e3c21103b126ae0318f4e922b021c00348e38f3e102447148878dc61b7c36e8887122a27aa482c3c1076e0a1c4438904931f01cc141497f80ce001a4bccf8f0799257e2ed88ee91b7175c46d4031806228424adc6df0dba1b844f686e313d6172c2e38437138217540178a10922b183c49249058dbe1b7437189eb0b96))) (q (q (ReplayFast.packedGroup 6 0x1b742e585b90b1a215c2ae848f07de132400c8f350512163437186e10b96171c1e083bd075e10d421785e903d2089c15986b50d721b6477c8a0501d6289236cca0d01d628c235cc001000a099c23880a88d6b293477c8a448abb1b7436f858d10ae1b8c1e083af13b6157401286ef0d471b7c36e89db0dc6256432880b714a91a8640085ab8f9e1c6a2c6c3c30b960f04765455d8dbe1b7404383c1075e18ac31b8959004a0aea01ec6e30dc20f0c2e583c1020a00f401d85f08a5b0b3c27080f68a5706d409e45098a46001c39b812e87e3022400343c980c61d7a1d1c8ab11e50e0e36f86dd0786172c2e383c1086e256c4e088570f3e008c082438188be12344e8435d86420c8c479805510d90c767b3818c85f71b8c37085cb0b7213241f785e6806300c44e042f984a62a2a07ac6e30dbe03d404b42bf810e1b7c36e860d00f2224a0c1c00d082a0f6a0adc7cf0e65053e0a7888f10fe056c43a414f830622940a7899c84b328cc538817914c1068625c844e833b29f455e833d15ad057e37186df012e18a4443815e83373c64331418382aa053445e415f8dba0f041db8a350506057c41c807f1085057e03d807d10ed03b65518b0506162b1a043c6e30dba17041e183b7010e03b40c8889081eb18a44438a3481e702d452940f184fa188a077c3b7078209f437186df012e18a44438f7481db1b7c36e86e313d615bc37089e90da60ef41db80ed0dda208c07780f10c02238c182896681e303d407780ed0dda021c37186dd0b9617041e083bd076e0ebc143848d091224840af81831442094c51380731e2203c407989dd07a226ea0c1c15f0dba1b8c04383b7078203bc14389210b82172c07a8489078601e412a825710aa2a0408380731e21057e36e86e3010e0edc1e080ef050e24842e085cb01ea12241e18a351eea01e403988551e22041a07ac0ef010e1b8c36e83c1076e025c7ab82871242221c03f8a3481df1b7c371815f0c421b8c36e86df13d61b844f4835f01da1bb4411856f0da6057c30086b90cf6277407a80ef0016021c1e88a411dc5057e07a80ef001603b437687bb0dbe1b7437189eb0ade021c37089e90b9617041e083b702be123424483c707a2277433d852d0a12047443580551e22263c0eb415f8dc61b7436f89eb0dc227a41de83b71e4e03bc07a80ed0dda025c00588230dbe1b7437189eb06be15bc04386d30b960f0c1e083b70d72221c141815f00f62154081803d02d301ac003415f810e28e207ac0ef001603b437688230dbe1b7437189eb06be15bc04386e113d21b4c2e585c1137603d44ee867b0d7218041ee848d012e0f2457141278c02172c2e083c1076e01bc03882830912221c04b40f581da1bb441186df0dba1b8c4f5835f0ade1b844f486d301ea057c09389670cfa1ad20afc0ef0016021c37186dd0dc227a42e583c30782236c2f88a33003205e402c8a711eba040a093c0ef0016070407686ed0ec21b7437181cd0422088c490815f0b8e170428783db024e023a0afc6df0dba1b8c4f5835f010e172c1e183c10206215403c82c7144a096450e82330ab9049e36f86e3010e172c2e0806d0c46122207ac1c101da1bb43b786df0dba1b8c4f5835f0dc227a407a8acf12cd048e036800681eb19f418e82f881df03b437686df0dba1b8c4f586e113d2048c33e8967024e03d436e86e301da1bb407880ef13b9049e37186dd01e227742e583c10786021c08388550f661b7c4f5856f0b8e17041de8127028e143c43583c707a2025c03d84db02be1192091c6e30dba03b437680f113ba208c39686df13d60d7c2b786d30d72180409180ef024d057e44389ff039a00b447741278dba1b8c1e183bd0b8e051c435811b12ce172c1e08087020e21544dd88a101e6073403c892082471b7437185cb07820f0c043810710aa1b7c4f5856f03661704509807b02be12341e880f593761b7437185cb07820f0c043810710aa171c1de8147140200bc43540f18dba1b8c2e583c10786021c083885510461eec39686df13d60d7c2b781b30dc227a436985c10cf614b435c860101e2284c284807b078e12340af40f18dc61b742e383c3077a047407840f38dba1b8c2e583c10786021c08388550b8e0ef44ff802f01e3051c43540ef8dba1b8c2e583c10786021c08388551f5e0f4404b807b147903b636f86dd0dc627ac1af81b3010e1b844f485cb0b8e17041e183c10e4203b44b380ef10d614cc191813d027600ac08e810713ba2154016802f11de26ec40a81c1039a248403c850f058e0f1c1e8809709b63caa077c813010e1b7437086e313d21b4c2e583c3078203c44f1852b01e6215408382fb009e014447785f1064228cc53086a302f203ba079c6dd0dc21b8c4f480f113c603b44b380f302460c8407a88ee82471b7437180ed12ce03c44f1877903661b7c36e86e313d60d7c36980f3074a1f1c2e383c3077a0edc0a380f50246002c18241239da60f0c1de85c7028e03a402c80070dba1b8437189e90a561b7c4f5856f0366021c36985cb0b72048c45f858d070a16c44aa84db09aa057c4eb8a4101aa111420a84c882471b8c36e85b90786048c01f8379070226844aa80d11ea903d61e183bd0b8e051c0158ed30dba1b8437189e90a561f1c38a86df13d615bc0d986d300aa01244dd84df0b621b6407c858d13ca) (ReplayFast.packedGroup 6 0x1e0c3d2808d13821754297840a811b01341f786df0dba1b844f68087082a10740278b030bae23cc02a8508809f1b7c36e86e113da171c2e0850f13be0ef41db808c8063013436f86dd0dc227b42e385c1077a0edc0188077001e022c4e0804f14ce04f4209850f13be023633f82ff12d5013e36f86dd00ee022c4e083c3077a171c0a3886d01d201341f786e113da021c2e0804f112604744ef850f0826081c1d1408b8dba1b7c1e183bd0b8e051c43686e113da021c01782bf142e1ae450040318dba1b7c1e183bd0b8e051c43681c1010e17041db8191011a224c08e811b13be25ac287808b00f201ec49289d1039a0f4447987850061022e1e386df0dba1b844f68087077a0ebc4ff82bf005a270447983d11e4a03d2026c3ef0dbe1b741e185cb0b8e17041e083bd076e01340828857011602cc0a3819110da224c046811d00a2277c0798f45086a2744372807b000e157407a849f1eae08fc7a440f381161b7436f85cb07820f0c026810510ae1b844f68087138217542b38a51142203ac51940b58dc61b842e3842f1382179c3cf40b381161b7436f85cb07820f0c026810510ae171c2e083bd076e051c0c8886d112603cc0098051011b287c50080eb147d022e02683ef0dbe1b741e185b9075e022c46081ad011a3d9a045c6df0dba022c44980770b960f041e1804d020a215c37089ed010e171c2dc83bd028e21b404680f3078e0afc4e08435063a00b44798207147e297c05980b50db2276c77c8a650992296c74786e51dd50c7602686dd0dbe172c1e083c3020a215c045889301e6171c04386e113da01dc1de814710da0f1c15f89c1086a02343718a01040e17a215fc53309c20b3c0db85d5005e03ec206871d0f061e92079c6dd0dbe0f0c1de85c7028e21b42e585c1085e143c4e089df005e0474500408d8dbe1b742e585c70022003c21786b513562702045c3ef0dbe1b7407988c10116023400340f387de1b7c36e83c30b720ebc0d68f67011b004404f809d04162492045c6dd0dbe172c1e083c3009a041442b80870dc616e4033808b011a1324492862913a2276c30780f2809f0f0c2e083b70639013636f86dd0dc227b4043802b009e17542eb89c111e6137402a805310da215c0da83230a6613840268fc0840f1b7c36e83bd076e224c08e811b13be25ac1e88305039a02ba026c6dd0dbe021c37089ed009e17544e085d711e6014c42b805510da01342e585c70ba610b426e802b07de0f0c2e083b700ee081c108855d0c560afc0c8889300f2046c49281cd12d50afe03b808709c21b7c36e86e113da21b42998323036a1b4c09f87270f9e200432f832111260afc03d892513a207341e8896b13be19fc5334321878617041db818f024e001a103c077010e1b7436f86e113da013c2ea89c10bae23cc02a886d0ba6014409ec6df0dba1b8410389ec80a31b7c36e83c30b820ef41db8191060a224c08d896a809f1b7c36e86e113da013c1ae804f09ba04f421380510dba1b7c2698857036e00ac19087cf0e3603e407d83810ffa1ffc40c86e113da1b4c2c688f300aa088c43685330d6a1a921c0c077010e1b7c36e86d30b96170433086630db218041c08ad88b1b07dc3c243218dba1b7c2698857009e04f4213805109ba00ac37089ed010e1b4c3a888010cc218ac2ae81dd043623cc190820889a7013c09e842707de1b7c36e83c30b960f04023810307e2082c48a892484171b7436f89d1010e1b8c125860f0c522c2c56f86b914c5014601586df0dba1b844f680870786172c2e385c1078216bc2d684e109b2215c4e8810300a6014404d809900ee23cc436892511260c841ad89cb023a163209ec04f09ba021c36f86dd0da60f0c2e585c70b720f04528842d15d21b6409e866109c2134c26c885713b627440818471099104f60278b0309ba00ac36f86dd0dc227b41de83b70ffa200c3ff87830ea604f4436805511e60c8410581c10cb7298418282f512d504f639289f50dbe1b7437089ed064614cc09e44dd810e1b7c36e82cd059e23cc0298856809f00ac36f86dd0dc227b404386d313821374297865b10da159c5818a5115d2298435c840d0f461f3c40086d90cc23a2c16788f3009e215a36cc6df0dba172c2dc862b0946133c4ed46b98dbe1b742e385c1078e14142c6455d8b9616e41e083af0ab9196e36f86dd0dc227b44e0852f010e137401586e30da606d4191813d0e4e1ca43e7878310361e94352840d078e196c2f882230d6b1b7c36e86e113da171c2e083bd076e0c1428786a392d619fc4ef465b8dbe1b7437089ed0da60c8c4e0852f005606d409e87270f9e021c26e87290f061e9420587d110020f0c2e585b9075e294435185b10d6a128446089db035a132426780710ab618ac226865b0c023c4235aca510dbe1b742e585b90b22161c0cb89db13ce29c42ad84c88d47021c36f86dd1382137401586e113da14bc0da8323027a1ca43c187a5081a0f1c36987270f9e206c35285c70b82140c2c643ef80320fba2c6c50f13bd157626782bb0b190fbe01380870dbe1b7437089ed07de27042ea85cb0b721a8c5288ae90aba2bcc264849913b51a8e1f785668b1b1b7c36e89db010e256431b86a28abb1b7436f85cb07820f0c0828857010e1b844f683ef138217540008a5114221e7c07583db08e228ca1f7c6e30dbe)) (q (ReplayFast.packedGroup 6 0x289412a8aa488171b7448d85cb0872170424486e31216245c47b863507dd0fc620183ca87df28dc22d8b0887ab28f422d8b0c874718f431b808687072a9c1088a1487030f041de83b7075e2bc458687710932116c12b890a86bb1b8c36e88b1115e18d444d435b8ba23a841f34321812e1b8c36f89c30c66242c30689c4860b11fc310405f927626c431a89ac80bb017c000805c857f0dbc065420b85b6040a103c92d12ae25320c7c4f505c604120c2c4310b8a10ca0afc4eb0ae6173a09ec6db0cc10486279810281eb0b1432f40ef8af61afa065c1bb032102ce1af86b681330034397408d8a72167427285ce8117007c06e407f83660d6c03c8184809f0bc417a8cde80830c8c29985b113f604ea018c3b7077a17042e383c30dba1b7c018804100fe01ac027808d10da143c045809913be0644449812112d60c1400580ca811b023404cc031009e005c03f806b0082299c003800b0d69023602086df0dba0f0c2e385c1076e143c045808c809f010436f86dd0dc227b41e185cb0b8e17041e083b70116041c42b81b71f6621b41918533009e205c391813b0a1e02360c8813c809f1b7436f85cb07820f0c045810710ae01044ad85d3010e138416781b7006202c436985c70b821c5c3fd80f90a5a3ea4017802d0c022704479848d085e27440598023120a073c027407f8062007c03f808d1d4e00c2045c08d0062018475486df0dba171c02085c10a1e277c046803100c20f0c2e583bd028e21b40458893023a001c52e8a01004610bc52f84051381022e1de86dd0dbe171c02085c10a1e277c37089ed01de19fc4b583c3028e21b4103808d0062018403b85cb000e008c1c1842f138224bc045892510ae026410540ef8dba1b7c1e183bd0b8e051c43680410b82143c4ef808d00620edc533811d1126063400f8f66811b0104004800f040d01fe02086df0dba0f041db808d00fe002c13e86b5124a2a4451c8251157101fe2e085cb008201fc242803100da3aa4046407f8062023400b86df0dba0f0c2e083c1076e27447ab8283124a03d4077807f0016224c7ae818e816b2c041468aa2811b1b7c36e86e30786172c1e083b7020e215c04680b30c420a0a059c6dd0dbe2744492807d01e902362e583c10786041c02080310dbe1b8c2e385c1076e0ebc242848d00da023401184b901c23da415a83f7086e1b94078408d8dba1b7c2e580b5008300c405886df0dba021c37186e10da60f0c2e585c70b820f041de83b70082174c07980b3011a0184034806b00da063c44981b30642041c42b82cf09c2057c3008fa910021f3c38d80f90a5a01ec4e882bf028e21b4017811d13823d144ef415f8b9617041e083b7050612240af4321884e179a15fc031016602340308a1f14ce1b7c36e85c100d20edc1e1818f112601ac02080f30dc227b42e585c707820ef408381471402215c436802d005e01ec03c88f3138227444928f45152a1a8a059c6df0dba1b844f683c30b96171c2e083c1077a0edc0068011002606440838305028e224c42b896b10da046c5338a010cfe00bc4ef83d513810236757803080a31d340f140418dbe1b7437089ed010e172c2e3808d00a201042ea85d7138223cc7c1843480830104028808d0062172c2e380b300260f7412cc007002e10d2020c0510062010405980131d5d0106028808d0dbe1b7437089ed010e172c2e385d50bae2704479843507aa01040034051811a00c405886df0dba1b844f680870786172c2e385c1076e0184034806b031e224c0d982590baa175c4e088f3086a014c01584dd00aa215c43684e1064614cc07c87190ffe1c9409f811d023601444ef896b07a207340af42598dbe1b742e0803100c20edc1e18258811b00c436f86dd0dc227b404383c30b820edc011808d1382175415f89e1000e0966034818f04b2224a15fc00d00260afa18ec2a1049104f64ef811d1125023620a83bd07821b7436f86e113da021c18e85d711e600c401182bf00260f0c2e585c70b820edc4f08007020e01a4035818f1126051c09e886d023a046c4ef808d12d50c7658186df0dba0ef41db8a6105fe2b1c179896a857f1b7c36e86e113da021c1e083bd046223cc2eb80b281e71b8c3708ede809b09f42428628806300c402680f3057e107420982078dbe1b741e185c70b820ef41db8305028e1ad4287896b10da081c53342bf81e600c402686df0dba1b844f680870b8e17041e083bd076e0c14059896b0bae23cc118841500aa04f4287886d040f047c4ef412783ea04b415c806f035903ce01886df0dba1b844f68087138217542b380b396062a2c36f86dd077a0edc32d408d87a2282c0af404f80ee1b7c36e85cb0b821804190848d112601ec4e84031838201341f786df0dba1b844f680870786172c1e0803110ae0414081800b011a27042ea8847009e0fc41ed408d8dbe1b7437089ed010e105420e8053009e23cc2eb8b028063013436f86dd0dc227b404383c30b8e17041db8031001602340c888930166105420e850f009e277c5818a67147204842eb807912d623cc0e6892481671b7c36e83b70b820f0c018800b011a0644449802b010e1384074804d07c20fbc37089ed0da6270402c85d50a5e088c12c840b0f46001c3e7812710023ea2046c02b010e138416781b7009a0f8436f86dd0dc227b403b80fb0e3a) (q (ReplayFast.packedGroup 6 0xf0e0c88049024e01cc2dc85cb0e5e1a5c267844b07821b9441183b7075e1ff41a48247050e11c4050824907861bdc00343c383221b8c37085cb0b8e17bc0f9801b085d0e060bb8868824f01243978697024e214c41c83c30a22064437186e10bce05dc434838107fa13e400183e507be1e4c228882115fa1ea4376c5f908790f0e01281910786171c2dc83bd075e05dc1c0806f035a1e321c0c025000e064437286e30dc20f041db85e70bd205dc434875d03ce00447ab886c824f16e43978697032201241e185c707820ef41d7802503e6086c1c08147024d0e063978697009200940f9800703221b9410d85b90b96133c37186e10bce21a43ae80111eae0f041db828715fa29641c08a3c8d2f01240c8806b0042001c35182a100d61bb409586f480932bc439785cb0b720f041db83af0d2e01cc02484cf05761ff443140498d2e01cc3e9844f09fa1a5c03987d30ffa0edc1d78349048e0ef418881910782007c3c28133000e01240e782268fa70ebc1de83110d2e01cc1db87d30ab60d2412480d901b613f409a47d38d2e01cc0c886e30dc21f4a34bc72f0d2d206e40d8aa68d2f0ebc1de83110d2d21d674f873c90db0a1c12246f58dc61b841e185cb0782091404580930dea041a411c6e30dc2172c2e3846f0bce05dc21747d3889a007c3c280070bce1d762e585c71f061d7234bcaab15ae2c5c18586968323064457847478e76071a31cc7d30ba118be31c862f010d1cb603582a10042039a18ec06b06391b66039824882d7113c0b580e683231b640c88aab15ae208c39646ed854209241db83af0dda0d2236cc1910e5e172c2dc84c71556214c36c8839162e2c1c57e85f91d7e10f422886e30dc23d5c58a8b0d0d36195c4e946d9876e0ebc36c83490e8d21ae2fc8eb290af10b442ac00d0869214e3978b12908f153475945d58dc21b7404389d90baa26c23a3c06b0e8d210e137824690731c8424b8a4e904701cc39785cb0b720f041de87fd099e0a8401086a30dda09140f880070256073c41148259f760fa2411c2310fab011406e47478786172c1e082a10042038412081f1000e024c02281068ddb0a8401081a30dda001a36cc06f054218f2351c2a1004207d234bc03f16261b8c37085cb0b72131c57e89711ede1a8a348cfbd07cd18b67dd83ca832318b403781dd0e5e172c2dc83bd075e0c4434887fd0ab6133c00f81a3000e06440b7462d9ee6077439783af077a0c4437186e107821a44039824905120aec4bb8a750d2e2b5c58b8b1506161a6c01f862d12f51a5e2e88edb0faa07fc10188210e8e079400f86d9000d1a460ee872f15e20ebc1de83110b9616e42638afd15ae2c5c5838b151ede0c2c34d86910d2d206e565830b162120660d18f6c8f2f03ac05e475d87a610ba397ce8f15561b74371864b0c9a0a24247872f0ea33be43a8472f8e5e1d4655f810b14bd1cbe1db85c10ea2172c36e86e30c9616e432682a9099201cc397855b089a08f43cb81728ea3172c36e86e30c9616e432682a9099201cc397855b089a3a3c1d783bd06220a2424786df0c462b5c58b8b07162a0c2c34d87511de21b841e083bd119e3c44117472f9d1e2aac3978a790dba1b8c32682a91d1e0ebc1de831107863d3c40c85110eb9206636e86e30c9a0a24325848f0b5a20561858ad68e231ddc388470f8f8a1c3a0c8c1910259204e5578ab308062ab2348c6e10dba1a44761803e8d231a2c34889728ff72bb432b8aea8d471fec2d645d98dc61a8c2ec85db0bae26b22ecc6e30dc2274c2ec89ae9023080c0f147fd8ab6113a3fdc68b12e51e5e05180ca8d2f0fac34b87970fe71fdc40847dd8dc61b8446489470bae2512346c19d0d191f6600d80068e3b1b8438e46a38dc61b8435147bb83ee3b6a3d9c3b7075e0d2a390c7bb0f662bb238ec71d0e4223342ea88c48f9f1b8c36f89450c1a25221bec37d05160a4455b437d86fa2a6a3c6c147025d1636370858d0f191f1e74f87568f7712742518ae68ebb04c476981348e471d1c410873d0395163637087230eba16323d9c49915ed1bb609786ed01b91e8e04982868f1b1c8c4da85d711ad1cee2e88f790e751de61e9848c8edf115456e476187d619043a9c74f0f29017e37186dd00bd1d4677b81e48e9f203c3fa474d9d221e1a39ccf7b079d1cde410879307d51cce22886208ddb3c8c1e185cb07821bb20c8cf23078617041db81908e5f29b455f471d8dc61b8438e471b803e1c6a396c10d14f91c8e37187228e5317ec74e4727891e0a2432847258f320faa391c8e90eba26ca330c6e10dba021c46d86610bb226fa390c5d70bb224fa38ec9511196176c49e471b834604d238cc7c508061e341e5471787461b8c36e89930c6a2652346c6e30dc21b744988939126e24d4494868d0c662c42377c7d90ba11bb602181068db31b641858a830016282236cca930016286235cca7d021a2b5a35ac00d1dc51a9676e81e28d47239447385d511a9198637086dd11b623c2103c6e10dba081a32dc6e30dc2251c4a285d51275081e103865b0d1a1a2c495465b8dba1b84103803f0d1e253a31ec01f0346039a31bc24b0c4516be41087f281db0ef41d7831101da00fa2d6ceff03c916362ea88ea8abb3b740f2452f8fba1742284c7d50ba1137628883ea89a72c2424b8aea886723e431988f68863) (ReplayFast.packedGroup 6 0x9f2462c2510e8d023e77688c50b72172c37884cf00da012437186df07820edc311862108ea09f40e7808f000d1dde46387f50eee17ec74b48c78092231c3e287df080617ec54e88d9929e0782463c3e70f221e6c75b8f01118e0f2c76648c783c20f2c54e408f8042023a462cacb0b72172c37884cf00da123c02485c7085a2c2c0f88b031d16236455980b5118e23145ad879e91b3171c2e5842d0dc61c7433087df0c6a2362745cae115da2c04316c4030c5934f67dd83e6960701242dc85cb0de2133c5858f5715962c0c0368b5b88ea1b8c36f83c1076e3c0c311462d8c5a0f9a582c4031ef92c0e02481f10b8e172c21686f107820ef41db83af0f3e2c0c5828a9d15322d662fd8f7c960b2c0c5828b069617172c2dc86f1003e133a582c71d04063b52581ca151602080c5534acb88a23d5a563c5bd0b6a150c29e8f3e957f004c1ed4ab986de0a0a557c2d70ce92a6e01481f4952b0e640d64a9380aa0ccc0a34a4b8cae276430a4a499492292c2e74a918d36177a545c3fd0bd52a0e22d884110ba00b44614a7d85aa041a53cc497087929c638487ae94db14f40a34a698cae1774345863e8f770a2c3dd4a678616078a531c24b03b60bb4228861107be140434448f3849623ca530c3b307720bfa52fc10d1a79297616c828294b70da416883c494a708440eb4a418d36178a51fc69b0d0928e611b824b1d6a075a3ddc7bb147119e6009867905c20f6c2768f469473075c1258e969443116c22a8bee943f07640eb832506d20bfa50ec2dd0ce928663eb85d10f561e643fe4a17893210f2509c40516b5284610981f0941b10240c84a0b865a08ba33cc0130cf20b8416e81d694131e9c75b8ea4940b003c7534a018a0a3a924ffc255010527ee111841d0bd525ce4b987ae92b3109c4ac40af815e000c05549f5895e25c24f6c10b1c45264e291899293d7079c45249e986561aaa4f3c4af082e0fda3fec4990ff9279618386948ffb1ff41f349e388260f6a4efc48f10d1277629183f893b70cd435549d98fd618e24ebc2250d55274600883da93973b444b349c79d6e0f2a4e2c5d109321c9210cc21913830c340f949bb892e25d24dac4ed0ce926ce273867493631e641f449af8cae17824d5c29d134308540f8499d8e1e1d6a45ec7d7117a18e24cac02503e1264e014893a931f0f2c04187090f1d25de1fd83f9091e0ff444749738dd608da4b8c40f07ed25ae20983f692cf07f40e346038c06255a4adc28f046d256600683dc92af125c1f54955892e0f924a8c48f0995253e7498236929b018c771493f8516079249dc41307f124de30183e8925f11544ba492d9ef60642495c53b0d5524a61018eda924b0ff428083dc92431f5c1458759046d24160fe8eda91f3100c1f448f7851608da479c1f703ad23c62048b5883a708440e948ef8d361a1a475c06911d3068c04548e7891e25d2471c45b12e9236e277810491af160c1b980ca91ab0a7410681f088fb11f41ef48cd88b6232e07580829193094c45f48398c723b443eb875904a620e2460c4e705c23d1a45fc205038d22f63ac8ed1107122c6383875a915f0abc0f847d38c2a0a243e948a583ea07cc14481f7046e3b940e348a185121954327489b8e821d6c41c4893835a04d2448c455111f3ae421e48878dd620e60e38831846e20860fb881f851207c240bc0631dad204e1b18282901f1bcc41a480780260f7a341c69b0d06182c2ee4805804e1fa23ffc01303b51ff621e87f787fa11441ed47ed88b610f23f4c00f1ecd1f863618692836b009c7b3416b80e205aa020c1b500811f7e0248e8c8fb718ac41c47c58092204a3c1c0710ff903d636d80f481671b5c059477780923c520d9c1b3142506060d981808d8f1b5436346c58daa1b1207dc1b701f503de0db80f68cc71b6c331413f836a04fa09dc1b502751ade36b86b68cbf1b6c32f47358f061cd23b6c7770ed91c263bb87088dff1ddc37f47078f8a1c1a37ec7c50df91ee63ff87b88f6b1ffc3da47678ffe1d9a3b1c7ff0ec51efe40b87be8bff20c42ff47d18fee201a3e5c80f0fd91c164078704874b20841d247c990421f8237dc8210df51f0e40f88048eff207c3ef45ff8fd217fa2e8c7db0ba116c63e885b08efb1f2c2d845358f9216c21d2c7c30a690afe3bf83a483631df41d2419f8362067a07cc1b701f1027604e82be81df1b7c077420b837e082a090c1bf024121fe00983dc8a5b06dc29648778db63ea2436c00b138d21a60138f6090c714fc7a2485383723d52083c1bf020d04060df810081ff06fc07f4105837e04120c6c1bb0319040e0df8102831706ec0c546778dc619da33ac6e30ce919ce37186728ce31b8c3384147837a051a355c6e10d551aa637086a88d4f1b8435341ad837206b2368c6dd0da11b3e36e86ce8d9b1b7436646c18dbe1b0235fc6df0d7d1af636f86bc90870194421418f837e063a411c073089d1fd60248aae8fa719543c9c48f0c9d1e061d285b11e621e023c6c2531d2d1d761d287830f011cbe0d180de8deb131434bc02307f518f603080fd015117be0ff81e289a317ec2f98e02899701a431e43c38ba23a543fa42bd89a216dc26542b7856e0eac15e419188aa0f2a093c5f90be62bd2024caf10b72172c3978697099e01240c883b7075e049c03987fd069209241e181e70f09))))) (q (q (q (ReplayFast.packedGroup 6 0xf041de83b7075e3c4c3ed8a989037073c0058785086d02861e386e30dbe188c31085cb0b8212140508fb68fbb18cc49a477b87ee1756222800687071bc47ac434b8bfa25d2182cf91038d058e28487c90bc5023e09580e480a31bc437186e10dbe172c2e085b9011e131c0b185e70bd20ff40fb834b15da0c14553835314aa0e0c2ea84270c42218c40d80510a22132c79f438386961bc4047816315da0c14553835314aa1b8437185e90bce172c2dc84c71d921dea1a9c0490e421f72182c0490dc6058c36f83c1076e1b9418280f08697058c37186e10bce0ff404785cb0de216e426380490dbe0f041db838306960d4c372827d0c5210cc22888bd10f3125c43c48bd8fea2a1c1288a3090f317e442fcebb08790d4e0b186e30dc2179c1c185e903ee0ff41a98af10bf21b8c36f83e70f2a1eac399843c86a717e437186df0746125c3fa8353153d213624e849714991f761be8ef88fb70a3c1468a448bab1b8437185e90bce01242e585c7085e088c026434b870617e437086e302c617a42f3808f0b961bc42dc84c700920c143bd82231d921f6c78985d506951f6e0b186e30dc2179c2f483050ef6172c37885b9011e131c76483830bf201241e083bd076e0ebc54c8a45051e1dda3bdc6e30dbe172c2e383c1077a10bc113847f04f218a2182c6e302c61b7c182838087071b8437181630bd207dc2f383fd0b961bc42dc808f098e01241e083b715ce2ac41c18a7704fa1dec1d1828f051a293c5508ec900423b1c50780e9006e0f9c37f879a8ef70edc024808f02c60e0c1e08a7704fa092c55885fb15ce1b8437185e707fa172c37885b9098e175455083810e3a1f6c1f387c7046d1c7601089e08bab1b8437185e907820ef40ee8ef9044e3b243ed44338dc61b74219438380922ac42fd86e10dc617a40fb86df0dca2a84146835383c21d243ac88d882c7023c2e586f10b72131c02486e30dbe0f041db816315622bdc2fd83530c46092c13e8383036e2a842c7c28d1d2d0e0e5738af30b96171c5078435080e017a1a9c71d0dc61b7c18241638de2058c58080490e3a172c2dc808f098e0d4c00180050baa2954390858f0ef6205c1c1862f06fa1f721c1c6f1005601241c1484584a222f21c1cab70bfa1b8c36f83c1076e188c13e87bb07051dee37186df060a01d22eac5d506a5196e22886288bab1bc40b1806914e90d4e0b18353003e175232cc8d11065175600086f116021c742e585b9011e131c0248a550e42163c00d837d0cb626043ee458f94aa2c0457685cb0b8e0f0421a8a15020a0f6c203847f109a03ac51b43538de2058c580871d0b9616e404784c70b8e0f041de835314aa1c84003800d002610d411885d886a71bc438e85cb0b72023c26385c706a63b24008847f086a0f6a1a9c5cb0de216e404784c701c20f04779810682c717e40b183a3092e0d2e3bb87f4836f084431741638b1e17e40b1835b0fe9058e0b1828d0b961bc42dc808f098e171c2c7805f086a06dc3178aaa836f172c37885b9011e131c024828d051e00ac36e83c1076e23f452c8aab0c6a3b241088a3d04fa2a5c128891a82c71c742e585c70de216e404784c70b1e017c21a800d005617e402486e30dc21b7c36e86d3129625144a489470baa1f7432c898100a60154422885f036e0c8c299816312620d4c1bf877a82c72af41db83af06720d2c11d81630eb621e440b87ad147a01ec21e45d58bf201242ea458f8bf2023c2e586f10b72131c02483fd15e2125c2c7865b0bab1ddc559458f960e172c37885b9011e131c578849707fa01242c784070baa18d447ec6e307820edc55e8a1b051e0a3452c8aab1d92084451e827d152e094448b47df88a225d23bbc6e30dbe23f238ec5c70b9610b437885b9011e131c38e805f0f8a17ec3cf86e30dbe1f7c764877711fb3a6446cc637046d1dde2e385cb085a1bc42dc808f098e1c7402f87c50b820a3c3bb8a49080629423efc5cb011e1b8c36f85c1090a18823dccaf115ca100c58347778b8e172c21686f10b72023c263871d15d2163c02f87c50f3e012414787df149a0844764804c8e3b023c02486f1156e2b8457b8aed1602100c38e8a8f0eee0f2c2fe8f7a8eef1b8c36f845108ae18a413c8a368e3b1bc40248ab7011e2bdc2fe871d0e761b8c36f8637038d013637186df0b9617041e083b700991c760ff820503ee2a9c3178a148867198421988fc8cc30e8c37186dd122e18d448d44a7880625b2087c06708ea112a047c8c7011e171c2e58eed085a10e437886e30dbe188c310824b08a211d408784a700be1e7c3e285fb0c5e1f7c4a7462f803607c22c7c71d07461762253c5c70b9610b45708aed160228dc20183cb0e3a19842ec87890b1e0e1c382808309aa02dc36384a70f7220ca087c3b700920f0413e824b0b8e172c21683bd03ee18bc3cf822f03ba1ddc02f8ae107060f2c3c387890df61c1401c8085021e299202fc6e30dba017c1d1893d0c6625023bbc3c1077a0edc1d78a27146e2d64516462f805607dc3178ae115da2c041c1840307961e1c74f8e910f920fa40f185e30d1e2c42317c21103ee01243178ab3154617ec05a88d88c5f08440fb8777074618bc4a7c0490fae17443ac8f05046e2ab43e283ca918f3bb402486e30dc21b7c2e585c707820edc2f386230c4217a421784750446) (ReplayFast.packedGroup 6 0x1ddc3fa40ed81da01242b38f69045201341fe82cd01e2295c1f184970806101c5708a150cb211fc006803f07820ebc02485671ed20ae4010804d07fa1b8c36f83b70c4609f410887b900b604a42c640f1807e0a2437186df05fa03b42b38049045201341fe86e30dbe0f041db87c51566196423f8407140e176410880f08acf0b341e9c5cb0b72131c54684c881db0124114804d007e0a2437186df07820edc1d782b505663da47ab80d90c46123c06a84510496233c3e2847f01d908a602683fd0acd013601f86e30dc21b7c1e083b7075e013411480f30bce0124311862108fe0f4c13e86e5056a0acc7b480d901aa001a31bc2f5039108a61148b068c5309447ad404d807e172c2e389390c6e254c7b288c70c52123c7b483fb07ee1dec21b8007007e0f041d782b9059a0184060804d04221ee4094805692a708a431b8629059a123c7b48a568c5308a449c863715660b343148af28c6f24e401f82890dc61b8436f85cb0b8e0f041d785e90bce07dc31b8381085e0ad41118f691eae188c24784510496254c4b68a7f1df22a1a4a9c38115b23be454e46379eae114449c88c70dca1b8c37085e903ee0b3436f86370c46092c4b1895312da17f4544496395b617f455646379eae114437086e30bd200fc49c88c703ce1b947b286df12c62ab454286371149258e37086e30bd2231c37281f70dbe18dc01f828912a63c1c11b495392da2a0249cc2cd0dc61b7c2e585c114ee1884137848490af172c2e38856919f17f449c468d849600fc1448ee11d1e2a5c555865b83fe071c78481e08c673c043f34629807e0a2437186df05fb17f429789750dd6196a114cb15162e251c01f82890dc61b7c34d8229157a17f43eb85090eb21f2440682370bc6177412581f70c5211444ba848f1ed22c4c3dc863313c908a67708a97162e1a6c2e986e107820ef41db83af15ae0bf4178895315561a34114831103fe233a4a9c6e10dc6259436e8969059a00fc2e585b91d1e0a8458984cd0c66258a4a7c03f05121dde2fe8776928f0b3457e493992e610f2463c03f0dc61b741e083af056a0acc262864a8ef70b34568877a8e671b8c36f873312e91ee61e083af05720ad401081f28cb31b8c36f83c1076e18a455f83db002209f2166c939118e2c1c7768b151272231c3dc8af1128e254c24785c70b9610b4024803f0512180437186e10dba2c5c55e894f0d3617ec25f89b7137e29641f387910f2a1dfc38685e3017e02f416683890b26138436386590cbd1ee649c88c71dda1ee24bdcb0108062bb24a9cf690092253e55e85fb1625252e37186dd07820ebc15a82b3097e192a4a3ceed1272231c01f82890dc61b7c310862308a2092c4a7494188060d6a49cceed15ca1b8c36f8623049618842288b15007e24d446c89390a460fe41fe8a9715ae0bc449ecf95079524e601f893511b20f041d78ee1057201b425c83fb09fa113a49ac6e30dba12dc32549318f320f9a48dc24b038d23661e083af004600a415d48bd8bf60d6a40dc29103c12056137806504891fce22b89748fbb0a340f0465b846e092c32d4785834603723bdc6e30dbe172c2e385c1090a013440d86288d27011c083463b80d205b404880dc87473dec1e6438388a22afa103c63312a5014634a87f30ddd00fe10380510ef603cc36f86e30c4211bc01f802903e2188c37885cb0b720f041de82690462105400683f70d661332103c383040e1b7c37186210ef611bc1d184511d8a18ec349897515891a4e76283a312ea2ac41478a4f00d229ba31dc6df0dc618843bd8623007e014401483b708fe0f04076c27d0143004c003403f840e02841c186e30dbe188c31080510de2172c2e385c10b720edc1d7803f1d9a2a741378291090a292403984b9004609240b58348807f1b7c371862100a203cc23787850706081c1d184510dc20ef41d78311007e18d431d87dd01da2b145508af306161a6c4bd40ed8706014436f86e30c421144103878508de03cc01f83a30c7625d201fc3bd075e0c441d1808701da00fc31880270d261f764ba8afa8d271a6c2e886ef0a121eb43f987c90d2614441fc83fd0bc6077c21e8aa08f0b1b7c371862101422b8c2378af90706081c1d184510bf225d2103c6df0dc618843bd846f00a2081c01486f10b9617042dc852310d20fe426683d107a63e0479f477b81422b92103c3bd075e0c440288523040e2c5a346caab102a2c5a050c051004e02822eac68d1261028646c8ee1117a1b7c371862101420f1c31180510de21e140e785d48d1b1b8c36e87dd127117563bd85cb0b8e175410886e5086d17561d783bd062217541db83af068e1e0c3464785876e0ebc46c8ee1068e22f436f86e30c4202841e380510de2172c2e383bd0f0a07c418889dd086e002c0038071088a1a3246cc6df0dc618840508475078e188c02883c1076e0ebc13e807304920d242ad878313ba171c2e083ed0a1e13fa45ec6df0dc618840508475078e0e0c311824b08a2014446c891b117a09a4039852307f207dc1fe8f8307961e243c787051dde071c5118a431196280a45ec5cb0b8e0f041db827d117a0844372843713b9246e03684b901c225f41fb48d983e2028436f86e30c4211d41c1862300a2236477088bd11fb12e443448d987820edc1d7827d00e609241a48783097229641488aaa917b)) (q (ReplayFast.packedGroup 6 0x2a3c12989171232071c305873281e32bf437186e10bce0ff43728381007a049c02483b7078200fc13f80310b720ebc17d8aeb07ce1e543ac87ab088203c43e2881713c206b453982b902b20d7217dc6e50dc21b8c2f481f700920bec3ca873f08162a1c12981c688171b8c37085e707fa0f9a17dc3b7078200fc13f875911b203c63308236807b2bf409380490fea2adc24b835a80632bf401f86e30dc20f041de83b7075e001400080310816009c02480870fea2ad454c8ab3004217a437282fb007a291c0f4827f0932127c46980f08817009c00f80310fea012437086e3081617a40ee85cb0b72132437b8a47093e0d4a205c031004e01240438ab28063009c00f803085831b8c36f88e5129100c6160840b04962bf42fe8233000200fc37186e10b9616e41e083af0566132424f87db046e1d5c3ad8e9f1d221eb43b785e90bce07dc1fe877d0062213447283e715d52396467860b12891dbe0438afd007e2ba45288aff14ae1ff43b7843c858308cc1db83c1007e102c13f824b15fa172c2e3802900360084372808715d210d45288aff0932017c14488cf08a2115455f8adc80bf021c5748afd14a2126401f8aff0b96171c21a85b90992127c580805f05822afc3cf440b804a242420586e30dc2009c04388e512be081a3edc2330fb6251a484c001159e076a472c6e30dc20f041de8207044e17a23bec1e1154d102e00f8027046627642e585b90992021c000800515fa00fc1e083af0efa0ae452a8b0916021c8401e840b11a70b040544561831a1582446c48f1ed11cbe034872e91070f0c7a0484f9336053444645d9807e176458647158e2a2722417c7eb0f4d203e1e083bd076e0ebc407845b145a1154407c03f15be115c51a47fb88aa25b23dcc06501511df62e585b907820ebc26682b9086518f6004863c8ef7071c399c43d0f5a1d0238bc73b03911c5637086df139a1834488471380d60912093c03f0bea049c58446d39512125c54346c5805207ca357cf0507991a7e22a82f987963c142fa85d0840f00fc17c8afe806300c437186df040e25222eac7cb0c29163600b8f5c8a2701c42ad844c847708ec4ce80be88b301cc12343a58e2e1752190c06708e2112a17ec049033a0edc1d78347007e1b8c36f89851312260c3058a73021a2b22160c45104b317d44ba40f1807e172c2e083c1076e0a0c244840b0f9e03c451b828f144d03c622d825506422ada043c6e30dba021c078864a8273126442f40f195e204e40788969118e17d44b185d30b9616e424784c90366114442f41b380c200442e585c704b20f6a09cc087118e25a44b186e30dba3da424781390fea28c422d825512e6233a09cc5f510be116c51e4087962a231c4b48963007e172c2e085b9098e021c244813912fa116c518413980920f041db803f0506174c37185cb0b8e04e424b832105fa0b0421a413987820edc01f82830bea1b8436f86d3146e0fbc55b89f912ea095404b8491092a244c3998910810f172c2dc84c7162a03c44b488c70bea258c2e986e30dc21b7c36e86d30b8e01dc0088459086a16341ed850108a21a7c17e8a1513f225d42488499092a021c3bd89bf137a183435789090146026c441884f0a5a1c4c38a89f7105e3c6c3be86c5036604e428983a50a111dee34d8b10810f1b8c37086df0da6021c4dc89b70e671abc34d869d101e1b1234fc03f0dc61fec7b789ac88b3012401f86e307820ebc4ae84590fea1fec5768733149a0ae424e87b888b300ac160877b0bea0d6a160c45908a617d401f86e30dc21b7c36983c1076e195c24b808713a6275434f869d0c2219f4358891712c21f5c284827f039a1d3c74f88e51e822554160838711a6162c4f9878092fb00fc37187fb1ede270a4aec5f512ba2bb44ba849d0e6629324aec02b0bea25744ba877b89321dea4aec5f513750bf632b8497135903c64b488c70bea258c2e9803f0dc6172c2e385c1090610b40788ae308aa269432b82fd161d03c62e585c1007e120c2e385d3085a01242ec803f0dc61b8436f83c1076e26944d489a712fa19f42eb890701e22572501c5e113cb1f2428449d99ec6127a4c0c45512fb1b8c36f89a50c1a26a24b9c2890c99234e01f83c1076e0a24330827f050606dc76487da81e303c446949698092258c01f8af5156217dc4b4848f15f600fc57a86e30dba192c2848af70f92195c2ee869b15f125a64b1804915622b9c01f8af50bee0d6a4b1c8e707fa2bf44b1803f161a17d44ba848f1ed23dba4b2c6511625239e1fe8963007e2c3457e85f5004e239a4b1cafd007e2c3422885d913a20f524a9c02907f1253e133800f03ad251e1be8a5491cf239c1fb493988a2060c2ec48d9807e0f041de83b7075e2c343b882531579231e01f8b0c8f8b3dd43e28a8104aa288a3e2c25304ae289a346c01b0d191ee614789448ef729543998a148eef2c5c34d8b148e67005c4f0468d8016084402d46598016294a2eccafd08aa2b922d6c02307ed163601f85cb0b820f741eb80110911159e01383f685fb239c7b442cd93b2185a114c7c30c7103c60e6827e818f0f041de80c6807f00fc4a340ed861616b201fc94f157a03b401f86e30dbe1a3431140ed84522c1a01fc03f0bf22c4a01fc0ed007e123c399404d83fe078201fc04d07fa00fc7b488d907ed03b601f828901da) (ReplayFast.packedGroup 6 0x2bf401f83d5100a1ae202fc03d0062176407988c7160e24e450d8afd0bea0f041de8a9704620a4c02f873b117d017e37186df058900c60638381118e00c402f8ae4818f0b0401883fd15ca231c02fc2f915f900c601e86e107820ef40798183160e286c0638031155608bc10188de8063231c01e80f3160e1b8c37080c71392195c58982fb00be00fc1e083b71d1e0a0c0da8031033a2632063c03d018e017c1ed83fd01e62c1c0c18afd118e17d42e083c1077a0edc0aa824b03ae07dc117812716263a3c55e8255147a06d42b04155807a231c0798b0715fa17d437186dd0c721fac30a86570bae2c4c2e8852f0f5a3c043758155157a08dc393843c82ab1bc4747828903c22aaa063c8c7007a03cc0c18afd0bea1b8c36f83c1077a2a5c118829311ba2384306874680bf231c01e803f0b96171c1e083bd068a0d4c02f8ae501e6060c7878013018e041c17d814702ee055202fcafd068a231c2fa86e30dc20f041de83b7075e081c3b8800b1436017c247843d0f4e3adc1e58a0d07fa0df2103c353147a0d14463803d007e1b8c1e083b70382095c1438207121e0e044b6890706ba175c20e8b0686a70d140088009001e2b945358a9706a60d741c083cb0f1e3bbc31b8b1487031b8c37083fd0eee0df62f38b0686bb1b8c37081f70bd20a4a1a9c00f152e002450d801115ca3c8c1a288c70dc61b8436f89cd1392219c17d82c10c1a024c1fe8851005a25b21a2cafd007e176400883d485f71b8c3708714858b184430788ec858300f437088e7134d0a4e5838a1b040a2a5a103c8c7007e1b8c37085cb0b820f041db8489050e1c520bbc8c7147a095c54b41558dc62174420890f1156230a063c0f3018d049e28487c9135d03c644288a9029a262a05ac86f1132055444b409793ee1cc2047c20303c1021e00981d6806300c41db83af0689017e434803d810e2c1c01e81dd00921b8c36e83c1075e017c15a81270169017e2dc808f012e017c02487b30b9603c431584c7033a0e92078c6e30dba02d42478964816b2bf404780970dc61b842f383fd016a17f42e585c70bd2088c2178031007e2bc41f387950f5610f44f083d4816b012455e409780920edc1e0803f04fe00f40ee808715fa1b8c37085cb0b820ef40588177016a17a42f380f1044e00ac21384830c7a203c3e288f51082025c48782c50c6a138409e86a101f102d60bb8049076e0f0401f827f010e1b8c36e8ab3040e02d4247865114ad02d601e8087007e2bfc0248ab303ba2bf437186dd0526193405a429391f6233a0bbc03d010e0a240bb8751160d05de01e81dd078201241d7888d0569049e247864a81e31b8c37083c1077a17a42f38053044d023e01e81dd00922bf42e585b909923da404780f1024e1fd41a98a46824f01240ee83c1075e0acc01f86e30dbe1f6c77c894512922bac30688e481e32bf4426872114a9023e024803d03ba0f041d782b30b9616e4264808715fa00fc5598aff14ae02d43e7829280bf01a401886e30dc2172c2e385e90bce088c050842e807b023c37086e300be17a40fb85cb0b7200f4264848f009200c457e803f15562af437283810bfa2a5c4f083d50ef5023e02f85cb0b7200f4264804900622bf401f83c1077a0edc1d780f1153210c4502808e81e3012401f86e5070227843e2405f807a021c1e98aa2807b021c01e8aa301e2049c02f817685272c0401f8aff15660f041d78a5105720a3c1604177807e021c57f804915662bf437185cb0b8e17041e083b7090610b456e8455012e242c46789c313460a0c144863512f61e7c764849e80bf049c078803f010e2bfc0248ab300622bf437186df0b9617041e083b700be09fc48c89170c16242c4678489051219844f0849f1601049e0438ae915fa1b8c36e8a57093219441578a5080bf03c40248031007e0f041db83af0026017c52981b705062784093405f8026021c5748049156600c457e803f0b96171c2e0843507b6114424489e114a2017c24c8289119d03c601f808715fe0124559803107820ebc125820704aa28cc0078a5301e2278402f81279ed20ae2078c5cb0b8e10d401f808715fe2bf42e0848315ba1e7c4c0403d809200c457e803f0dc61b842e585c707820ef41db83af0bd2179c01e8a99011e088c21780f10862278454f803f154a01241e083af0566291424f849906fa1f3a078c03d153e00fc55283af077a0edc1e0804915322bf407882b3148a127c24c837d058103c601e8afd007e2a94078845b144a1b8437185e9075e0ef41db83c100922a6404782230b96179c2e3842f00622782078c03d153e1b843718afd075e0ef41db83c100922a642f385fd07fa1b7407882890ca22a9c24b885e81e32bf446784971ed22a9a047c03f154a1b8c37085e707fa17a40fb83c1077a29fc1138253084e1fec54e403d9ed201241db83c1007e1b9413f86e30dc2179c1fe85e900622bf4093803d01e2134c04786d304a627ac219408f81e21c8401f8afd09a61b8c37085e707fa05dc3728381007a049c02483b7078209fc2f481f70062172c2e08aed142a2a3c52a849504a6071c452873d0e7e079c37d8759006e08dc11c80e913c20b0c1bd8293011e12241f78767121a025c48888330d161b22078c6e30dc2179c1fe86e5007a2bf40938049076e0f0401f827f0bd207dc36f80f11612))) (q (q (ReplayFast.packedGroup 6 0x7ba3d9c23f052a08f43d94857848e0924132825f10a70a7c103485198b2314424b8c52847f084c001800503ae08fc50846f784260cc419586f703b107be1328213047a28440f780010716076419282068f67084c12282470e06075414f83250f6520ce1338832909b139c24f824504be09a47a3484184d21892419c245048e0c0c3bd480f85aa033c081480b87360e4436c480987260e2c36c479f802601cc3bb81db03ae091c1b0879e900b168c1db47fb87221b3a3fac0730f9e122a3f2c64b0ca60b5c7a347db8b2a09fc29c853710fd0236046859d10fe14dc13f47cf80260f7c2268abf0a7e165c2b884e504fd1ae61fb83fb0b2a1ae23e5c6570c291f1e22b83ca8f8b09a431345a18b422a523bdc00f04ce253c3b7877b03b51ece1b082068f470a24122477d800a0004123824503ae076c3bb83610ef91dee1b0877a8f3f1164122877d871a1dee16982068ef31604065477783b60cb40eb477188120f2a3b7c267001e253c19681da8ecf00a41fb475181d600da39fc06d0896188c23486768e6713c433b473180160844389472780420abc0fa46e98dd200da390ce1f080a384238ac57904fd1c4e0eb836903b11c0e10981d70def00040f946f180520fea244c26507660e9c1218247000601ac0ed81d705760db41098488891701cc2254487891616fc24341d38016074a374c6ff0f1d1b9620283ca8dc70ccc096468380d60a84010868306391b86124836304891b7e14a82e105ba1b760f8800504891b4e15182448d93086c31746b98a72057a0b2c02902c919c62b9848482cb07c43388248815709bc42180ab06ca05940c6468383e219c6122838b064e1832330c2490c1a0912319c2bd0052169415e84cd09ca04ac1fc4443854618d4221838f10a6091401281f503e20c343064443854618d42218249072a18ca31ac5a50b4e194a319c06f0359183616c8363040d182e28283cc8bb3084c2f645c78042171a2ebc3ed0991173e0df81bd0036002c10880568b9706fc0dc85c7854203722e0c9cb0e8916e6009836d0c3203bc1ef45618c4618941b684d38afe1afa24fc4e70c8e0b5c33b4495880617841f387990fc9122631384838c461206276867688870a8c124800503e910ce2ce827e8863193432988c103e110be0008e9f0df63a441f4803903c6144409b83070265102e04180370df61c0a1f7c45508790f5616d87a287a73a4474f83e90d1e078a1e2c36f03190406083810105aa1c4a1e0c56f1ee21ada164c2c90cbd0ef62cf83b7872e1b3a1d7c5f7046d0e96237844a8703152419b814686fb0b8c083435d8406178c31981e286a714e42a38132869f09544ff88b1046d0d361518814868b11fc4e8430380ca09141c682468603199417e839b0c950bf6332864e85f7120417cc6650c4900c60188a5a82bf00c40af408d80620232162c03108850b060188f4a852700c479c427f8062173a103c031078907161a683a7069d06ce18183b10601067633b867105ae05de131824482ab1f1c1f3411388a203ce247844a818f213c45d40499e0a202201fc6891f26202a01ec6e9079900c601f8b0d007a2af42fb86e30dc20124578852f0ba23bbc780879900622c1c2f485e703ee0ff41f3848f01e62aac37280c681e71b8c36e81e1051a0a244b2403181e60124578803f161a00f455e85f70a121f242e887990fae1f2c2978eef07820ef41db83af0ba6044c0aa83fd10ae05dc3b88031033a195c5898f69091e0f9a0cec5e111e61852018c3c1077a0edc1d781770ee2174c024803d157a00fc58685f7162a14bc77780f30226055442b83fd0a121f2437787d10dd6298c01885e103ee075c14181b314b208dc144828f093e2c4a018c3c1077a0edc1d781770ee2044c07985d3009200f455e803f161a17dc58a852f1dde055442b83df0a02172c2e384350dde1f4401886e30dba195c3058b130d120bb432681d90422252a0bbc11301e6174c024803d157a00fc58685f7162a14bc777815510ae0f7c28083fd0a121f2437787d107820edc0e0825304fe05dc3418b1682ef1b8c36f82fb121e244c2eb867d0389055601f8b0d07b62afc0068a971192286a089c0f3007e2c3401e8abd0bee14bc37580310dc61b742288471147a095411b8a4b0512193458940f3807a2af401f8b0d0bee01242978eef022603cc58341138dc61b842e585c70bd2179c0fb842f0446031a079cae500922bc401f8b0d007a2af42fb85d11e0a1e642e585c70ba6100c21683e90a2200c41e583cd08a2140427f855b05f9031e54b88d9038d017e2388098809300fc586803d157a17dc37186e10092017c5834049962e0edc1d7803d068e00fc5868031126a2c4c32b8abd0bee1b8c3708b150d36267c3eb819d0e9e1e0c24784b91e820a3c52c403d818e2c1c024803100e600f4228844b091e113401f8b0d126a2c4c2f983b7075e1f5c3a78f41051209242ad8348818f0124018803f161a24d458985f30dc61b8402fc5e90bce03cc20e81f707fa2b9450d852f0ba21bfc7828039079a044c535403d807e2c340188049126a2c4c2f986e30dc200f458385e701e60ff47be8ae4807b00fc5868031009224d458986570ba601cc37186e10b9617040138523162e001c1fc8b1515a21a6c3bc89c880632bf4463803d006211442fa89df12e900c601e805f0062) (ReplayFast.packedGroup 6 0x66e2fe843c807b0e4401e419980d625520bec39d0b4d05ee2e7888c82a713d41be414f8a8e2a4a0a6c025043102762be809c827f0f4c2f1411d88120f3207bc1f303ea083c106885281e3075c0018246818f01cc22640b58cca17a2059c4e101ee1a841c4407f8e9e1d2203ec5750d7d01ee1b386be80f3003c13c81d680830b4c1c981e7056500f62cc86d0805f01f412d402d833200b40ae802d0332054c0cc802d037206ec0ac8870805b06ec016887d033206e43df402d8332010430081b90b2621640a6807f023a00f41d082cb0ade14cc03c80c710b602cc4138aef0a5606642c9814d037206fc41d885900fe047401e83a10082180403c885b018e02cc415802f114e20a4468837b113a0de444f802b005a225446c85d30bca21dc2c840798332164c42c814d00fe047401e82cb0ade14cc0dc81bb06fe053c1bd889d06f2227c19d81bf10760d4402086010b7606bc2e680f10b22138403c80b50c3e22a403d856d027e20042d587b70de603dc231849b016210e44568649099904fe0df81b9107613842dd83ad09b60e2203cc4e100f2096c3b287cd0b561fe407d8663005600b42e988d9112903c62dd83ad01e104760df81b90332164c0a6883b008206ec36d86d70b2222ec30c861b115202bc03d89f081e31914368407f837e06e40cc8593029a20ec1678591008206ec16380b50c3a22a403d8a3b10862aec19e8ad4807b06642c98859007a14cc18f856e807b06e40cc8593029a216401e83170646227c4be856e807b06fc0dc81990b26053441d835110b2010430085c9035e06ec2e681b10eba3d0c15f87630f6a23444168f1b1e4200bc45383c1023a05f401e878110b615b40bd856901e204fc459861900560f442c884370ba6066a01ec1990b2605340dc88a706a2010430085a9094a197c2c885c3037e06e40cc8593029a20ec1a88859008218040dd861b0c3202d4454807904ba01fc01e8464894b02c40dc81990b2605342dd81bb0b9a0eb431584a5115a133c1f688b50b161b440a7417d835e164c1a88f4307821d7441681b113ee06fc0dc8199029a20ec0208601037605f407b85a900f201ec05a80f10c3e170e35b80c689b718ac36843c1837e06e40cc8593029a20ec1a880410c0206ec26d84e101e2164430c83c1018d05f60d8878113ee05f407b45b18c8e13322c9c1990372052c451419b859e13840cd4591837206ec444814d116d15be0cc856f1331031e0cc81b90376031a2c7c269048515be0dc81bb111514b6033844c89bf09447cb44d58bf6163a174ce9105d20792253c6650c990efe25f844e87130b3c32f42c380ce11d42264199837206ec0b88a7a832f07fc2534195893a0a3c4674041837206ec0b88a7b032a05740204195808206e40dd819502a621c20cac159008306e40dd8873114601044cb819507120e140a784df126506560dd887310fa06e445185cd077e01044cb8675032a213c1af856f0c5606f4432831f133214cc19189fd037e212c0d78197029e164c3638835106e1bcc3ae84d5058626443238932832f17341df8675037e212c0dc88a3035e137c321893313220b0c2c884d50f0106561da85c30d8101060de887310ca0c7c4cc89fd037621f40df884b0372228c0d783b50b8625ec167853306460d7c0208199032e0afc2d58f21117101061af856f09c20b3c29983230f0216c40ca86e70a5a05e4020497b8d82213a017cf210b5614c4017431f8b920eec35542cb83720de44be889e823b0c7c165802d057e04742d5897a92fb17244f444df8b9a0efc3228674805f00bc26f813f12f705e407d487382a221ca08ec02d0596047409f4873837206ec3dfc15710e514d629a87bf0a2d22e629681790275222e445814d1171216e0a6856f117521660dc81bb037a216c0a6885892e700940f9496d91a609fa2bbc2d1050d0f162bb83c4910b253c4424969865e25962a1814692c70a840f84961851e17ec320495f85b6041a4aec46f089925561548248929f0fe427283fa8c0f181c344494b86e22526168827c928f1134271844e928b11a428943d9801a0f624a1c7c90e7924e62738676926b09e4072847f123318942dc8626922f000c7b545a78b4e1b3a489c5fb0ba124462b9887f09d61f6a487c00b0d6511f6008847c921b0ce4123490b88220f72484c50b07b9241e28d84fe91f7002475548f5874a165c22648f3882617aa476c257038d047e151864e823b2bbc4a1411b9d6e3b441e6811f039100f608e811b0079203e274880e91cf0cb419281f2850b0da41b6862681cb003c13c81da81c7038c00280e480b7107400e83f680af015c02d84f304150a0614083b30509239622b898e91c30c940ec48df80b6015c29c84f304fd23762fc8a78827b0b3c270813c91b30c9c16981e7045d234e29f853707f123262d985bf0999231e13b8273040d09c61388275040d230e03684b908951d9e014876707f614e421b48af804222ba460c4bf089522c6012830f03e922ae00d800b042219640db88d503b20ab40908030914b13cc082489989d2165c2674897801e11d413c80a8911b0844005801b1422076432c868d83e60e4c19280308243006c0058121065e0762090c05702421a32442c43707f12146428886f90de12742518e1c90df38b424c8e2290cf13a4083485d800207440f841ef84be)) (q (ReplayFast.packedGroup 6 0x1aaa516c54513d11f8e3e887e2944f0e34458442d885a10d400683de91a30b7c083479b872a04ca2bfc36d0d7d121e2718485090e15fc31147738b7e032a318c3930716092226cc2d504890b8e27a82e2863301bc77142f785b22ae208cc36b019503d60ff84030c5a125451383e70d2213643c8879b1d3e3b443bf8f010392178c0f181e106aa0c6433f82e502320bdc3b988d101ea18c42844a278c5a183c24a46c7864a1b1a512c2ad1161288e0fe8f0a93870a9c4e14a1b8dbe193250ac0050491283e15e86330b4a2a5454d496d92da133a504c0250259281e00981d893fb000c12249f980e609124fbc0270b9127ce197812c8dbb083436e46f9804207b2171c2e302051b7612f82950db9046e37c81fd023600e24f8c39305ae081a4f5c1470259276633289d58c4a18844e9c37101dd15c62b885370b2a09fa21fc457087d27464e88d9a8e2b0f741ed85370e2927460858cb4939b11c41ed4981813e1de22e7c01b0b9d09c60078270917301c445c434f8bee0d3a45dc439117522ae00d88aa82430ee409049119222201a10bc019042d236e2fb88da921317dc484426180ca098212ec06f1301096e12e802104b5272e00480fd002e01624e4c84d0c99270e14c8206914f00a412d806b114d26fe1de8430937b07fc18249b989e228724dbc5f7173d1a0e10d86829067019441949af8446002c0ec49ad80e609a412386250c4611cc03d469789721a5a499c93312a926a6185893e934f19942f347539e821d4c1f344df8bf6137a4cfc26f0c4d255674f8e9107ce25540f048358806263c3cc8f051069173e39885cf0422196412f899e934b0ff434c85ec9347084c0f9427183b2076c1078270933f0cec103499b8bda0b8433a4999897e0bf24cbcc890bf23202357c4030d5e263a4c8c5f31ba1263e3a0874b0add263673285fd1be5262e73485fb1be52626780856e917722ec6b849838bf2391a4c0c26d12fb0d04123497b88a2189a4bbc2df0209258e33285ea92ab07dc545494d84de11d431249338caa1902497c21303ad24b613486d285f709bc17d490d8aea1882484c5fb1d0123d646d8e0291c339c42fc8e8091b717f473848cf8da20bfa45dc5f91ad122e625484b504fe11cc2a9844c916f11cc2a980c6916b15840ed482b9dde20aa459c5f31ce922ae2e788aa82cb0a8c0b248ad851a28e2133c26703b5105e20b867491571cc40db82110cb207cc0ec82d10726239c103468d9422084c0ec868d03ad00c64738030915315fc24648a785420592451c5f508aa25da44fc33d1b0122761798d90842f0c3410b489b8f92178244bc36105fd2256129823680ff17cc03f432394120c8a3dec20510751cd639a87bc911b130c258827e911713041fd48898bf217422b7c1ff0add220e2fb8dd690fb17d42fb8cce90e717dc2f98cd480ff195c03f48718e0e1d02425c255109521961b78cc889bb123c26e485b8e8a3b4441d485988be095c042485385ea38fa1b7c2571eb5062e0c5836506de091a401c2af086105ae0cc82a9097e05aa3d0c2ef1785082610487a11005213e17882ef19ad1e2e178878a909717dc11c403f8a0a0bd401f483b85de07223dac4050f6920de129889a81e7114407983e6906b0f9c08983f0905b1c3405d456f838e15bc026482b85de3a8a414ccf70be633d2413c1f5064e07c23fcc6cf08611f3e07e80a48f9b084445747bf867a08e23dbc7b71c7a17ec6ed47b78be617dc6ee47b59a7a1b92118c1f103ea0c9c11847a39b12080c6bb478f880a0f9a3c5c74103950f6621283d88ef7101430547658b6616fc26345d58baa1e223b1c4050d2101fe320807f00991d762018ed11d6e1dfc0e383f10c1e17823a4c2a303e91b8e05288db0159180e2fc8602894b129464046078806181a368c36b06d21b441d9836b06d2041405246db86d20d8422c46d78bf614ba368c0ad09de0292363c38b040d1b062fa840512591ae62f98455137510ce227894708651ade012830d0dc607ca287c5b30b6a143a350c5bf0b8a143a341c01b03e5085e10b81f28793006c1e446638216314232fc5a70a1d19260858c1c8c8b17cc2e8464385aa04122e6c5cd184a0bbc62d463b8a3210644a9461f86c602ba30cc10b18b5182615186e08c0f1014597460582162c922e6c2f105ea305a2e5c2a303e1172625b844f0d72112a2e3c1fd0071170e291852a8b77009c2d5c4190b5314741fc45a78ae215e422644418bfa1102235c067095611ac225459380123b8a2c8c1fd12ce07842b7c24b0f4515b600e841d07f114ce48682ea8a57009c1fc44e1821a30aa26dcc550216307a01fc4db007e0f3c3c7878b1dde1f4430381ca807f1824302803e89b71bbc29787390fa23bbc3448611039512962fe8c4c893717d4232c4550e71118e20183a284c3098414c8244888717f43dd43ef8be6220a1e9c5f31495049e2f981268783000431d42c78bea24ba017c2c7005d04861088120875f173c45540ab80ca02aa1d0c38d0ef505960b28a9a873b1f3c22540b3859e02ca1c4c32711c10dfe23788f486fb00244a6433b853e07c2080c95f02010c8e2fa83ee863f13841c4422d8042258a115c22d077208aa18bc42312110b2e134877c857f019c44b425d8d061c9a12dc06b0b95086612a83ae837f06e422141b180d6171a0d7c2a30ca5) (q (ReplayFast.packedGroup 6 0xd84363462f8b2e138c13f44178d9a16642cf84fe8307151435541038bda105c2f440c1801a15b44ac818300b614dc2bc859d11ea09fa044c62f0036109c006809900b213bc3ec80c10112040a577c47f01310ace1d383b30565185e22f82550c2d2bb624c83e6929b20544a6849f021d2bae2ad847108ce11b4038850b04fe1b943bcc5a50f051b960ba816f06ca1de20aac95b09460552321c45f0dc9033e067864282c71a6c0b1443d84a228e20f5c49d0bf2115c21e402d83d600b251fc06f05a709a43f68247048a076c3bb82d315391f8e34d8a3f0fc6178a544c5671ebe10445444ae983fe2b9e28486391d223b4457381e2952b0a140ed4a13952a04d2504c08b11a2039a1ccc8b1061e0e6450448f191e2100c50948f191e2358a573c2e503912b9622f873895c707dc56e4adf83fa2b7a570c1ff15bf0c2c56e435d86160d7256ecf9103912b6e1788d0695b30bc46894abd893218b21a0c06f048e09141a1834115792b5e24c82c695ab17d422a8b0495a3115409c4889892e24c44444acf88be095c49e4acb891e114431641138f323c141f38113079503ce2848b051d3e03ca564c28f1d392b160858cfe957b0a54103468784521a1a062c0c502d92aee085810d19292096201882507e126fe15189bf0e9126c62e88407136102de0f080b7006d229616a88a4952706b4541c0191f8d29961b0838b069106361d483a7019606341be814690ef14e41f68a928413082443b42278666089a42ac3a707660ae2081c2d5020516ce2cb84cc87370d240e2838d048904961cd86ce81db14341eb84ff0a22201c2df85bd0b66123c1f6847d07be21540018001001a11343b284c9156a2aec092828905520ac407689171032061c1a340ed9ace357c6a080ed1ae5252e310894b0c4904962df83ed0b661d94264812502a6041c32683ab0d9d049606e8125034605f44b684a70c9a17946b48a6505022d746b78a8317a12aee4d58727055e041c095808a9573043455bc109196d2ad6084810d19d9216e0fe830b10b52ace51d8edf11e6000419a892b127521561ef885507ad18361c5860c95630d9c1034aad866a081a555c2e10bca1cca553c65513a92a967c3813a9547148c27f459b8b3606b2532ca65178e34cc12a8d349543051c13f83290b3a04d23b9c0910ee6051c2de85c501960ecc083477387720ec43b98106922f245c7c0461f89d609fa04dc4ef013515261b2861e866f152419b86aa953f0a441468c4c953b0d841c68206805b0e4c016416580de059254dc6650c95279e01489e70c7609fc28f888a95330e944ae82c514852a5e285827e9527139421a49f788e20e72468c4e911a125b603581a90346036c12486e10691169e4a38523004e27dc25c84b509fe169c4b64a8f89460a4451e4a8d8a8a139413f4a8b834604b23d1c7a303fa08146d94a898a4a09fa543cb6702162cf2542cb7b08062df2390c72116f62df42018b808e431c84540c4070812383242dc85b03c512be257827e94ff0cac18840b385160a34059497992f2072a3cdc79b035929ee0858ca494f30bd45da4a7799420bbc6ae4a7594ea0bbc17a8e3894eb34741788ce290a729d4177885294eb33941788d2294e733b41788d2e84fb0eac13e4a6f9c26115c7154a6b97fa0cf45e84a6594ca095c1288d4894cb2f341298bc88d6f0a8c12d81bf049209140f888b10d6e1832531c10b1a1d277609781350a86277252dc01f034604ba527c01f149d2966660810b1b691da60b78365068d160e18581e50ed20baa1b9c58306e6063252bc91516be2d8c1798b3a922b24545c382f51681245617882ef169d23d6271841f883e0f6a46dc01d001221ec1118915083b107400e80588063236c47a85f51bf100b60168030938700b44e14715805a1c524f8c02d13e110ce01684328ae300b42b846c7805a1b1a4fbc02d13ed25b6016896c84e300b4138468d805a1a320b2c02d02c922e601688b8906700b4419488d805a223207bc02d01ed215e0168856918f00b446342cb805a0b2a46fc02d11bd2446016891083df00b40f747b3805a1eca330c02d0cc11836016860c8fb700b43ed477d805a1df21d0c02d07410236016808c8f3f00b43cf47f5805a1fd21cec02d0739057e016815e858b00b41624293805a0a4a13fc02d04fd081e0168206881f119c2078a558006112a207c40f08ce0f6a2e4c02d08de0f7c1eb80030002104c208840f06fe17244ae827f0aea188431382dd0e650efe03683be8137026c4af4a538026075c55f861d0bd5294613982e103ad1366036837e8417040c10584d8949f068c38d8a4d825e27761948146882b10544ee487190e2232a525c46f074a000c1ed4a49801a048a43dc00b10f5291e03d8622918301b44604a459dce23da2dcc5b90ffd052e0a580808f5f1ebc0cd4a35891e1e0a3f6c26903ad1d4e2f98752877717d43f643b58bea23821d6ced10c6d06f61258244837707f40e441b985462652016c1b903760ed41d681bd005a29141a4806f02dd06f61dd81b9075a06f451a831109fa04c251ac1b9037a28d2522c3b5075a0d1c0164a4388de0f6a51ec0bd1e3a078251dc41307b928e62fe823686bb1a6c1ae495b8bf6256a51bc28b0cb51d0e7ad85050e8528d601284fd025d28ce14581e08093047402488ee8247005c0914a318a82) (ReplayFast.packedGroup 6 0x2a6c34c87e09e2b100c56848a1891e2282789c5f50ddd3c462fb89208093141402448a9889a251c4544afb89c62bea654c10b19513c3e2da81469e17125c3f947698ed205d2784c10b1a5d146628c888c9e0f04346a74f03828604ba77fceff03c53be6129825117ed3bde28d827e9deb35540848ce09de7350c0848cc89d5b3ab46764ef19abe3bb60848cec9dd7390c7018ee7867a35ba1c1c3d30706049a772c1091a2d3b8626685b30a1d3b7613c82f89daf09a448c4ed58a46009c5264ed3828e0ca477e4eb58496021a4f1ceb513c53b361d982ba814f019c0534ecb889223fe25588fe9497139c2788a4a88233b644ae84110c4912f625684bc91572afc40388ab162614fc21a4ec78c4a1884208c37100f9103e208840e927324e452586728357148400f81ab13b92d8e008806715312a5e2a780ed0891204e24582c5018d0f6628583d88e6b112c22684ab1a651046285841107ad103e20788131a6612d439a4a4d949a04d21e8cec509d60f442088b6309fd15e62bc8a968e5f007c3974ec58ae615e427f4ec3801a163204ac2df09de025402281069acf142c699451f9ace147c7134ebb94c20da4141450f8a1e13fa75cc00d0fb13ad6000893a912f1ffc3bb88969d63142c27f4df388e201c4372451f867a37ca254cd0f04ae2eea1f6c5190a3e2c3c409851f0a322c3c25483ed04520f5a409c40f1a66112216cc2d910253aae007897e9d533b44476447d84fe143423e4ea78826266a587c46d161d10ce03884330b2b01c445c844a886711cc234859508652bd604e8af49d4703ac05d4ea18b9211bc207857112ba112400183ed14852c1e0368b0694ab231c54a8aac8e6b03b413f469387ae0f7c2728a54884311dc2108ef485ab1cd40c040df9f0201a426580df05aa1a4a36ac6d517612ebe23b841e8dab042c5ec46458c8a128c4984419929e10641fc461f975e1b5430f82051b79175622f85d50795228604788a10acd3a663a68770896f12dc4344d338aaa34ca74bc47308d209fa74ac5050e711e6e3cd89148a4b11cc292461f83fa1b522b3c2030bc114962b38f5f0a4a187a20cc41904fd3a3e2fb852e955b08341078206951f1b5c443c2511dde221a470c0eb151d102e075840a91670b6455643b5876a22cc4704e8d8b461b3a745c1ff05163b6a28ac5150f0105de0bb82069d03002c3ec4e65877a20141fd4d9180463d723a3c2530bee1d1a558c7410e9616420a5c00912fd02e612880eb12ce0a2c39e87410e161c1c0a580b8933b0e345584531803e039a09dc5310275248e03480e6807b193c01e491f88ea230248ecedd127d1d46204875080a31a6c0284903928e1134239827e897b12f413f45a9882216a2480c471118123fe25d827e8cff267405e467b8cf619fc48e8681124519fe33f867d123d19ee48189010cf623fa6c6ce4505ea339a6c4c855046135a62fe8e5093133bbc4c4499b9336179a6b1c3b907620a1c69ac39b048d34ce2a7827e99830bc4656413f880e080c3e4813e95bb07f456e45d78b3a175a017c60f005d1b1610986c4995b08140e44a85803e2822540ca81150905a60118168923324643ff48958bee225230bc5f70c2d0ebe3e683ae97930cb45e44aff80322bfa455c00d1155294616589ce9437004c52843b588720ed214ac2951435273600889cc98f7002c455460d864e18322d6c4c50b5918be2b9862e80f715d403d41bf84b606fa456c5fb115920de2fb883698cf0d1423f827900f22aac31244f3852a05da029c4f300a625da615c5fd1b952f5612b896686070adc16a830305752f4e0868ca0869f03ac22f834e979b16742cf864a96b704345d64af591ae189a27ac4f515e929e667b828d199522762a18132809f2274712804f1b091aa65ad86a914f22f4a43ac875038d2ea663d8c6708ae2ea244ec89d15b70bbc56d489d913a32b22f7cedd0bdd2f2616c8f3a978f0b7433b45958ae6165413f4baf8daa2e2c0ff8b6896c7155c13f47cb8be61f2a046c7f508ce11b43ed808d10452d86013894e96bf002475e4a2f88de28bc5214b5b8d520bcc1788bae96b317cc69240f3880603ca32ec067001e01e432e82be8743210c1d0881486b7101c1ad409b855201ac122809b01c123de1458eb111ed2cee01481f0962f00943464a538446109c5294ab38826179c2a08ab287070ff41c148cd84ae233251cc25314711e6e1028a748dab2d846c682031af1162e3cd812e870f1b541c3858b0f012c5600281328f4329840ea46a997aa1e845fd46a78d520ec435385bd0d7d26061b589809627004c3464b118a7214ec4d34b0f88ce09fa586c4030c1529a60ff8adc91df041406782df1329103e254840e878b17cc53442298a3e143413f40a9845223ba053c0a7078a02a2585c10b167d2c2632284a30e492c1e256844a882b007420a4b038a22140427f4b0180ce164a57fc51b028604ca57ec9170afa032e48b881906ca032a4fbc06713ed278600f89e0895f13042574afb8af209fa067c4e9019d2be60f981d903e200b40eb4af787160e540b64397855a10c41cb81f495a317d45684373815e189c7a6837295eb13bc312418f821e11d413c82bf097e063c3124af38996137438d47df89321f7c1ef4af18b8a3cb2044c21b0111068603681a092b3151c2a188f58b8a16f41ee84848d8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337470b854d05ea3c8c55149e78d2a007471d41658bf21a8c0b28e468d2b154421c810d0b8621a434a829314f51a56086869514f5277e2a3858a8d2b10e4434869502ca042c4c989c78bfa336a4c9c10b07f233f249ccab71a7523be61f810b1825208631b8cb6902717f46d546c58bfa376a351c5fd1bc5047e434852316c2047c26685b30a1e21a42e182930d4518ee2fe8b7887f3174478285c310d20ff424783cd1e323aca04ecdad082a2d9a00ec439013a00741fc85c3082636b4319c10b19710fe61fc8439013a007431d864b0b7621a42918b61064612bc6df8ec50c6518ee21c83c7098a10e404e801d0a4621a42dd84af1d8a2964319c66513b218842ba8aa2803b007410986c5005207c431d814d10d23b5435586330c8e17a202dc457138d007600e800b00b6001a04ec5d301390b3e12987410eb6071c4108a3881bf007c06f4209859e08223b9c81307b51a4e23789d4882311bc20845a78b4e21a230dc4670d2508a628582288b631ccc49c457d8ab637ca273c4e70b6106362be818c8b73186c2dc475388de189a35dc46d152d175e27285d6831f19740c745e580861dca260cfa11bb1047e013888b0a5605942e5811f00aa162a1f9c8f31d4e26cc1dc86aa864724ec1f989e3000213042bc8a3a813b0c8c04e85519b7615260858cc682cf17e46e8409d932618ec0148439013a29ec0b385231ebe14ac2b6854900520a8c2e587490bca39922a4ca0f1499059e291852b07fa3d7c5b0802902ce279c35d8f45114604346ed4167887216cc55185011c0e37ac2fc83a2813b10e40b3802900de001c0b285231ebe2d840a684cd0b660d040d3816f013a2a8a0b3c1670872131629185511ebd0c8e2a48323098a3e720b3c52316c21bc42b688ef02cd131626283d18216347a149c0270a4610542d483d11daa169414946958a4615465b08ee0898b148c3788b61004e08cc21c84c4864715247ce8dcd004e148c21c85bb127621a4247864b095e15447628aa313b214046e283231b9d192e2918b6110d2009c49d8ee08b5b0bbc53945678c9e049432544c58ada23bc26245499c76009c29185fd1276277c70d42938526154407644c592763b840b3c14d0a46009c49d863b135612bc51285510d763b141038aa303663b540c3857b098a0054140800702ce0dd2262c0630a9205ca1c3c547149d02ce2018752811f080c2048a0d011e02cc2b34169870e1a52023c169098a16b403582a90046193c070824509e2011c049895e92e312c44b84fa1821633427cec10d14f53e6e5f788fb16f53e665f188fb16dd3e5633384849f27042453d4f918212339a7c6cbf111f62df27c5c8fb17153e260ff88c49f0f17f42fc8de88c8317e424b86409f0b333c0858dd69eff07f45734f79860e2bca06fc1a301bd3dde3ee8e2c85d314241748e9c9eeb3a4476885909ee705440424f7197e618a47174f6f8ba21e643c74f6d804624ea060cb250182306a391c72313513dae3a281e092ab24540e54641926614221e1c3c30c810b8e24c8665051617f44aa87570f5208dc171819a9dd33ba451c4f6984a63e5a7b2c04101851bb624e86ec9ec7077c05f4ec18212337a0aec2910bf23b6a0acc1ff02c5055e145815d0e1602fc0ab81591d8105762fe87570f5205747864f618bea14ba78dc5f51e3511062518291126505760ae84409d7f0ff401b48b392c622cc4d341eb83d617e475f4cb1821232c27acc00d1f8d2f5600b809a90e3095c4388bd4813f3e0404f89169a8f351c25b8d4a8b8307f4182409b803e026a20dc25103fa1704519409b897e026c460415f8836057a3a8c2030ea13d5e20281129eab09544904f538cde133a7a7c3a9035902ce05980369e9b04246714f4b82122ed27a4c10919b93d160868dd29e23094c78840b783fa1e3c20280b69e8704340848c168a5b050c2c543218be614ba162c01108e20c8429682c507b53d0614685fb1db519460ff8746807b00f43284f3b8a1a3b2a51bc251146d3ce603582a9048921ae24b886a9e6b0bc426f4f3185121be2746c4071111247618389bc8dbf0034757411b880a1e3c08d879089ab0c2c48e429584a2135208fc0250546289411886df052a3a3408f46a3805216a443484151daa06fc5074661845a1a8c150806b061a0c3c3304f2f908e2a8a796c99d1e57199431149a180420a6c4d048038042200a732ce650c99330624c878e8d7700a44d58665029a289429182071d8a1aec310473b8e763302794c06b1d5d21d60ff8403092e0f9c07a88749e4f0bc438b4f25892e18b2499c5af12653b7e0858c8e9567042c64d49db82162ce2479c8f31dbe2acc4ed4f238a0202a2790c40702c5275e4b189d7134d3c761788ade9e37115450b4a7b94f6357a2c9c0650b251d7e032875e9797115c74a43f188ae0fc24efc5d10f5a21a4291848f0a5611041fe854d0746140455143f993be0b1a1fbc02307ee0fe2171c45105c528b66168b5511f62f2a4fdc1fd0d49236e253880505f9168609685a102651e3646385610ffd1076144878c85c7092c17c40c392c628b405a405b8016088c02d88db13f6107406182e280930bcc0244d559ef61dea4a1c02513451d365208943039110a6214866b0be114661788ae0823b04743a6808e87ef14641fb4c999aaa042c64c4f198a02153455147e1934e) (ReplayFast.packedGroup 6 0x278407686d5045202743d18d9b118a35da114c523003a278436a86f504521a5431c8ed11afa12d40e582511b4512d67cb8cad04a22d92076c01d0046148c37a86950de216a4247888d1d8a211c076443787f636f46d68b691af21cec6e143fb8a46007401186f112a6221426185bd11a6151c52d8f3e87ef007420a802b07ee002c63d8d9114be02721fbc41500560fdc1fd8413914e00721fdc63301390fde1fb84151c350fde20a8523003a1bd45af83f71b8236745ed8d791e6a370a1fbc5230de200742478b5f0dea1a54759854d15462bf47ce4327864e01721f7ce991021099e007826687a30f446c9416782ce372a191c9911b9d0a4e17e81251535047e00e80230b56047a114c29305de0c8a08fc11f082624ec4b5822907ae0fbc1fb43f58bfa38ca1f9c5fd1cf10fbe23d83f287db252c2698622823f008c4b840b98216336a014c10b1ba5007600e8029017230dc7a18029803a0fb400e802900e6009c08f439b80e627e422c838d1d9a0e6a0afc3f50aaa057a0dace5307de3962014cab50052007405c8d5f003a02e425b8d411a9e35cc4d48f010dae35c205cc55b00e2169a014c01d017200a429183fb036a2d8443485c318f6144c3468437096a277a464c5f315c9227e3248c529117042464c487d852a38ca426c87d1a1d13160868c98803b00742628e32888b36c40858cbc881f37e42fd8e74844f042c68a40b981720fb411380b887db103c1f683fb804e0fec0da85c3088a3cda2b6cf7119c102e600e80b9096e15b471947ed821632ba2b6c0b9096e131600e8294894b042c61440b9817206d426242958216345a0dac0010006047e2918b610b8621a425a85a70ab6277c69940b9894a391c252811f036a02e461c8c3f004e25fc4e78ba7052a311205cc4a51b16129408f81b51b76148c0138fc712fe273c6af8bfd1bc628dc05c8e3b0ada2e22252c1b5094a043426a8d70894b06d425280271f8e171e0868c368b67144427f44a5823e06d425284d5804e3f1a252c4a5004e273a252cf070bf604346a084d51ae5047e0da811f1b16129472344e1830617a2252c029139e25fc0148de3094a2ff208fc029036a047c2d98fc709c1047e01481b50b66047c7e38cb11a6d047e2d98029036a273c7e38d391b02227c08f45b3836a16cc0148fc7021a35c22d9c1b50052273c7e3897f005204346a78bd1094b17ec54741b5803a364c00e8e33003a06d42528dcb1cea30240138007052a14ac6fc41b5803a38cc0da8f9c894b129400e8029000e162e719852b80de3e72252c029003a148c4a986f1129e0ff42d984ff0a0239441e68f051cea244c6fc432385e635ea149cca705e23312113c2270b8d040e0858c18803b0a4c21c8227003a279c21c8103094a148c434852b0646123c1fe801d0c720fe475989750efe31b46358c650a9a114434d8aa3154e1772081c10308720b2c29188690a562d84191888b0b15089e29180271116089a3adc74b0eb622b20acc98307f1007621c801d02b1171e20a80270a462d8443482270b5223242d28aa1025d00764798103003a10e44f38523004e2d842e188690646222c113858b0d460fe47088dd30b8e110c101800b16f5162e42689930b16127c2a387ed00aa10da4f3c8f3087219ac29180271116089c1fc8e1a91e710e408588f30a46009c445822719f92136037884d132523ce085810d020610e41e388f306460fe42fe8cdb10d2264c426806f1949264e13483a1090e21023f6c26913fa1fb2479c10b10d2123c1638d2485ef076417b81da8e5317f46f546958bfa17e4703464b8bfa36021e8c5f91b31040e08183d1003a362c71d85c307fa07fc7268e4b0e9a0bd453945c78b860ff431c83f90efe38645208e1687a3040c00e83d1099b042c65943d1899a0bc41e8810b14d214661858d30899b39fc744810b14e62b82081c1030872192c191c8690b76148c33284af1d8a0be44ec862106e201f4551410382060a4e21c81598a462d8443485b3099a16d42d28ed5082a143a081c103003a10e429180270b8621a444583fd091e089c149866b0d2a0fe46c18e1102b2385a149c9930bea279c73d8e830a32365a113c8690b86009c29184150b520a4c2c58ed31e9e051a0c8c10b19f9040e0c8801d03ba10e429180270b762d84434856d099a169477e812f13d20ca418883ab044e040a0c8c191003a19ac39483070a46009c2e181330ada0c8c1fe81370ba20fe437e8d830b8e2dea394c7290a460fe41918d828e53148c2b6832313f60fe45bd46959c82224470c4191803a1a541858729032230ea394c01d0d2a0c2c4f388f30e51279e2fa8e8491e7007434a830710d23bf424781930ba21c3c7b18ae68323322c64385230b860bc42b6832307fa2cd463681911f1e06ea34ac01d0d2a17d47418d970a460bc42b68add173d1a5634a852302160c8c1fc8caa8e53365429185c310d20c8c1fe848f1122363a34ac01d13f6042c29183230ada0fe45a1466b8bea390a191c8f30cd60c8a0b2c3b31b11047e1478728803b1544014801d08721a5429185c310d2279c0b28a0d025e151c76a841518f629ec08f81090d460fe466e4a0d941e169451281ac82cb21a424785c30a4600a421c81650526283463d888511a63cba506c43910d2170c1498165141a0fe470c4a0d90d2123c1fc8eb31b06)) (q (ReplayFast.packedGroup 6 0x1ef466a40df9f3a052c34a808906960f040a58f9d0a5e3bbc761871d0872007406f879b0a9a09444358c0c811302241b2c01d05bd02263b28f9d01120d2e1a5814a8113052c04487b910d615341b2434b87f61ee424b886b02160d2c2a68cfd08ae12d45e242df8216342a0decf9d115e0abc010806907f60b7c0d187d48297052c0de86d71c651ff65f982511062231236bc14b052a06f61e08661104206f404a806d003a00846f18e471c4e386c2fd89130dae221c7ab87fc9043027c7ce47ed8216043464b473b821a32921fbce090bf63a1a0dec09500da00741fb414b911a052c0de825b115e07dc3f6873b1b0d1fb60188f270fd906f6446814b078238cc1da852f1dde0bc40de882114c506f603582a1037a072a410cdf91042345a0a5c0950cc2134400e802111420f043eb88a30eb238846ed809f1dd6034c5fb814b0e3a2e0c6728d551c25228e45086611bc6025445083c10cc213442978eef04a63d6c67648a18cc20f0404a84d11142228c086809f1a91228e178809509a214bc77781c903ee1db404f8eeb05d60c1c7988e9c91430bc42978eef0396094c04f8f06808b00740228f9c911b3c2472545eb8caa17aa39dce2b0e8e375a23ec31708f91346268873a910b3dec3b848739f0e3792417c5fd0bf6393a3d7c88708ae1eba3e5c7cb105e2372423c49707750b06247884705811e6e0e3879b03951d4e3a98bc71db121a64398cd30bf63482415c10919c920864158e8e812b025455443f58d460fd46eb48198bf6378a408c5bf02c1037615781a301b9103e34a840e81bb01a4010892301ba23440f8478585ea137a16fc8af055e01a4010823105be1e123fecb8902962ff23dcce470f2b042c695476599b6042c6f144e189c217aa39dc9091c0d025603684bf055e0254460472d880610145cc40e18bf6353a04ac02101c202540f8471b918e1892160c175058205ba1cfc30f05560e7a263c01b02950b4616883ec81b7036c372422d80de06c600e859c82c30584265409180d625ba022c3fb00de02440d181b1098e0114116470d8ab60b0a053c0a7018d1bd620286f188ae21e234bc6e108f306a41a4441f88f2107a263c01f05422a140f8409183463e0439681b109d202442638557122d08e6039895d06fe11bc11c854f023e142c21183d68b3b156c3c18513128e133c3bc859d0afa143a346c06f04ba18ca0acc40502b118ce279862e8c63133c2da859d0b4b16945264303858609bc23a8815060602aa317c14d015d15de1cd83ab8aee0a1c36c83ab0691170e0378eb88b57004423f834504de205445287b88b530e941bf85a78822292c267452380e60e9c1d982bb0dc1130e0d386e4813f027c26144ef899a15344354365803e206448b8365068e0ea41d5830f071a3cf40f944cd9032245c1b28a27068d130e036855b03461b9428944b58346018440c891706ca02441a3838d011512c601280151f8d106620284a31179027e2ad809f0a25105624784510f69104e277862f0e5d0fee0108f5c87f31c3438587950f521ff206fcafd034601a437280cb07ae16fc3b280de87ef11bc1d2895d06fe10445258d33099e359c01083d708462aac24f81f087b311bc28943c1899a362a1ccc4a312c10e1e2038644863f01bc35a4177938605da167c475133d0a7e74b873484f736642fd8d80847301cc2088a4b033906562038194845301ec313421580da3aba0d0c3d90e69065645083e683133c347498a3282c329f4397415f80e21ad20acc1130ba1047e03684bd020f3a5c22540ed827e1422017c205081222fc3b880370bc200bc0b0831e813b027416740d584a2115c0ca40d384a208e2057c207053e22c204ec7ad077501562fc85f51c79008e07281db04d201d200ec523003a1a5c0118055013a3262011c0230a46007452d80d3070e254a04ec0551dc9012e11781d48047015400e8523009602740118c9900aa3b94011c523003a008c25c81a102be230a02ac0af00aa007429186f502b1015600e80af01da01540ee80d30a461bd406a40ed803a148c37a80ed13060fe405740ed803a148c37a805503ba027405780d5821a22ec1fc40af80aa077405780d31de201540ee80af1f3a034e00e80230a46068c0348f8114b61c6c194831107560e4c1c580e701160f042588106815f105470d801d0a4601540ee809d082a2aea04ec1a300d23e0452d871b0282010c18883930115015600e85230dea027402a843902ce0fe202ac3c70872007401185230de2130c02583fb01da16ec0a684191d8a228c02a80d3002a051c76a839901b6033459d8215040e0624057827b1c85034e2918439078e012c00e802307f616ec3788413000d015621c83c70096007429183fb0b7608a2025c52312a61bc400e802300aa001c7c1804b1676036c09740558a46254c378801d0046034c06a812f00aa2cea04ec3f7003a008c04e811f0026364400384b50a8f36ec0868ede896b148c00e80230de216a4209c0d31da9047e04e83f708723714076c523003a008c37883fb0b76284406d8ed4813b10e400e85230dea03b42098167023e3db421b8a7b0c723b44086809d0f4636e44108d76886f01ac52d871b065218c4188411f81da104c6e240ed87ee03b400e85230dea047c2dd8e1b003a148c114ca4f1f3903b600e85230dea1a541fb8439086e) (ReplayFast.packedGroup 6 0x37c019859d0216131c66d8bc50bd717dc00d88448b87042c67a44df821633dc6658bb709be0b9c564459d8dae00cc00d83e100e614ec2ce8f9c8a7701cc35b442d8bd618521a6c42d0a750d1e1a68c5f069a00cc006801b0dae1b141a381b10b860f241fa878e868f1b141a68033001a006c36b83470792170c35e878f94321d1e3eb87590ffa375a1a3c033068e1b161a68ef08d7b1af42fa86c48d7b220c7154689930638ca190c055064119ee41c8eeb1f3d0d361a684a486e717340e5434d8066003400d86d706e60d340868a7b0502042c4e38a188c8f17f4704434d8dae0dcc019834d001a042c50c85fd0bf23352216ca43145e11bc2168d331e7518ce6a785f71add18461408f9c8a77290c517846f0ea610b42bd86bf0d260ecc2d843738066003400d8f9d1f8e0a521a6c5c31f390d1e00d8f58836301c454c40a3802211fc4ec83de8067028c0198c5e80b701c40d8403381461b5c0198373068e126429d8e1b17123dbc20286a30f1e0d343c8805b17f914ee36b8347093200cc0518b891c36260c7b7446d8c6e33721b9c0330dae028c1a3849908da0dcc709866b1edd0dce01980a30dae0d1c2fa837308db2dec56b8b8286e7209c70d43478066028c3de86d7171238cc3c1848f1c36101469e8632864338ac2f98e2c850301bc35b41bf9032391a0b2c8311bc500ce01980a30dae1ef40df8b89050205943518a2509323acc4ba8a19138a153422880030a2213fc3b4850d0a1627540d3866704fd059601980a30dae1ef40df8b8905021a8c01288170dae12647598975143227142a684510006144427f89d50a1a142c4ee8af5034e06940b9827f068e19bc0b2428180de13cc12e860d0932260c317835b1c6e38e453a8610837f1b5c0518033093206fc190846d0cd60d6c3de81b3004a205c1408689135603fc5fe80eb06e6214c6ed8ef9107d11b63de8b6d1706009440b809d163d0c860df84b10f7906fe01980a30dae1ef433581bf06421264236837310a6184471e446d8cd606fc1908025102e2fe435486108643126471f837317f6004450c41bf970e2e1448a861080671ef436b80a307c200cc3238e328067028c3de8033037e378c1908e33099a06cc1408ef900e2156c227844d09762bac2368b0f09fe1af429d867a864338bc038855b089e113425d8aeb120e2c3a0dfc7b7004a205c3eb852f0eb23bbc0df8ef912b636340e541bf9bbe376c4328be080672e243de806f037e38ac3068e2f0dae0f844378e2d057a1914190840700651a2671a837317e9191e038864680673bbc0d980328147129436b80a30e8e3c242fe82f1021621842edc4990c7214244ba8eb3138a3b443e18e9f08a2153428881cb03922bb427f824b03ee0ff428086870d121a642ed86ad0bda189c68c47478216336c36b87bd01461d1c178810b0c2201bc01286b71a55184624c85f910d6180c31c850912ea15342888ed10f863a7c22884ff039607245768501049607dc1fe86870d121a642ed86ad0c2217b43138e7a8e8f1b5c05187bd02161d1c66b84b11a4d1d1e2fc85d10f3222445a7874719f122462fc85d10f32255c288852f0e2221ac2a6849914323ac45a78001002229345e181931d451c9625187251225028e0518294911b18346884887880a2222258c06f0c1908c625184991ce5028e3de86d7111a156c05184b10586221c2ad82c31cc2042c5a786331e0a009441b8d2281470f84085823101462242118c10b046222466658415167d18ce20283cb09df114428942318ab60f8410b80c704ba134c03884f304ba156c4a38823004a18cc277819d0462133c3118779047a05d220ac55b00e2113c20a8512911b1ef40df86d707c201c43238f090172221e06f886185e217dc7b4457d8216348a0dfc55b045a031c0df857c909f042c5a746478c8e16a23dec7bd14f520c62fb8e42904f126420288909043189417c8f528fab1c1c7b947bd82121e6e7ce8cec8cff128c147867f12b519a601284ee80670ff47148ce105ea18dc0fb80330bda0e04430464795320e9420880010cd2199432382308e8f128c3c74717821a276a093c407040a049a36bc01d0d2b0d94713460d804a1ada1b9c3bb14e22332029c05306e513be15186d30e92172c30686d8899b11c428940a380ce1674289855b037e1b4c051816e842f01cc2ad89470a26167424681bf0b0205ba057c217015d12d62fc8b9a895f17cc5d0434b804a3d9a170cec11aa5052e2578a8881cf086c061868281bf042c692408997ee38f47858e12808b19840a58439008a0fd400e80e7011236146ea8e1f01be3e3446281f705c222bc71142e1803a361402784de81bf00746c2852f1dde013c6564089829610e402283f501be022445781f705c223ec6f188c517f90b860738089115e0abc010823105c21c9c15782c18c9a201432740e7808a039c0dec01d1c4d039e0228089055e1c9c45788db03ee037c6f187471c85037e0228d8a811301140a5843907ea391c24b8eb30a9a133477840458112096c0a584390089022604481bd011222bc0fb83c10e4e037c0a58439055e236c018884f0e2d037e04481bd1f3a022415787271342052c2fe8021104e01a40d182c101cd02261b2808902960f0406f8f9d0d2a14bc77785d11e0a13bc6fd84b51bd20fc45f488fb069512d6761834b96e6))) (q (q (ReplayFast.packedGroup 6 0x17f440c4139906204e418083ed19d90c060858829080a0f1c0868c99193a115c582887910be326c64f848f0cca0c0454d86cf0b322f3428741399052209c2028831108a04e41f6cd55080a174478287c71c5d04e66708ce508ae04e4582887910be305c6718ce7091e0c0454d817d0d9e155c1f64845821610147b785d105d2123c782828905161f1c2658c1c904f20c405c8cc907ea209a418c831108720e45c4483f82122d5241cc10b16a120de5da8d5517f520c620a8ef1082a3e72417cf071de520ae0848d42904f35546ef444b80e2209c22548299ef6190a413c46902c1206614a83f4902f26cc4da848a8ffb043435287bb061630d23fbce3d1c5a1b045c24153880a25ec1e540e38ca6193c0be815301c512be2578b9e8e531ca46b48de4885b10b472141318a42069c09845a38f06144c2d1822c8cef115c3da426580de09944be466b8cd638ca2bfc56109d319dc24085bf0afe1f12080c06b0a62022c274810081c303846a5467f8cfe37520c7c27901ca19942b040c9831e3aac08780c9057d1f967c08c748f8717e44dd418392c6060c05a47b78616396a0c7c18f021e0afc44c82c28f5f226c3c347a98346007c096475f8bf61d7a3d3cc7d0f7637d23bcc77918a51e3e23f827900f21ddc3128a1b045d1d6e3ad8c668ef31af43bc470b8e16375a3bcc7bb1bad1d7e3eb85090eb23a44456475b88fe3b7212fc10d0c65087612f821d0f411326326865309da132202ec5ed066e01722d1c4bb15f50bf617e85a3094d0fb6034876885670acc4a483ec8eaf0b4439983b30d7d1d56086837d19311d4e6228a191bad1d1e1448af283371d6c24b87990f5a066c3fb83e68e171eec62942f78f7631420a5c02713ea052c469890a85b3076c50382f705b205ca380c6b301351b267c08c988d1b389471c8e49027e2e1a33fcdd7096e377233dc1db140e092c0fb88f681ab007406a464b8bf23c2a23ec01108f9008e00180228c8f004c44b44a9957612a21cfcf1f109906a60d4839e88271714209463b8c8e39da2a1c901058906362a1818c8243048400445eb808a00222e4c1c1001103be25b85c91d4211bc34989e30b620b441d980ee8b3b16bc2ce45db89323aca2d7c4bb0cca02d44b18545151a3a5c48689028b3b208c1498599153514ee25d882289e711bc33289d90822000c1ef435d880e0d7226fc2fd094e12ec263c80b0d9d0bee332884304de0bec52344218b8a2bc43f2441d803a39b21f9c4c905250f2672e85fb1bd50e662fe8c08872710d452589d4869b17f468b434787e6382a190c63b17350c6e7b288da85a33b6452587528573009429d421b89f63b2a004c0090781085e3258d9281ab10841a640098012035462f40e79e8630b206ac009094900ce1288742806332242fd8c4c80130d1c019801b0dae002401880d507920ae416882170502039c1fa821b0e8d085e16886d700660d1c004803101aa0ae41e483e110a2085c34483c9128238a45fa8f0b1c6d0b4601883471c350ae61e483e100e2156c3c18513128a123c22886e50ef2133c0738e1b0c5a38ea10dc49912821fcc5fa40d580623bc2057cf4d1aad02760848d5e80b33e446ad40318012180436b8033003600c4086810b14f601641408d170b5a34bc66d85fd0bb501660868a7b00660f24004821700b21b5c10d84990062043453d80330792042c00480af013a33445de80d51a350166018803300120d1c0868a7b079202bc02c84de815f01bc12e84f3015d086e0188294842f1a0c36483930d1a215415c82d705a108262518d10813b103c4a04059905e21ca018c0090dae00cc02c8031021a042c0738d1f194a02263c18acb0a25016600486d7006600c4044810b1a56131c300802b03ba336c02c8251178902261168f9c80630d1c0c8400980620024721405992b619fc0aa87570eaa100c2d78ed10732072c0e3831b041100260448347006200cc00d86d7042e1af404e8009106e1c1c78287ad1e3601645f983c91de9016622f8859079e045c67040098036375c24c8f1508aa3c6c6ec888f0f521e9c10d86c907fa1c2c3808eb705123a9405e80e900b20024664878f17c1027600d8dd31c1e126404e8bef079212a210bc089068e00c436b8033042e0c8400d85f704a616742f5841d0d9117ae26385eb17e9167607980710cf50c866ef84c717c2117c12b87431991085e2638dd30bd62fba044c34700621b5c019801b07c21674709875f17ee085c7158a6f093218b471a821b0b960c84044421780361d7c10b8791905635622cec03300360d1c2ce85cb0546086c21889bf072e184636785c38b32143a2cec033068e00c436b859d00361d7c2e183e110a218423c7c11710b118461638e328b87383c5f78a2104ae1b143d387011da202140e5811519b9167600d875f07c2085c2548ced021200fc6ae44a99e923542216c5f31c8d00c636b83470066006c2ce842d032212a4086810b14f60f240188e710932334c3d78bbe895310b40c8810d021629ec1e48ad7199e17ac5dd442d8036170c308842d02161d7c1da8d211a1e3c2c5df442d80361844086810b0ebe29ec03783b5085a22345e084990fe510b625186b90c8a18e44a084a917760ff43f58d0d08be086c21646c589320eea2e1c5c30036184436283c915751b160858cf110522edc24c88e28b3b) (ReplayFast.packedGroup 6 0x9e423f80530689023e35e875280770cc4047819502ea02b413c80e514c201e419682ff06d60314007818d007613120c6c6e3021a018c64c40c5801e33840848c9900c60df437140ad81ca01e419682ff06da0d841b581f714c209e400781dd00c2054c05280ad141611440c68061021a32640628f66831b33847178e0f0a0a0f3c3c386231d2219947bb4175811e0cc40ba8755031905d600e820105be05d40ca808f0662003c3d387bb18c630745968d5518e1080600e8195011e1af45bf8ce11c5e383c6aa8e1c82eb05d40478331001e04343644175811e05d419841958662003c0ee819500f209e4287847f068a18f40294195831a023c198818f05be003c3dd8648831f2784198418d811e0cc4007877902eb003c422415380c21f3a047c08f0bfa0cc4007815302ea039403c827903ee087c17f836b007623ec3fe417582a6023c198800f02ea06341be84430bfa18e40868eb7185e30cc6188a011821063619888fb011d05d6007844313c20df42e34153811e054c198403b9ece00ec799416f989e305c62d8a0118ad054e007844311f6317a09fcc951f023062047c33103ba023c072807914c20cb411782ff031e0e9c15a813f01ca01e419682ff06da0774530822f031e07dc2878279003a17f4007810b1e82043422185d1169a33dc1f98f0502a504fe03c80e5065a0774530822f031e07dc00e85fd001e14bc09f8f010fba339a09fc5fd088617443cc81091e821a946ad8e231ef23162047c01d0662003c047810b027e0434221867b1a4a342c0a7c6c119f904fe085800f08862784614408f803a0cc4007808f05ee27840a7408f803a17f4198800f011e110c2e88f05027e05bc7108e25140238320b7c5d11e0a05bc360877b1c7d05be6278f81095104fe5c18b870b1a2dea047c08f0662003c221800f027e107c23e89e101ce14840d380630aae13fc3b4817502de0e2c0c68130827f278462a408f803a17f4198800f00ee04fc10082f70886043429785d10c721bfc78087991e0a1dfc33d8929011e29e40ca8cee85ef339466f8b410d823372100c01d0bfa003c676810d0a2e110c17b8d0b0ba21e6420389b1040216241f34517904e1d7a100c52f1e02080431c877f080e080c2f186ff13621a741ae85170f822a9401c42f793c22c9209fc2f7021600742fe813f1c423894706858d88aa3a5209fc01d1502174c2fe85d10a123c143f6868d027e182c5bd42f7821617f419882f70b1a142409f8b8885ef00742fe800f13c20bda2c6c331001e110c4f08c5c86631c2c08c8dd717c233246ef80ed00161a8c2c68dd906622f2c6e9458d803a37542e881091e0a350c586858d0ea6374a385c7cb023203b400583f5108a1c2a3e5c0ed02321f2a3f6ce49161a38623e5cced0016110c0848c5f0b1a357a32ecbb517f62fdc5f78a211d290b863f682e08193197406444f588b61f2a15fc969028e25641ef40c9801e032415f807904f23af427a89768fcb17dc692478f88de0b441ef89d312311d7e00988308b3f2a6c149817d0b3e16d4526475b88ee231c48c45a59a4e2d3c37a8d128a1f003c3ad878e884b01840078eae87bb04340858c1b1f02325a1a6c3df07ba1094587433194a621ec75d89ae85bf042c1cf4119823202e212fc00b150504667ce825f01da0b7c761800b02310b7e08580ed001620dc076800b0b75097e00e850f032203b4005810b021a0b7c2dd8ca500323f1c68b834d08ae1d7c7aa8b051a5634941718d1e8273002c111887b135e1c4c75d82ff066202d2076c01d01da097c09c8b7b00262d045b6810916aa3e04593844316fe169416c467b96723e04592425f81da2c2c09c80ed0cf6004c00e810b021a2ce412f8f81168e110c592467b82162d0a2ddc10d021632947c08c2881db007407643f38fca3592076c13901da097c70d85a50312332416c882a831305941f9801305b2039c33d8ebb010e07dc47b81891dd6095453545a5802611bc517839d14860c241ef89d5000a14343ab866f04fe34cc27c85a50891097e09c810b021a0644009825f1e0e16ec08cc6bb0ab601c40d8811884bf04e40c88013021a042c1f98811094a20fc12f87ba907f04e40c883f30216043440882d9802601c435d855b02330b6475d81190c8e05ca408c01308de290c18481b112320ff464f8c11192e092c0aa43f380260852076c13901da02e41fa8dd31992375400981091a863e043a9419b94323052076c811107e213407687790886317a076c811109a20fc1fa870b1022213441f814f021203b42218c2c829f110c60b40ed902220fc09c8e1b109a0fd41f9819b0886316462e814f01da31520a7cbaf029d0fce408884d107e0fd417b414f829e0c6c09883f2909b20fc7c08ef0908b338408486c8907f04e40098e1a9023042c0868811194a3e0461488378886345a418c4431849209e7c08ca09023042c09c8599802633f2209c1091aa1058625f88c1077e104c0b0439380260c262378a2f09e6290c1c983de824b12fc1df899915361664092414f8702269c0a780b484030c2410081e2873b11bc1ce45bb9f0232422cac50508c5032e40880ca827304e436b45258b76165445c852487db333425b8cd4873320fc5a04139908620c409c839907d920660858bba87330e6441b850f82162f121f6cbed027320c441381390603)) (q (ReplayFast.packedGroup 6 0x3c1424c890f02dd03a6065804b007603a4670810d063e3262074c0cb01d200ec025800b02ba28fc39d415d82ba012c01d810d063e32720bacbbf147e2d6a0aec00b0096053e01d85f514320434487831f1821048e4878c2681d3012c67640cb809603a4047814f0246341467f8bb919de17e422b81eb12ea3b3c60d82e1091e153406541238096345c025812302ba012c01d817502f210143788d2a82f32aec67b806f1d1a091467982890c8105d65e08887176d057658d8b430c962d320a7c04b1a1600ec074877d011e012c0a7815d19c2343c5a38d1506ba34340b5c66505f2121c2cf415d80763ce40258bc516a2012c61484990cee33f20a7c08f009605ac01d804b0bea1f5c2e887ab1e0a053c36283bb091e057432180e31831057659280e38552038a0a7cb1b0d822eda047c0e90096004c04381f7029e023c6828cff19be05741ee408f8c8e00ec3ff80130eee0bfc244808703ee012c0478d2116962efc4708f291841023e01d8013010e07dc025808f17762d1c68888e11e523072047c013010e07dc323804b007617d450c87d71db6023c3d5828908b62374120806b1845053e07487ff00261ddc17f836d03ba29840438a0b03ee191c025803b0332090c13282891e560b840f0874b0e1e053c6878b4b177e308424c8796829f054c76d412399c22ed46738b410dea3372074c03b04d2012c091824b19da053c6878cf516962efc6818457080a1ed4472848f093203a40868c210e5e32720a7cd0b029e05ae6788bbb168e054c414414f829e2d42091c03b04d2012c6768d250096342c025812302a717d468b41238096345c0098a190b75023e7948ba2809700ec419801d009501ee19981d480ab01cc06d822c8097012c0858e4a8097012c03d803b043a015413489f903ba11641c6808f05760a24039839d0246141406d8d350db60d9c0ea87c503ee11441e78eb71ed5036e2ad851301b61e0a091c09f0951023e33289ac80f7023c03d411d97aa05aa047c0c5021600ec02a8bfd011e04246ac841504be2e22047c50500e6232472380ed024604246af855b0a2610543728b89034a002c549407b821600ec02a8e1b011a1fd4052809c8097012c0858e3a8097012c02a803b011e01ec085850500e62fc40a98e2104d20b4c4fc800b051204745be415388be17cc74a407b8a0a18ac01d805500e607742018691091e1e0c24588230316153c0a9882304d227e422c839b00f60a5c39f408f818a012c085803b00aa01cc047839d1c35023e315808f08261fd43cf8451049604241e98d58811f10b4039822d0ab6144c3c1890f0dca123c06b85091f8e3a7c0098a8107cd012e0478055009627b428284030d22123c3c1810b0212356a025c0c50a0a00ec02a807303ba100c348848f0f06122c411818b0a9e012c0a9c10b02a5012e039826905a627e469a800b05320ec436d804a82a714141e3848d0d4213ac4408bfd02f2357a09fc4a10a69048e04d800b0e01046626e84fe81db155429d408f811e03160858e26811f023c0858e46811f042c04740a58ab62bac27f408f80760154039808f00161ad4052408f81362ff470d87f50f3e11441258c5f1712080c203840a80fb002c1694055821600ec4198e4b011e015403e8e0f1116141400e8e1d00760b2c134806f147e0914005828916fe35543b1811d0d12123c2cf8e2880fb027400e8e2700760154134806f048a0a2451f800b04ba023c5fe80c50d1203b422884570f8a210470a807d0d7e195424b857b0b661d82076c6891d2a386a062c2a91c362e2462f850509321d8a02ace33018a0154047801d0cba046422d813f00aa197422d803b01da25d448784970fee3852062c123011e03142fa85d11e0a28042544123811e0074335865d0232116c091813f9d2a3832091c03b0cd6023c32e811908b603b44ba82a912a104663358a6f1d2a384a076c66b0cba116c4ba85d109323c140b740ad97f22c7c7468bf4811f00ec009808f147e0272047c01d1c4e19ac00981091c66357c50c8f8118bd00ee01d8cdb0216378c01dc0ad0076023c064811919d902b601d808f019203b4005810902322a0c6af408f8076023c0568119024604fc43485f7096e340a09fc00f0f763aac10a80271835048e01d80ad0232023c09187e500ce003c08687bb02b22c0433d4123815a0464047803b024617dc4fb8cf48247003c08687bb13ee04fa056cced011f042c00e8e2702ca00ec0568067001e01dc04787bb021205645c48a83145902b60b280ac818b04246ac40ad807603b400587bb0212048c5418c2c811f00ec047800f015a384c2fb87bb042a313a056c9f70075023e01d80ed0016023c052ca830951023e0c4803b80763e14047803b066200740528ccb199a02b4072807904f207dc19682ff06da109460a849902ba3354313862308a219943168cd0815b0e7c66987d708aa1b043d58b3f142e23ec60a40a5821600ec6ef8cc9011e374c2828331003a37540528c4509321a443b1840316da376411180790159029601d801d1baa377c664808f1ba60cc40078061015a039403c827903ee0cb417f836b02a602945b680e90ef6101437440ad8076377c664808f1ba6141435e84651bb5023e01d8f85003a0cc4007803b031e014c047810b073e066c666408f8662014c01d800f011e3752029c00f00f2) (q (ReplayFast.packedGroup 6 0x10e433f810b07d9087e019821f0437086c66d421f80662de46f58cdb0212057c6a7421d824a19942aa82fd05860aca019c8430112066c01983008437042c1fa4033806606860d0810b0212027c6af41a1813e1e6a019c1a1160200ec1e0803318522f141288d3119da29cc3914033821604246af810b00760f042898bfd1c96114401941a18342057c0c8c1911c3506860d0810901aa35820d0c0d519f9066e2fb8d2502160592044c19b034202242688095001231ec04489b716f102260cd80890bd507ae73e85fb1bf902260d0819b03d612dc044846f00260f7c1ce8a2f000a22ac2df821a811306840f584b7033603241d78b97034203240cd81eb075e02245ce82158426060a044cb931712022438b41eb833631ec0f5420382420bfa100c4b7072507ae5bc85fb1741070e1c481bb861e231a0d0c19b064231ec2f54183816a1bdc0c1419b93a230ac4e885f703122ae425b8b6b1b9e37246a080d500e21e0c2ad851302ae371414f848f08a218b46e6818d8cca2c4421585e70a8213fa06ac00d08de026406a41899b5617ec6e8416b81be05ac0068a1902163c1c7618c1482d7057406f810b1efe2cfa0aec03b1951037e0ae85f501bd057605c816b02ba0d94085810d031229ec037825d037606340d084510876066c31286551a3e07fc24a419b849609bc6058c0f061626f20c6c10b031a114417c826f178906362e9810d14f609740858189031a0a24153819a8377043453d825d00de0574085818908ae06860c68289054e06540cdc10b1a3e063c12588b307fa0f2c49e878705ca3a6a0cac719131d063e79584d305f106360868a7b0216062403782450492092c1a181971a3e062e17e86cf094d062601d8cb282d705ac0bcc10b1a6105ae01d830b0216043466d8a7b196601bc67e86b516a229cc56e415d8bf21e520abc4bb00e2156422741519bfa17f473740a9815224940b1411580223ca416240e984ae13d2067c073074a0dfc11c85a68157205416784750586043c2ba80ab060603f406740d3803a013e0278e2681071e6478283e916060f32030c2d50a0d013e0a7804f00c2034c07482530496020c0338159022a043c23a82c301e6165c2898821015d04565808b8281a7020c03388fb02b22e22041c03b010603a412880d281d318e4768892106e5034e31c8ed10ba23c145fd8bb50d5218dc58685050c161a1c0fb89a517e9020e04f8ef080c3013c0a786391da217447828233007607740d9808300c23384717803f0c6e182c6aa8b0d05ea38ac0fb83fd16fe38a44b189cb10a238b415e82b7051a249a030c04f029e020c28480e914f6034c073806111f6007c5c4800703fa101421740e9809e053c31c8ed10ba21e64074811506fa2e2208accc101f317340dd40e9829e23ec0748b88810718e4768856d0106142474887d70eb217443d6870f0f320a2c49084990bb62bb450b8f0d127e28cc21e824f049a02fc2af858708020ffc1bc8315145628a43c040838c723b442e8870717fa045404140d38932055a04bcb0116a1020e31c8ed10fae1d642e887ad0e0e094446287f308ae020c042843f01a6259c0e581f9092203e40a8856306ae025c0c0411584a2115c04281150395013e70d815d009e38740b58e2108de144c170416b80760f047888178809f057401d83c102f23a2c70f828b009e3ba45228e2104a22fc4577890516f905760c4803b078205e4788818b08de144c01d818902d60f040bc8f1103162d8c2378e8b015e02640ae418b99ca04246ac84cd02be05720c4c16b02f2062401d83c1031a0a2c11981dd0366062c15b82bd10a2249a0c6c28b1242070c76d418b9d162484128818b0022028c50c8e2883172fcc1718bf4831300ec1e08f111c56248450c80111df105e60b58c5e82eb11c403381a081d307f428489fb1db63a7c074416f85620e3c045411f80da047c2a7890282d700ec0b58d831c2e14bc777816f1f3607f4236416f8076360c3148cdc82d7053c0b58ec311f629ec7a582511f1202bc04c84510ba21c1c756416b829e27840aec52f1dde0574128896712a9057601d8b1f0d5206ea0a7c03b0781048e7618f9281d30c1c3a340cb85323cb2046cb591a55015e201894111121264611404b880a2b4201dc01d009600ec032800f1dc6012c01d8065001e099c3b782ff084a1b42025c04b1a16015c025808d19da002c025810d15063292046c057009602346768cfd16a2105439d408f88ce15e41a6408d80761fd4046804b19da029439d4057811e012c0658d071a2603a40258bc319f2115c01d80571a4609a4487887b184a2af468e40578096015c67440e9811e012c0658d070016012c6898ce9007603a46918a3f17a503a6005804b029e33a2047c0cb00962f0c5a78d071a2633a401d808f19f2115c2d284051a5a0c2c34f83ef1a46347413482cb02d5032e065800b007603a400c800700de0b82074c0cb0016012c01d80e90246338408683191931048e0ae81230076002c025810d121e05d467e84571a4a09a451f887b18222af464d412382ba015e789876b0bea17443d6852f1e0200ec005804b0246243c1858a6703ca07dc14487131df6076417f82ed065e0bac02b83391429048e67d8f1b02450576025803b176a337422b815d19ca09a4487887b182e2af4671415d807617d430085d112ea) (ReplayFast.packedGroup 6 0x204c6158da0814b0c944f9409d8996219c4744097804a2702046c3b1077200cc13481d50ac201f4496862f09d101f601d8550809b029428d8b0e806701f4019808d009a0ae46dd807d0066023402682b90a910236216810b0119020e03982a30c12025c36c880b069101f655a8023009a00cc039814f1562020c7ab807d1cc6386c56f82f11cc101f601986bb00fa329404687830a2623fc28d80a480fb00cc026809d00fa029e04f822c813b00cc026809d029e008c015809b0a86042c0118d5f18be2ff4289845110e10276053809d0f21029e2be809d0046053c1788adf021a35b204ec023009a00cc039814f1562020c7ab87990f06144c24783eb0a22029470d8e571e3a3952041c01d029e008c7368e2715b62b7a03ecd710be635ba02ac09b08d609842388011020a029a026c19b02c9011e1568a11072d008e0118055006719ac0858152804700cc119804d0046037c0de8033016a0974041804d0466008c06f8e1b008e12640d0812500fa02741e0837d17fa33b422b862d1c76063c725824b0e8502d6019804d0466008c06f8ef0808f008c02680330466037c0d0812500fa011c62f4083824a068435a402380461542026c04d00460154222404d80aa020c05a81a100660134123824b04920a2401d83c10cb638a2026c13107620ea405a8083007602743158047078204940d0860100aa00cc09f8245051200745618ac118a638747148349009a1d2c3a287991da21dfc0bb81ff0d5e100c0e380f5032a23e429385650bc2128424986f310020b2209fc055007600cc137824b02620ec41d480b50106011c1e08125034200745618ac118a63874714834917e604fc0bbc31f1c1d04fe4c487e7131e1e644de81ff08061abc0cb88f90bc60f9c293856508ba1a3c09f4131810600ec04e81a100aa00cc098821f02ee0d0c77a421f81060154019825d1de902d601d809d034200cc05a8131043e09b41b38f2a843f270c0db4131848e092413689c2816b015401d809d024a08944b183b1031e092c21383fd01060f047078e4b19c20bd42828978810700ec023809d024a068401180550066043453d825d043e06dc4e1822512c602d419b832b010604c42eb8292843f01540858d0d00aa00ec1e0821f049626f41858226843f00ec1e081a1006601540ff810b048a0a2402687451da22b640e441b780ee0922092c055024a20e45bf4125824a00cc11980df171106860d080550b1600ca0d7cee514f506860d0803300de29ec11980df1dd90686011803300de151a092cb6b0047015401985eb03420b2c1348659024a096c151892d0e920a042c78a650045068601985eb00aa0ed415181b7034201bc1218b5c834300cc02a860d0769025e2f586d3054609240f789c9035d01560198055012e20cc2f5409780aa025c5808b6a824308442e7800b03b2048419282a10df103f636e8073125a09a44fc84590f6603844ce820f0afe0752070c26909061f12044c1a102862bfc28d855b101213fc188853f064d0156019805501da025c2a8807301121b4c15186d903de131c0704055812e00cc07e8055064612bc108801b0e62002c2e78fc702420c7419d834880ab025c07e803300e62944134800b13f2116402a838d06921b6c1b381d50f8a188c234819d04262a1a10ec9f9093e188a065c07309be032c112859c81970a9c039817704da032c22c410f896e2534087847504de12ec410418d88de142c1eb40979086025c084818c8437003418b8b0f0131063610d8d5f043600ec04e81570782025c25b803300e6057c70d8e27106a392c71d803f031a390a10dc10b012d068600c851b0a59025e01d8047013a12dc1e0803300e62d446858097178a03b435a8cfd106a347c6768a73021a32943c1818d1a6212ac692830b0416095c567830507fa01760fb805c831710a4699409d956a027207ec5eb15720276019809d008e08b453d409d8d1200cc2f5816704660272023c0330bd608cc0d0804702ce1a2404ec0df052901de25383910315011e0198f39049601ac15486e10332011c0d085eb003e02741a188e90996068c16d848f040e01dc1438101063e050452d8a8b0a220ef418384a701fa0874085821a843b362c7138dbb1c7607fc77f40fd83422ff401985eb0466206406f8bde80ef01dc07e821c813b087c085809d043f068401985eb198e33b411980df098908760198b9b0bea2c8c40a8b9e82a7054c692421b9a2e331c6598cfd1a16347c22b8196824b12d45d040e180e6272432940c391ce0752044c25b0011020e00c812f02660e540618225062100ce019821b003a00cc04184d104720384038855b0f06251428982c3013e130c2674083811200ec11781dd024a090410e831b0106087c121c10d1711087e3328b0115fe3a5c17c894b0c42062c1b8827c810708bc120808903ba00ec10e82930956049418d821f078200cc0418242831b01c42ad818d053d090e11782410112077401d821d05260f040198b7716a62e245ba807106160bc457185ae810718ac57f829f13ae3a5c699807107fa0be46a68d471a86020c125878a848300cc0b2c0b902c904961178033077e04942ad86330473042466d422f803a087c0198089007608bc13d898b03d6382c20181ff07ee1d3417881be845f087c019862b045e20bc3c18513091e114431684c0845f))))) (q (q (q (ReplayFast.packedGroup 6 0x2340e3874100e23d5c018c1250062129462f4031806600bc013826304ba02e401c8049049602340e3873d1d22078414486d90686081c1898111060e1d0438386fb04de08cc09284390c020a442ff871f0f6200d4606803117fd00d60198601004603ac4658035006e135c230808102fe04ea05bcebf1165025e27788ca8073023401181fd005217ac017824b01720494013803304de081401c80970a4a372405b84151b8902de0678032812f008c0fe82051b9900e60fb8071096e055c04b8c411b8e2f742898033004600ac228846f1196187c38284050f120f2a013c08d017201c401180290bd6009c0ab803903ee08140fe8dcd012f00cc33289630bd216bc2a28106807302e401384b70046023403880290bd600bc1258033038e1cf43a08e910072025c5198dc91eae0f646e24097805e092c011808d038e1cf47488741017212dc0928071005217ac0198c7918863d5c0f18c6f060e00c201cc02f0496008c04681c70e8202e401384b7024a01c401485eb006600e461e8c4902223d5c1838031188d00e6017824b004602340e387410172009c25b8071005217ac01980391b3e3d5c07a4039817200cc386803301720494013802f0496023408883070062008c0e3873d1d2207843a087070df63a7c25b80290bd600e422888cb17ca02dc7a840398a2602e2018c071074a11bc4ae81b10956154c00088ff06a60f5c2b8889c804f049404680b9004600a42f5802f049600cc018818912ce1cf474f86fb1d22009c4c580b7012d009e01180290bd606240928031011a07f4017824b12ce1cf474881e10516206c37d8111060e02e40198525004e07ac01c8137026614742194039804600cc01a803901d60ff42048be9068a0f22092c09f017104462e08022817300a405c821701720fd4024802303fa00bc125830501720c2c1a340df80d2027416d88e8817301240178033046609bc05c8bfd01be206205cc0b9006600bc131825d00de0124011808d03fa092c4b3873d1d2207841448249068609bc015809d01fe2ac437e8305046600a42f58125006e0ff4459822b004607f437e8035036620f41728110824b008c0758c5f01be0c2c63f40b9806600bc131806f0092008c04681fd0496259c39e8e9103c20a24015826f013a08cc344899701be206c73a408d80520f02024c0290bd6152401485eb1b7500be01785fd011a0a54024402f809200bc05c40f587b23672046c029011a0f0402485eb096e01c401980230f06156c289848f12ba114407a80b58b5a2b7c0bc408d805e00cc046809787b20f22046c02f0046007420a898a809300bc0df8029009202341e084b7005e01c401980230bd636ec0fe8e27016a025c62f8bfd14662d8c3a58f571c3502d625b8e27004602d420a8dd2816b0f6401940978046106c62f408d8066008c015891f02c101261fa802f805200cc037825d048a091c1a18049011a025c0c78245078218ac14485eb00461e8c05a8233006618040118dbb14462ac40f086fd1e0a1d14768877f12ce0d540178e3a816b008c12282891b76288c55886fd016a00d4088c11119d902d612282a90066008c0158c5f01d6386c2d58bfc812f00a4024806f048a091c1a1808d078217ac04b8549004601bc12282890466037c05a4097806609743c18513031e134c10e408d87720a2401485eb0576023404b85f9013e00a42f5802307a2059c05aca2305de345a04bc08d005217ac1198dd1013e037c73a408d8346007c01485eb0066008c01586891b76362c45b80ab089607f425e848f0972051409787a90a220c1c77f8e26809300cc12e806f048a091c1a1820705ae00cc12e862309a61892014c033011a01f40148269068100a603e8025012e001c03e8029081e2894046802511aa081c01988c70046004c394804906c20d9c0ea86230c4e3cac0fb865508a2054420487af0ee10126014840f0066023403e8a25118e009446a82070092003c009809702da069c05a871b090e159a05ac0970052103c019808d00fa2894463802511aa081c024800f02e6004c39480230056199c3328151081219c431382850d5a1a9c0ea863b03ee00740c2834707ea1a6c3f182e7130d012600780130066235c0c386231f2a189a014c07d006603f403e80290bf6049405a8049003a39a2024c033004612dc685841d042a39ac71380491ccd02d605a8125812e00cc1ce81908053025c019839d024a00a4665412580fa02d400e80330046262c66682151bde37546f880491bd902d620a8022812f00ec0378071016a018c034806f00e20014001808d0066008c0158b17012e0834092830f0082070c55681db050a0db41b583610c461204333812b026211ec0a582bf025e05f40d384c882633b14242412b80c601c409581710ae61f6c2424125812e08340018b1700c601a40378071000a023401980230056049458a812d0a22069c0d288c7155a076c1b686270c461144240866703ea139c0a8813104fe11ec3b38729104a2632098c3530a6e23d2092c09700c601c40028003011a00cc011802b028e256429e8135034a295204bc00500062be2046c08d041e025a046c08d00de01c401d80b4820b0cbc19981d8811b0234107807c81eb008c6e287b51b910236019803b011a03d41ce8097004636ac2fd8dc51ba212dc20a8dc881eb023401d8097016b) (ReplayFast.packedGroup 6 0x8343d0424d88ae04da124c2131329006601d80190026002c65c86c116790066130824d0076093c59e80191972054c3d68f1b11de3d741244261807632da127c03b0d8232e4126c03b044a04344778f81191d09260868c8e84871bdc2f44233803a36bc0098cb70466004c7c081091a7509062f58cb6847b008c6eb423b804636ba0cec4ed033908e67688166846f3e04119c22511dd034e375816e8047008c069404f8046013a054c0230151015e0118056845f008c2ed422b804620a2113c0231d2908960118a1882b3008c0ac421f8046271210ec0230785085e0118440840b008c1fc41eb804617ba0f1c02305d107860118ae48387008c1d141bf804624ca0ddc0230d0d06e60118ae68367008c6aa41b1804627ea0d6c0230ba9069e0118a1680a3008c02841a5804624120d0c0231281066e01187f2832f008c1ad419580463e7a0c6c02315d1058e01181628313008c3ef41878046118a0c1c023160905fe01187be82f3008c166417780461ce20b9c023047505c60118f1682df008c297416d80461bba0b3c0230c71059601187d682c3008c30a41518046184a0a6c0230c7d03be0118236807b008c7b74037998a042c6dc40358d7611bc01a85d3006e0b4435f83b306e216c4312403788de144c06a801d061223040018036806b053423780d5003a00d40778003000a0f7c349803d149618c201ac46f0d7601b458384d9082209fc01a818c829b11bc28984f3197e042469f408f81da0034380808f0ee5052e0118f96827f008c49b413580463b6a083c0230ab903f62e280e18d561762029c0b90012014c108886d0e6201e41014053829604fc004814d00a61b7407080fd020e04d400985b902a104d60b080231aaa0442083c02307422ccc58c8b2d092e25d422884571dae2ca2029cb37004605340a5813f020e014c28889b109b5014e004805300261e3c012800700ea041401480871232083424088b4820b004c01281350266069408282bf0101041e011814b029a041c2e8879907ce123c0b2878301cd0596011814b029a041c2e8879907ce0f8409f8851021604420a6c13f001203c40048213004a05320b0cc691652318c7468c6482a7008c2e8414d932a05344d1885513e213820a8c2691169052e00e814a827f007409f814b8cc6306a09fc02302a200240a5821303ee31ec0a98c83166a101c284813f1d3e19543c983e682a7008c004814b042602e40a8820f03ee31ec0b08b2f02c6054c1fe86070caa2ca43c6864d0c9e004c1ed887f0d96138c2bc41618046058405c814b03ee3c8401180090296084c05c8c1f1aaa31940098a2501010586004814b042602e40fb8c7b1792158432a84db02a7008c4f28a9082a300240a5820f055a05441098c7b003a07dc01188c70ffe02e437785090c721f443e48eb702a6058454881630d36195438d862308a21ab43428a8105e630645828c1a82a3008c004814b041e0ab44638aad042607dc00e8c7b05da07441b68623017219540a885090c721f2475b8153152205866398b2f18ca1dec60f415398ee309c6418b0d18d9054601180b909b602a4646414b8012060c004814b00261c4c013414b92e60024512807902960a740a8800302a60ec413b81d5153a158414289810cce127c07381730f0619c20a9c027001105463898389040d052e0f880010e26075c1c48273040d04fe0118a02826f008c7be40c3841e030a098c277004d049601185088207004c58b40f99d020022046c137027e04c407c808d02062ca2046c03b11de03e421c86010d821ae4092808d028b084c0dc413f804603e401d88ef003a318459584550d3e126c4428ecf07fa1404639854d0bb213fc37b892a826f03e400e8c51164e1b0462740f981ce317c07c8137007623bc0098025000e01bc09840f9801223bc1e08f611dde04fc07c8b26827f0f047b08eef001223bc07c8604827717340e44137803a3144595813700120f0447781fd1ec23bbc41d8c1a826f004c00e83dd18a1040e36081028263008c098803b11de18e43eb87eb0eb21eac2e38c81189a2cdc3608c6f002604dc1a58baa826f008c22d88470776095410c87d3191104c67a18023186e2cdc3c180b7091e3dbc63740f3804603ca095c07300ce2e92092c01d16562cbc5948b3115aa2cb2088c0231832307c02b8c1c820f10142038c6481cf171c07340ef81de16a2078c2130dba09a4078870301eb1b1c0ea40b98c32309205bc55b00e2257426682d8812f008c2ca408d98d22ccc3608c84810307640ed8277155901ee2d08f0f035901260b78348807b13ec224402380461ef201cc02704ee2a5201bc46f06fe2a6439a80010a36277c0c6403588461d5a019c51b14fe152a018c23d0916208c30e803c805f04b409a8a6d065e01ea013c02511aa2894103830d004d00a618681ba804f289455681f2804700d401b810b1a1600c41e38033005e009c05c802304de00a4015801509a900de01780b9011a04940138039009200d401880370046092c0e3873d1d22078437d803304de317c1488bf91c461d442928e36806f008c12581c70e7a3a440f082890db20d0c37d803304de097425b803718a22fc43a880eb016e387a01bc4b70496071c39e8e910e8200cc1378a67010200dc63b4081896e300201bc0230e0e092c04b4035817200e4011802f0496)) (q (ReplayFast.packedGroup 6 0x5c090811303ba02ac039803b02de3bbc04188b70f06144c2ad80db0dca12f44fc80cd01ae262412589cf0472071c00a805d1c71020e02f80cf00b601cc00b812103ba02ac01d80f9049627e40418d3505120a941d88311023e11cc41184bd01b2203c4e780b1002a04d402ec42b00b9047e2aa811f00b600ec7948aff0029048600b8113021208b46af40c59c8a085c05c405f80be031400e822d05c1044e0858016818b017c00b88fd018903c602d81671eea049202fc0f100be016c01d83c100e6005c0b3812502163b447488591022603e4090812d1f362ff401f88fb170504b608482571ab1048671f8b8704ae045647d8bfa81f3059c76880f88227005c02d803b078207741cd824b01f3072c7ad810914ed03c602f805b00760f04039822d0f06144c2ad848f095a11440b3812502de3b4475b8e9f1d2226241f583e70b2214441fe84ff1d8a140432f8541091a0f3c4cd8f8a814f016c01d8f29003e04b40a0801480bf016c01d83c1002e017c070810b0212029c6ae40e180e6016c0858167024a3b44748836f0b22038202fc05b007601cc00b83c10216059c092816f1da23a444c4859100bd038635a8b8280bf2ff471d805f171102764b681008133144430140918b262f0a00bcd2f002e00746854017813233f402d803b0782005c178814b049602444fc8459021a0a2419c8583014e328a048c05b00760f0400b80911a56052c125816d0ed6016c178809d021a29ec68a806f061614ca04ec64b1789024602d803b0782059c768801705e207240fb81251d3e02740488593169a2d245a3810d0c06125c53d851107ce0ff40618b2514b60e042f640c3892e049414881be802f02746738b41002e338432580338b262ed200bc09119c6016c01d83c1013a2d046738153024a01cc08983fd01862ed40608ce5033a085c60b8017006611344118473097a25b428d8f028067016c0ee84fb1a662bfc0a188090065030e04e8593168103060b38ed104ae117c0f081cb0d0205e204ec09900b600ec1e080c1013a016c0fe801d034a059c1448ed112ce072412582f113f2338466e888719bd027602d803b0782016c0fe81b919d1026602d809d01322d34060c0c11a51026604e801d02ca1eac68280911a36003404c86b308a2308c0d38d1100be03c2060c1251d2200ec1e081fd14ce339a04ec05b00760f0404e800d0006059c0928ed11d2216445a8409d813a030c070802b0d66026422880c101e3016c01d81dd045a148c0678576818305943d580f101821f0c60e40f18dda345a070c05b00760f0402d8167024a3b447488f2916a207f440d813a8187016c048803b0782059c0928ed11d22030c03586df0b222d22061c091003a340460f82251a1a08b407a409d8b26016c04e829100760f040088115034a00745a28225168d027661480111e51024602d803b078207fc0b38ed1039207ac1728cec80cb1484099405b851a030c032801d013a042c08682850aa2016c0488cf3192a33bc67882810fd2048467b8e8d16850246146801d013a042c08682850aa2016c0098007012201bc1708c99044a3042061c551004a03e4142855101e2030a032c551050a0194078823f01f20514061c0c3050a154410980f10dba138407086748187055c06141458002207207cc285028a1542032c01d013a042c086855100b6019412d84b101ea0b8464c8c1109320682032c01d013a042c08682850aa2016c0328021121e281407c82e1193223c45d686f1193d03e62a8828500422814487824280cb154414280f900ca003c40e40f9803a0274085855100b6082407a824900de03e2104c297022233fc60d849d1a0904461e380570412044214bc1a119fe066c5dc42499a1a34045de8b490dea346a07bc4f10ce9027604e82850aa2016c6708e2f003a009414b81091c3a326413b806f0141027614288330aa20a1414b86dd01ee096c1508091013a092400980f500b20074540888905c103de2a8828501ee15440128285053203c4109824909c2172c55780e18b8a13c40704299852e15440128299000e01bc07a80e7003a0b84112815309322a044984299852e1544012828500b6000c00986b702a61e6400e8851049a1c841f34297850a31ec2a842959c3a21445bf81971c510a4e2db8f46851b00942a842858bd6154207ec157042613844dc80fd143909f62e286aa82af055c37b89b90bb109ee0468c5684ef2dfc70781b319c109ce125823984723d6a137c4cd00a908a65ec8db51b5e08ac5b3414b85e2052a0cec4690cde3b1c4a340c780e6167202dc05b0aa1020e04180c6816301cc1238473033a291a041c0730452091a02dc0730cd2020c330805b01cd020e2f580b100b6020a121c6dd054202720abc20f048503de1d88025061a03da026c157009909b6033815884d3004c3c74039807217aa04ec0690139033e00e80ce825701b40954027804e17aa133c03b088909962f5843683c7078c01141f1880a04da0e6c655043900b60e681f3005a07c2131c3ad02cd057601d815d1afd058e20381628107020c13184a9003a07be03982e101e603d6057810d1565020e36e807301e2084c041881703de1c0c07a845883df084c2f481ef0dee215a131c07300262072130c9d910c6269c4b183351461013e01d804f1afd093670f8bf11c1a3874540824c849f) (ReplayFast.packedGroup 6 0x4465a40318bd6154401582890bd600c403484cb11d63e0424781530f322bcc1f5851114b60ca42f28af7062100c614583c1017206e40b782f103be3bbc3b681cb046a0baa015c02b02160044018810706163362018c1e3005700ac2f5810b0022329c65a810b167a042c1be8bb101a600c2015c0430bd6042c008802b1969010e05a83c0805700ac0214033807600cc2a840438216043465281e30aa217ac019c10b003a342c012810b006616640218fc71a2d010e08580330b3200fe0858cfd044a16ea019c0250fd22d445e28405026e02c422b8d168063094407740178022007411d8dd4802b00440ae8d74802300c400a8055007e12640198011002e01dc0cd810b0121005e018801500aa00fc24c8033002e00f4427401780660174018801100b62e4467c885b1cbd004602d80490062005402a803f09320044019805d0112042c00b8d1d1a461ad40518b4f178607f40758042809314ac018c03319d200c40378f92806300c4019805d0d6a03c45c34043947a0a240db40318066385c018801500aa00fc24c8011006606840cd8e3f17f60bec71c4031802a015401f8499006200cc02d81a1024a031471c403f806200cc05c4011806200cc05c803300aa005424c803f04b20b1c22d8e1717f60044112403f80aa017400a816f0e22126402d804d024a08bc10f8259058e3a7c2c2845b08a62bb4294810d037202240fc840d0f3a1e944f786e701f602ec05e8385033d00c602a8f290062012401f83c7013500fe00f806b0552066404186e1007e123c4b6808b008604bc039c51101ad0126794807300d63ce4154819904d6024c475804880e7044c0394083855202740714031806201cc0198077821633e2018c07300d61b7c4f0810b002e3ce4154819900621a5c080407380e600cc674407380b600ec0848a7b00e606641a1806b05521b8479c824b00ba00cc0d18f29099623ac259809305b60f544af820700ee3b0c053891d1c7101ce0848a7b0066391402d8055002a00ec04c826480bf33045c440338f7a017404781531e0a049440683c700de01cc02a80150066066c22b87c701820fc424783e302ee0ff402f850519d633943f08ce280670174037808f01e201cc041850500662d02041c05d00de023c07883c700e6015400a81870936070c0bb808307fa1144061805f12c619944ec89a7066a3b1c49584fe8187033c5fe408f80de01cc02e808f0d6a03c45c4408f80e601740b38ed100de016c66e8263047207fc0fe824b1c222dec2c98bef06de384c12e818f00bd01ce02e810b0a56052c12582450512016c0928e910a32079202ac055003a341c0de805b00ba015400e82f1029614ac1258247048a0ce414485831a11015608581bc807f132c23c85308063278406f401580b600ec1e0887d00e6023c00a80ed006200fc02a821b09e605bc0788eef17062e1c5a0836f163d015602d807302de03c44c48b8119c638e45fa80d501c100fe26680548063023c43e807300b605bc018803f1312384201fc03110fa00fc00e80b103dd00c604781251d3e21f403980f1002a00c402d80cd020e0c1c0658b7b15fe031c2d1855b0185032e43e8073011e03c401f80b1073221f401f80b1018f016c06380cd020e0c1c43e801502de3bbc06581f7024a3a7c039803b15fe164c32f8d6301861aac0c540cd80b600fc43e808f002a03b4063816f1dde032c0fd81f9024a3a7c03980f100760a240ef89f90db21b8412587fb0ca6193424786550cda0fac1f382870a52386c05883ff03960d241bb80cd019f164c5c140cd82ce1fac092880d02e205440b083590ad6033456685151c9103361ac867d15a605a472640cb80b604d4144891b13f1031e00a887d00b6032c06384df03ee0a2409a40cb811e21f4039805b007e05bc4c48e11016203d202ac17500a9005600a887c811f21f40658015011e21f4065801504de022402d803b002a01cc0b780f102163bbc52b8b491636072c27982571695032e06780cd10fa01cc02d803f01b2032c044812502de03c47778b2117222ca45c582f1021a06e40e58b5703ee095c3c18b8d042e16bc5c740cb90fa033406c8015011205bc0858eef19f233cc5db82f10196072c12b8cf481b301cc078810b0b262d0a06bc7370249033e43e80310029033601f887d01623e72061c87d007e046441140b1824a3a7c3c185130ab6123c22883eb160605da04dc06b00bd02260c6805a807f00fc00e8ac51c3900fe01f8014809b02d402d403f80b600ec00e83c101361e0c289855b0956013404483651c423834712803f19bd022602d803b00620f04039801d024a3a440b78eef0b2203b4087829f041615bc04480cb1622098427f408980b6077400e80891729026e00e82e08063016c01d8f3903320aa408e84bf01360d8c0188ec9075502ae00e8c5080bf017c02e805b015602c43db8e148163016c00b8015024a05bc0858e911dde38b42c88b850b262fe422b82271c8902ae02f805b00ba005c085810705123914139824480bf00740898e2702260054719805d00be044c02d801710ea38ec02d84970236066c05880ab018602e2058c1530f320f9c1fe816f1dde0bd42828239037618dc125869903ee09142f88289039902ae08a8b8681072fd42c98b8080bf044c70d405d829e016a00ac05b00760f0402f80cf00b6))) (q (q (ReplayFast.packedGroup 6 0x19e0ff800d0022098c0b38ea919a501965eb81ff04c62eca029c12716c900f6029803d00c300442604053803200f40118db30bd6014c01e800f004a3d9c0574053807a0184605403d807a01841e3800d00220074201805302ce05943bf875900ca17ac63d818515aa060c228806700d601b4307865717f2300c0bf8513179d01b600885dd00da144c53581c5130901b6603869b180901ae33982dd049d019e5f48b1d17ce1914095815880cb004403286d5007619441e0406580322f82031c0231b6d014e201803d0022018c033803b006e00c405c8ad100a637d42018ad1046201947394067878217ac033803680c700f403183c115aa17ac03380530889019e0ff875d02cd019614780b280c700f40318425004a3aac04b806480c7109401d840311de2b44133805380ce03ca01ec00d00c6018401e8053001a00645fb8e3d0062315c25181a080cb04440d040538076014a01ec00d0bd62964006801100d200f2031c0191c69018603085eb00c2006402c804f001a38d46ac8e3d00c601c463d81591705018e1e38a6f1e4a38aa030c059003200346da801900b2003400880231bb501760068e4080b300d412a845f00ba013c747819503c205e438486eb0a0614143588085043206041bd80590e5500d602e80110182057401a405d80ba017e00880191bbd017622f825500ba0214382816480bb078422f804f00ba185c3f787f11e0a1bac1e5884b08020d4402f405d86be095422f806313fe017403081ac80c70d7c22f87050f12018a02ec35f08be0174031c3cb00c3100402fc1170ad2018202ec35f0ad2117c7828913030604f4400815b022e060202cc77500320cfa027c04f00a2117c12a81530faa0652029c00d14b1014600680191c85013e0088764807f00340088e02806b006400680111b36376c01a85ea807b00646ed403588be004401d8d9b03063764115817b16d9003600e86950032003200fc0b11271003600f801d0022013c2a88035007a052402c805302a63c1402885eb18f6003410a813100ba000c01f805b171210143e38bfc80bb17ac0eb88b503ee19540b3877f171210142f08e3a80a717ac018805300f207dc0078279125e03240288c7b02a6059c3cc877f116a195402f872d0bc238a201ec5eb007a00c4029800f04f21ddc07280c900a231ec0a9879900ba018c467405d96aa330464c403d8bd6014463d803d16aa35740d98c92807b054c78280510bd600d463d803d170a2fe420287c7016238b201ec5eb18f6085406e81530f3201442f58c7b001a014c058805b198200ac5c040358bd631ec5c48051006a00f420c849700a638cc036815880b709dc7174051801a386a01ac01100a200d46eb4051802200346e9801f003a013c6cd8d7f00b6004400f8d7f003a013c6cd848f092e12646ee8053115e1c9c1578ddf04260c1c3298de11bb21b0c028405b807a06845b6817b1bb1007e00f80398032008c0088de2806b00346e980b11de5007e0e08284801b00d42a880690072007c00680d50022006411e8cc9044a048c622401f806a004400f80190aa201160118cc916da377c0fe82628073005c01ac01f0053070402285c8803f01ac01a85eb00262c5c01c801f061a0c3c0148919049e12043c6401f806a17ac0098b1700ee00940508039126a004403281c500ea007c107820d00b60172032c0350dae17ac00c8013162e01dc01c8935003a0fec082885100e500e60098b1700ee00940508935003a009c01c8a2507621c4c23b847b01020afc03288d9010604bc31a817d0af213247ae8f3e81070ef4290871510ee194a032cb1500ca3bda03bc20104d101ae01a806b0bd500d601a8076802f006400b4035829e00d203bc14f088a0064037c2331aed01ae108807900161f6443687310406002c108801e80d30064011403f82a63c140ac8b8717022c345a0401f803e075c38981d9005207b401f80d10149017643f84170e6606a43c6405b8a1a142c0d586cd04fe06a43ad4057949a27742de85b51e7d01566f48b6f070e379a026c4350b6e13942b340438a7213fa01fc29b0556081a019c0fd125d00c60108a04805706840c18ad50932014c5d44019803a042c68580311f3a00ac08580190006018c019803f04ce344c0138b17075e1c4c6868d15168e07dc0b1403f80663e7400c806900c600ac01d810b007e23bc02983af008500fe015803b0aa21264085802b0032000c7ce80630066001458b83af007e2d245de803d01d633cc1028189017613e4024c19313b900fe24c81a1093208940cb8b42806700c40858d1700663e7400c8069000600ac01d810b0aa22c5c02b8d1e806700c40858d170032000c01f401980623e74015803b021600cc133801914b201340248cb9002608da026c00f084a0df403c80e5065a233a024c03b0022099c5d88457030632fc3e18cc3027207c459e4033804a001c015800b00663e72021c08d184100c60858f9d0ab6027c015825f00e200ec00e8031168a306c65d80250fd22ee4075844d0f061b942478193105a0592018c10b1f3a00ac00880b7016233f2015c10d14f6042c00e8d0b0bd600c400a80310022010c08581b903fa00ac59f8ccb02be05ac667402b8162010c0dc81fd00620044015828902162cfc667837d1766059422b819b0f56069c24784cb1829010e01885eb0216) (ReplayFast.packedGroup 6 0x4bc563800903a6293200dc01700e9002e00085eb0aaa153c005801d0036084446f812903e5007600585eb09ee2444288855b003200740c28011038a001404a80010bd61c8401288d512fe03fc09f851f01562df45f880eb1091002e2aa800b00270094007c5eb000a003402387f8801717ac63d8001001e23640f4800a801f17ac00481d88017156c2aa8005012a284a000c5eb000a0034000800b0042008c04a8047001e15542ad84fd1125003e2f5800d00160084009800f0006113c4a3844d091e1234762851101ae17ac0058021001a000c0078013000a22a40048001008e008c0f98aad039e11344a3848d0b020dd419c820f0b7a113c4f58193091e07d414480950032007c0b980aa804700142f5800d0002008402380950012004c008802908620a2402081d5049617ac009802280530ef430840218bd6003c0008003000a003401088af055e28240be8802804317ac0078013003a0064126802100b5005e2f587e9000a0ebc1fd8017003a1a5400485eb140e07dc00c80611c522dfc71881631c5d005e2f5800d000a235400b80291e8e092c0118289005700140fa800d0c9e20142184029802217ac3f4800d000a235400b8283074e16dc367824b08620a24011c16f0dd60064077801e802f17ac0ed80098bd60014006801d002e1c9c63d8025144a268c0fa802d11ce07cc01781d102fa01ec7e38023028e04cc27c80090cf2013443f40098bd6001400b802503e607443938c7b144a07d4473802d005e01ec7e3834b13460022011c005001a00742104021801a007470d824d0056315456b8e34803f004400e8dd91baa33246e980971bbd002600c85eb18f60074004824c802f17ac19282ff06d20094002800d18f6005c58980870cf223641604017800a17ac63d8025001a005c58b8af911b210c41db83bd0b85005e2f5800518f60034008801d001e217414482af002e00645be8bf11c1a02ac6ea834f1c41005e00c80098bd631ec70d800900b22ed45fd81b3163d00260068b8319ca06cc71f40058072007c00480050d061542002c0230072006400680291b6a00141e08253006e08e465b4005802e006401c800d0042001401484451b6a08cc3608dac8053007c02140218072007c0048019007e2d9a002c039002e0064006801d004200141368228800b005c00f80090bd6268c00281588043008c01c801f001200640148dad1c2a17ac0b289a30e061d64010824b12b6313a014c009001a00a42f58013006500a601c8550804700e400f80090032004401f8d9a803f0064008801f0046378a00fc03d078200a400c80111b3636dc01b801f17b21e14120401f803e00a400c80111b3636dc01e8dad13c2014a00fc0170052006400680351b6a36dc02c8bd9003e111422a8ad7092e23bc3da88fb16cd007e00b8019006a00a400f40358022006401a8049047900d61e380170032008c01a80111bba00346ed845515ae125c62287b511f62db2024c3c70032008c01a803d078200441838b0103622db201ec00900920884014803d06220e9c02a82ff03b5015601d8009002e00641118b670022366c03181c1001a092c52e842511de05541fe84051b5a01bc4e68444809300a450f803d802e006401d800d1b6a003c0098bd900b236b201ac017003200340088ddb1ba600d45f04017807a005c021c009007f250c2f5403d802e00a6004800d0bd6084c07e824f03aa0c94270802904fa19d2014c4e101ee17b2004c6d7001a00f401487b900aa017c00c803f00aa002463d801d00c2017414a80250142012400e887f100e186c223804308690186009800d044a09ea02fcc6f051e128c0da405d807e01540048013004a0d2c75581ae809300fc02a800900be1ee401480250092003400880e705b2227a024c9130e1e0a3c2518725017e14440244055807e015438e85eb00262aa41fd87b90052018400c803f0bd601543ff82ed010e07dc38e805f001a004c55483fb0f7200a4032806704aa38d402e80a91c7d019e0568bf280cb003448987ad00220654775806514d50186006801104963aec50381f700c206544898eeb14d61eb4032c383108e38a2030c00d032a0cf477383831ad5017e00680110cb23aec4364055807a064201fc03f0aa1014e1e088ef00320a3c00681650eb222546da403f80d200a60068011007e054c3d680290782004c01d806100a601547028c4b1b5238040188aa917d6211c6fb405580220034701801100c200a41e0803f00a6381c0b2874f02ce1dfc0a987990026004432b807d00be177402a869b092e37d455480b880bf195c00883fd080e2afc22883d30496021c32c81f715222dd202ac3c507c9014e01d800d002201546d28da700a636a202ac0111c16003400880551bfe128c0cb8c7b16e101560088e0700a705943a781670efe128c3228b090cae05341fe868b157e177c22881f71d6a0f4a01fc01100520f0401d8061007a00346f38de91b3a195c01f8c470946015410e801b0422207a01fc0111bd2054c008803b1b3a00c45f1800d1bce1e643d688471bca2aa40058ccb16de101c08483e7146a3512014c03d00c200a402f801100ca014c2a88011189a2a7c01f84a300fd01966d381ff04c63352029c00d0022014c6f38d9d03fe059c0938ed111da3e62029c00d0022278403280671b4a03a42228a4900a5)) (q (ReplayFast.packedGroup 3 0x140008213115e0034003801900162fdc5d3804b17e62c5c0018158801710141e3800d00b2013c6ac8137016229ba003c5eb000205ec00c800d163e01645c140018bd631ec00480010bd6001401387130016146c00b83b1004a001c00881470036002c2908017004a00047e3801303ce1682004c005144a17ac00482708017000400585eb09fe009457c800f03ce04cc002802707622592007c0050bd62354006800e802f00142f5802511aa0034157800f80560a4c007400b804a13f400580010bd600140068011000e007400b8075055e1f3402b817d0861007627e800b00023d9c2f58031000a009c51282750b36) (q (ReplayFast.packedGroup 1 0x64002801100060df45f040038032000c0008011008900060028001000600ec00a400580d2000e2a880018dae002400181910002040c2f540038bd6) (ReplayFast.packedGroup 0 0xc0028001002200646ef82391991000e00c8011000a3bcc028800104ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32538 : (runProg 6 (evenMask 217) (s32538,get4 s32538 0) p32538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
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
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h74 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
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
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s32538 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R Z5964 u74 74),Z997,Z997⟩,⟨Z1820,(R Z7007 u123 123),Z1820,Z1820⟩,⟨Z2734,(R Z7680 u123 123),Z2734,Z2734⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z5150,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1144,Z6356,Z1144,Z1144⟩,⟨Z1970,(R (R Z7151 u61 61) u125 125),Z1970,Z1970⟩,⟨Z2965,(R (R Z7845 u61 61) u125 125),Z2965,Z2965⟩⟩,⟨⟨Z401,Z5440,Z401,Z401⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z6660,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2136,(R Z7259 u74 74),Z2136,Z2136⟩,Z3372⟩,⟨⟨Z694,Z5707,Z694,Z694⟩,⟨(R u32 Z1577 32),(R Z6833 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R (R Z7511 u61 61) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z6046,Z1030,Z1030⟩,⟨Z1857,(R Z7048 u74 74),Z1857,Z1857⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7700 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z292,Z5257,Z292,Z292⟩,⟨Z1186,Z6420,Z1186,Z1186⟩,⟨Z1995,(R (R Z7199 u74 74) u122 122),Z1995,Z1995⟩,Z3075⟩,⟨⟨Z478,Z5505,Z478,Z478⟩,⟨(R u32 Z1431 32),Z6721,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),(R Z7283 u74 74),(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,Z3433⟩,⟨⟨(R Z749 u11 11),Z5749,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1628 32),(R (R Z6880 u61 61) u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),Z7570,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656⟩⟩,⟨⟨⟨Z177,Z4804,Z177,Z177⟩,⟨(R Z1089 u81 81),Z6112,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7101,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2810 u51 51),(R (R Z7725 u89 89) u123 123),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z329,Z5312,Z329,Z329⟩,⟨(R u32 Z1206 32),(R Z6501 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,(R Z7222 u74 74),Z2020,Z2020⟩,(R Z3208 u125 125)⟩,⟨⟨(R u75 Z599 75),Z5550,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1500,(R (R Z6753 u74 74) u89 89),Z1500,Z1500⟩,⟨(R u112 Z2280 112),(R (R Z7422 u61 61) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3495⟩,⟨⟨Z883,Z5788,Z883,Z883⟩,⟨(R u96 Z1656 96),(R Z6913 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),Z7593,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,(R Z6212 u74 74),Z1124,Z1124⟩,⟨Z1945,Z7128,Z1945,Z1945⟩,⟨Z2865,(R (R (R Z7767 u61 61) u122 122) u125 125),Z2865,Z2865⟩⟩,⟨⟨Z349,Z5388,Z349,Z349⟩,⟨(R u96 Z1245 96),Z6556,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z648,Z5628,Z648,Z648⟩,⟨(R u96 Z1546 96),Z6796,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R (R Z7452 u61 61) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3528⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5857,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,(R Z6971 u89 89),Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7641 u89 89) u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1014,(R Z5988 u89 89),Z1014,Z1014⟩,⟨Z1834,(R (R Z7015 u61 61) u125 125),Z1834,Z1834⟩,⟨Z2744,(R (R (R Z7686 u61 61) u122 122) u125 125),Z2744,Z2744⟩⟩,⟨⟨Z277,Z5183,Z277,Z277⟩,⟨Z1148,Z6372,Z1148,Z1148⟩,⟨Z1974,(R (R Z7169 u61 61) u125 125),Z1974,Z1974⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R (R Z7852 u61 61) u122 122) u123 123) u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5470,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1362,Z6676,Z1362,Z1362⟩,⟨Z2162,(R (R Z7263 u74 74) u123 123),Z2162,Z2162⟩,Z3380⟩,⟨⟨Z717,Z5715,Z717,Z717⟩,⟨(R u32 Z1582 32),(R (R (R Z6838 u61 61) u89 89) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R Z7516 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R Z6057 u89 89),Z1037,Z1037⟩,⟨Z1863,(R (R (R Z7052 u61 61) u74 74) u125 125),Z1863,Z1863⟩,⟨(R Z2786 u114 114),(R Z7706 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z296,Z5280,Z296,Z296⟩,⟨Z1190,(R Z6440 u122 122),Z1190,Z1190⟩,⟨Z2004,(R Z7203 u74 74),Z2004,Z2004⟩,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u75 Z548 75),Z5521,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1445 96),Z6738,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R (R Z7288 u74 74) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3439⟩,⟨⟨(R u75 Z767 75),Z5759,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1644 96),Z6896,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),(R Z7576 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3663⟩⟩,⟨⟨⟨Z181,Z4849,Z181,Z181⟩,⟨(R (R Z1094 u81 81) u117 117),Z6130,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7109,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2833,(R (R (R Z7730 u89 89) u122 122) u123 123),Z2833,Z2833⟩⟩,⟨⟨Z333,Z5332,Z333,Z333⟩,⟨(R u32 Z1216 32),(R Z6516 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R (R Z7227 u74 74) u89 89),Z2025,Z2025⟩,Z3236⟩,⟨⟨Z618,Z5564,Z618,Z618⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z6758 u74 74),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2287 112),Z7429,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3501⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5811,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z6934,Z1723,Z1723⟩,⟨(R u112 Z2483 112),(R (R Z7604 u61 61) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5028,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,(R (R Z6228 u74 74) u123 123),Z1128,Z1128⟩,⟨Z1953,Z7133,Z1953,Z1953⟩,⟨Z2870,(R (R Z7793 u61 61) u125 125),Z2870,Z2870⟩⟩,⟨⟨Z353,Z5404,Z353,Z353⟩,⟨(R u9 Z1266 9),Z6580,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2065 112),(R (R (R Z7245 u74 74) u89 89) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3326⟩,⟨⟨Z659,Z5651,Z659,Z659⟩,⟨(R u96 Z1556 96),Z6808,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R (R Z7467 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3555⟩,⟨⟨Z968,Z5870,Z968,Z968⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6978,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7648,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z6008,Z1018,Z1018⟩,⟨Z1846,(R Z7038 u74 74),Z1846,Z1846⟩,⟨Z2754,(R Z7691 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z284,Z5189,Z284,Z284⟩,⟨Z1167,(R Z6392 u122 122),Z1167,Z1167⟩,⟨Z1978,(R Z7190 u74 74),Z1978,Z1978⟩,Z3018⟩,⟨⟨(R u9 Z462 9),Z5478,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z6696 u123 123),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2189,(R Z7268 u74 74),Z2189,Z2189⟩,Z3390⟩,⟨⟨(R Z723 u74 74),Z5727,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),(R Z6845 u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R Z7536 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3642⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨Z1041,Z6068,Z1041,Z1041⟩,⟨Z1867,Z7077,Z1867,Z1867⟩,⟨Z2791,(R (R Z7710 u89 89) u123 123),Z2791,Z2791⟩⟩,⟨⟨Z300,Z5291,Z300,Z300⟩,⟨Z1194,Z6464,Z1194,Z1194⟩,⟨Z2010,(R Z7211 u74 74),Z2010,Z2010⟩,Z3176⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5534,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z6743,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R (R (R (R Z7292 u61 61) u74 74) u123 123) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5767,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6904 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),(R Z7580 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3671⟩⟩,⟨⟨⟨Z185,Z4873,Z185,Z185⟩,⟨Z1101,Z6148,Z1101,Z1101⟩,⟨Z1924,(R Z7119 u89 89),Z1924,Z1924⟩,⟨(R Z2838 u115 115),(R (R Z7747 u61 61) u125 125),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z340,Z5362,Z340,Z340⟩,⟨(R u96 Z1229 96),(R (R Z6528 u89 89) u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2029,(R Z7232 u74 74),Z2029,Z2029⟩,(R Z3261 u125 125)⟩,⟨⟨(R u9 Z624 9),Z5581,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1522 32),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2328 105),(R Z7434 u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3514⟩,⟨⟨Z923,Z5816,Z923,Z923⟩,⟨Z1749,(R (R Z6945 u61 61) u125 125),Z1749,Z1749⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7629 u61 61) u125 125),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5062,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1133,Z6328,Z1133,Z1133⟩,⟨Z1957,Z7137,Z1957,Z1957⟩,⟨Z2887,(R (R Z7811 u61 61) u125 125),Z2887,Z2887⟩⟩,⟨⟨Z359,Z5416,Z359,Z359⟩,⟨Z1316,(R (R Z6600 u61 61) u125 125),Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R Z7249 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3335⟩,⟨⟨(R Z667 u73 73),Z5683,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1560 96),Z6824,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R (R Z7485 u61 61) u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3566⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5879,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1800,(R Z6983 u89 89),Z1800,Z1800⟩,⟨(R Z2680 u114 114),(R Z7658 u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3862,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1024,(R Z6024 u123 123),Z1024,Z1024⟩,⟨Z1852,(R Z7043 u74 74),Z1852,Z1852⟩,⟨Z2774,(R (R Z7695 u89 89) u123 123),Z2774,Z2774⟩⟩,⟨⟨Z288,Z5217,Z288,Z288⟩,⟨Z1178,Z6402,Z1178,Z1178⟩,⟨Z1990,(R Z7194 u74 74),Z1990,Z1990⟩,Z3052⟩,⟨⟨(R u9 Z469 9),Z5486,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1420 32),Z6713,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2217 105),(R Z7278 u74 74),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3395⟩,⟨⟨Z740,Z5744,Z740,Z740⟩,⟨(R u96 Z1606 96),Z6857,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),(R (R Z7563 u61 61) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4767,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1067 u5 5) u17 17),(R Z6092 u122 122),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1871,(R Z7084 u89 89),Z1871,Z1871⟩,⟨Z2801,(R (R Z7720 u89 89) u122 122),Z2801,Z2801⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5304,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1198,(R Z6484 u122 122),Z1198,Z1198⟩,⟨Z2016,(R Z7217 u74 74),Z2016,Z2016⟩,Z3184⟩,⟨⟨Z580,Z5541,Z580,Z580⟩,⟨Z1466,(R Z6749 u74 74),Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R (R Z7410 u61 61) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5784,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6908 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),(R (R Z7585 u89 89) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3684⟩⟩,⟨⟨⟨Z190,Z4916,Z190,Z190⟩,⟨Z1116,(R (R Z6168 u61 61) u125 125),Z1116,Z1116⟩,⟨Z1932,(R Z7124 u89 89),Z1932,Z1932⟩,⟨Z2847,(R (R Z7762 u61 61) u125 125),Z2847,Z2847⟩⟩,⟨⟨Z345,Z5378,Z345,Z345⟩,⟨(R u96 Z1238 96),Z6536,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R (R Z7236 u74 74) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u9 Z631 9),Z5586,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1532 32),Z6784,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R Z7439 u89 89),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5836,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1760 u97 97),(R Z6960 u89 89),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2647,(R Z7637 u89 89),Z2647,Z2647⟩,Z3771⟩⟩,⟨⟨⟨Z261,Z5107,Z261,Z261⟩,⟨Z1140,(R Z6344 u123 123),Z1140,Z1140⟩,⟨Z1963,(R (R Z7144 u61 61) u125 125),Z1963,Z1963⟩,⟨Z2892,(R (R (R Z7817 u61 61) u123 123) u125 125),Z2892,Z2892⟩⟩,⟨⟨Z378,Z5427,Z378,Z378⟩,⟨Z1333,(R Z6620 u122 122),Z1333,Z1333⟩,⟨(R u121 (R u105 Z2112 105) 121),(R (R Z7254 u74 74) u122 122),(R u121 (R u105 Z2112 105) 121),(R u121 (R u105 Z2112 105) 121)⟩,Z3351⟩,⟨⟨Z676,Z5697,Z676,Z676⟩,⟨(R u32 Z1573 32),(R (R Z6828 u61 61) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z7491,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3615⟩,⟨⟨Z990,Z5938,Z990,Z990⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6988 u89 89),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u49 Z2693 49),(R (R Z7666 u61 61) u125 125),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5976,Z999,Z999⟩,⟨Z1821,Z7012,Z1821,Z1821⟩,⟨Z2736,(R (R Z7681 u61 61) u125 125),Z2736,Z2736⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z5154,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1145,(R Z6360 u89 89),Z1145,Z1145⟩,⟨Z1971,(R Z7161 u123 123),Z1971,Z1971⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7847 u61 61) u122 122) u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z5441,Z403,Z403⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R Z6664 u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2153,(R Z7260 u74 74),Z2153,Z2153⟩,Z3373⟩,⟨⟨Z695,Z5708,Z695,Z695⟩,⟨(R u32 Z1578 32),(R Z6834 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R Z7512 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,Z6048,Z1031,Z1031⟩,⟨Z1858,(R Z7049 u74 74),Z1858,Z1858⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7701 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z293,Z5263,Z293,Z293⟩,⟨Z1187,Z6428,Z1187,Z1187⟩,⟨Z1996,(R (R Z7200 u74 74) u123 123),Z1996,Z1996⟩,Z3077⟩,⟨⟨(R u75 Z544 75),Z5506,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1432 32),(R (R Z6730 u61 61) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),(R (R Z7284 u74 74) u122 122),(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,Z3434⟩,⟨⟨(R u75 Z761 75),Z5753,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1629 32),(R Z6884 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z7572,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3658⟩⟩,⟨⟨⟨Z178,Z4812,Z178,Z178⟩,⟨(R (R Z1090 u81 81) u117 117),Z6116,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1899,(R (R Z7106 u61 61) u125 125),Z1899,Z1899⟩,⟨Z2821,(R (R (R Z7726 u61 61) u89 89) u125 125),Z2821,Z2821⟩⟩,⟨⟨Z330,Z5318,Z330,Z330⟩,⟨(R u32 Z1209 32),(R Z6503 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,(R Z7223 u74 74),Z2021,Z2021⟩,Z3211⟩,⟨⟨(R u75 Z600 75),Z5558,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1506,(R Z6754 u74 74),Z1506,Z1506⟩,⟨(R u112 Z2281 112),(R Z7423 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3496⟩,⟨⟨Z894,Z5792,Z894,Z894⟩,⟨(R u96 Z1657 96),(R (R Z6914 u74 74) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),(R Z7594 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5001,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1125,(R Z6216 u74 74),Z1125,Z1125⟩,⟨Z1948,Z7129,Z1948,Z1948⟩,⟨Z2866,(R (R (R Z7768 u61 61) u123 123) u125 125),Z2866,Z2866⟩⟩,⟨⟨Z350,Z5389,Z350,Z350⟩,⟨(R u96 Z1247 96),(R Z6560 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z652,Z5629,Z652,Z652⟩,⟨(R u96 Z1547 96),(R Z6803 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z7455,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3531⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5859,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6972,Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7642 u61 61) u89 89) u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3849,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1015,Z5992,Z1015,Z1015⟩,⟨Z1843,(R (R Z7026 u61 61) u125 125),Z1843,Z1843⟩,⟨Z2748,(R (R (R Z7687 u61 61) u123 123) u125 125),Z2748,Z2748⟩⟩,⟨⟨Z281,Z5184,Z281,Z281⟩,⟨Z1160,Z6380,Z1160,Z1160⟩,⟨Z1975,(R (R Z7170 u122 122) u123 123),Z1975,Z1975⟩,Z3005⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5473,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1375,(R Z6680 u122 122),Z1375,Z1375⟩,⟨(R u105 Z2164 105),(R (R (R Z7264 u61 61) u74 74) u125 125),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3384⟩,⟨⟨(R Z718 u74 74),Z5720,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1599 96),Z6842,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7521 u61 61) u89 89) u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z1038,(R Z6059 u89 89),Z1038,Z1038⟩,⟨Z1864,Z7068,Z1864,Z1864⟩,⟨Z2787,(R Z7707 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z297,Z5284,Z297,Z297⟩,⟨Z1191,(R (R Z6448 u61 61) u125 125),Z1191,Z1191⟩,⟨Z2006,(R Z7205 u74 74),Z2006,Z2006⟩,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u75 Z557 75),Z5526,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1446 96),Z6739,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7289 u61 61) u74 74) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3451⟩,⟨⟨(R u75 Z768 75),Z5760,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1645 96),(R (R Z6900 u61 61) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),(R (R Z7577 u61 61) u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3665⟩⟩,⟨⟨⟨Z182,Z4854,Z182,Z182⟩,⟨Z1095,Z6132,Z1095,Z1095⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7116 u123 123),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R (R Z7731 u61 61) u89 89) u122 122) u125 125),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z334,Z5336,Z334,Z334⟩,⟨(R u32 Z1218 32),(R Z6520 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,(R Z7228 u74 74),Z2026,Z2026⟩,Z3257⟩,⟨⟨(R u9 Z619 9),Z5565,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R Z1516 u125 125),(R Z6759 u74 74),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2292,Z7430,Z2292,Z2292⟩,Z3505⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5813,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6935 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R (R Z7611 u61 61) u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5053,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R (R (R Z6232 u61 61) u74 74) u125 125),Z1129,Z1129⟩,⟨Z1954,(R Z7134 u122 122),Z1954,Z1954⟩,⟨Z2872,(R (R (R Z7795 u61 61) u122 122) u125 125),Z2872,Z2872⟩⟩,⟨⟨Z354,Z5405,Z354,Z354⟩,⟨(R (R Z1276 u17 17) u57 57),Z6584,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3328⟩,⟨⟨Z660,Z5652,Z660,Z660⟩,⟨(R u96 Z1557 96),(R (R Z6817 u61 61) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R (R Z7478 u61 61) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3559⟩,⟨⟨Z979,Z5871,Z979,Z979⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6980 u123 123),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7651 u61 61) u125 125),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z6012,Z1019,Z1019⟩,⟨Z1847,(R Z7040 u74 74),Z1847,Z1847⟩,⟨(R Z2756 u50 50),(R Z7692 u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z285,Z5192,Z285,Z285⟩,⟨Z1173,(R Z6396 u123 123),Z1173,Z1173⟩,⟨Z1984,(R (R Z7191 u74 74) u89 89),Z1984,Z1984⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R u9 Z463 9),Z5479,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1413,(R (R Z6700 u61 61) u125 125),Z1413,Z1413⟩,⟨Z2197,(R (R Z7269 u74 74) u122 122),Z2197,Z2197⟩,Z3392⟩,⟨⟨Z724,Z5728,Z724,Z724⟩,⟨(R u96 Z1603 96),(R (R Z6847 u61 61) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R (R Z7545 u61 61) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3644⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,⟨Z1042,Z6080,Z1042,Z1042⟩,⟨Z1868,(R Z7079 u122 122),Z1868,Z1868⟩,⟨Z2795,(R (R (R Z7711 u61 61) u89 89) u125 125),Z2795,Z2795⟩⟩,⟨⟨Z308,Z5293,Z308,Z308⟩,⟨Z1195,Z6472,Z1195,Z1195⟩,⟨Z2013,(R (R (R Z7214 u61 61) u74 74) u125 125),Z2013,Z2013⟩,(R Z3180 u61 61)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5537,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z6744,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z7399,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5775,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),(R Z6905 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),(R Z7582 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3672⟩⟩,⟨⟨⟨Z186,Z4875,Z186,Z186⟩,⟨Z1102,Z6152,Z1102,Z1102⟩,⟨Z1927,(R Z7120 u89 89),Z1927,Z1927⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7758 u61 61) u125 125),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z341,Z5373,Z341,Z341⟩,⟨(R u96 Z1232 96),(R (R (R Z6529 u61 61) u89 89) u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z7233 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3264⟩,⟨⟨(R u9 Z625 9),Z5582,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1523 32),Z6781,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,(R Z7435 u89 89),Z2330,Z2330⟩,Z3515⟩,⟨⟨(R Z930 u81 81),Z5832,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1751,(R Z6948 u89 89),Z1751,Z1751⟩,⟨Z2628,(R Z7633 u89 89),Z2628,Z2628⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5068,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,Z6332,Z1134,Z1134⟩,⟨Z1958,Z7139,Z1958,Z1958⟩,⟨Z2888,(R Z7812 u122 122),Z2888,Z2888⟩⟩,⟨⟨Z374,Z5417,Z374,Z374⟩,⟨Z1317,Z6608,Z1317,Z1317⟩,⟨(R u112 Z2074 112),(R Z7251 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3337⟩,⟨⟨(R Z669 u73 73),Z5684,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1561 96),Z6825,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7488 u61 61) u123 123) u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3568⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5906,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6984 u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u49 Z2682 49),(R (R Z7659 u61 61) u125 125),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z6028 u61 61) u125 125),Z1025,Z1025⟩,⟨Z1853,(R Z7044 u74 74),Z1853,Z1853⟩,⟨Z2775,(R (R (R Z7696 u61 61) u89 89) u125 125),Z2775,Z2775⟩⟩,⟨⟨Z289,Z5227,Z289,Z289⟩,⟨Z1180,Z6404,Z1180,Z1180⟩,⟨Z1992,(R Z7196 u74 74),Z1992,Z1992⟩,Z3054⟩,⟨⟨Z471,Z5487,Z471,Z471⟩,⟨(R u32 Z1424 32),(R Z6714 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),(R Z7279 u74 74),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,Z3397⟩,⟨⟨(R Z745 u11 11),Z5745,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1607 96),(R (R Z6862 u61 61) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),(R Z7567 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651⟩⟩,⟨⟨⟨Z173,Z4779,Z173,Z173⟩,⟨(R (R Z1068 u5 5) u17 17),(R (R Z6098 u61 61) u125 125),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1874,(R Z7093 u123 123),Z1874,Z1874⟩,⟨Z2802,(R (R (R Z7722 u61 61) u89 89) u125 125),Z2802,Z2802⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5305,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1199,(R (R Z6490 u61 61) u125 125),Z1199,Z1199⟩,⟨Z2017,(R Z7218 u74 74),Z2017,Z2017⟩,Z3204⟩,⟨⟨(R Z588 u11 11),Z5543,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1480,(R Z6750 u74 74),Z1480,Z1480⟩,⟨(R u112 Z2274 112),(R Z7412 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6909 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7587 u61 61) u89 89) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3708⟩⟩,⟨⟨⟨Z191,Z4932,Z191,Z191⟩,⟨Z1119,(R Z6184 u74 74),Z1119,Z1119⟩,⟨Z1934,(R (R Z7125 u89 89) u122 122),Z1934,Z1934⟩,⟨Z2861,(R Z7764 u123 123),Z2861,Z2861⟩⟩,⟨⟨Z346,Z5381,Z346,Z346⟩,⟨(R u96 Z1241 96),Z6540,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R (R (R Z7237 u61 61) u74 74) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z634,Z5597,Z634,Z634⟩,⟨(R u32 Z1533 32),Z6787,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2339 105),(R Z7440 u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3524⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5837,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6961,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2648,(R Z7638 u89 89),Z2648,Z2648⟩,Z3773⟩⟩,⟨⟨⟨Z262,Z5137,Z262,Z262⟩,⟨Z1141,(R (R Z6346 u61 61) u125 125),Z1141,Z1141⟩,⟨Z1967,Z7147,Z1967,Z1967⟩,⟨Z2958,(R (R Z7836 u61 61) u125 125),Z2958,Z2958⟩⟩,⟨⟨Z379,Z5429,Z379,Z379⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6624 u123 123),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u121 (R u105 Z2115 105) 121),(R (R Z7255 u74 74) u123 123),(R u121 (R u105 Z2115 105) 121),(R u121 (R u105 Z2115 105) 121)⟩,Z3352⟩,⟨⟨Z678,Z5702,Z678,Z678⟩,⟨(R u32 Z1574 32),(R Z6829 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R Z7498 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3616⟩,⟨⟨Z991,(R Z5942 u122 122),Z991,Z991⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z6989 u89 89) u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u49 Z2694 49),Z7674,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5980,Z1005,Z1005⟩,⟨Z1822,(R Z7013 u122 122),Z1822,Z1822⟩,⟨Z2742,(R Z7683 u123 123),Z2742,Z2742⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z5160,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1146,Z6364,Z1146,Z1146⟩,⟨Z1972,Z7163,Z1972,Z1972⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7848 u61 61) u123 123) u125 125),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z5453,Z404,Z404⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6668 u123 123),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2156,(R Z7261 u74 74),Z2156,Z2156⟩,Z3375⟩,⟨⟨Z697,Z5713,Z697,Z697⟩,⟨(R u32 Z1580 32),(R Z6835 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7513 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3632⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3875,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1035,Z6052,Z1035,Z1035⟩,⟨Z1859,(R (R Z7050 u74 74) u122 122),Z1859,Z1859⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7702 u89 89) u122 122),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z294,Z5267,Z294,Z294⟩,⟨Z1188,Z6432,Z1188,Z1188⟩,⟨Z1997,(R (R (R Z7201 u61 61) u74 74) u125 125),Z1997,Z1997⟩,Z3078⟩,⟨⟨(R u75 Z545 75),Z5508,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1440 96),(R Z6731 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2233 75),(R (R (R Z7286 u61 61) u74 74) u125 125),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3436⟩,⟨⟨(R u75 Z762 75),Z5757,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1642 32),Z6889,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),Z7573,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3660⟩⟩,⟨⟨⟨Z179,Z4818,Z179,Z179⟩,⟨(R (R Z1091 u81 81) u117 117),Z6120,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1901,(R Z7107 u89 89),Z1901,Z1901⟩,⟨Z2822,(R (R Z7727 u89 89) u122 122),Z2822,Z2822⟩⟩,⟨⟨Z331,Z5330,Z331,Z331⟩,⟨(R u32 Z1210 32),(R Z6504 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,(R (R Z7224 u74 74) u122 122),Z2022,Z2022⟩,(R Z3232 u61 61)⟩,⟨⟨(R u75 Z601 75),Z5562,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R Z1513 u89 89),(R Z6755 u74 74),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2285 112),Z7424,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3498⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5794,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),(R (R (R Z6916 u61 61) u74 74) u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),(R (R Z7596 u61 61) u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1126,(R Z6220 u74 74),Z1126,Z1126⟩,⟨Z1950,Z7131,Z1950,Z1950⟩,⟨Z2867,(R (R Z7775 u61 61) u125 125),Z2867,Z2867⟩⟩,⟨⟨Z351,Z5393,Z351,Z351⟩,⟨(R u9 Z1257 9),(R (R Z6568 u61 61) u125 125),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2061 112),(R (R Z7243 u74 74) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3318⟩,⟨⟨Z654,Z5647,Z654,Z654⟩,⟨(R u96 Z1548 96),Z6806,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),Z7457,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3533⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5865,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6973,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2673,Z7644,Z2673,Z2673⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3852,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z5996,Z1016,Z1016⟩,⟨Z1844,(R (R Z7033 u61 61) u125 125),Z1844,Z1844⟩,⟨Z2749,(R Z7688 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z282,Z5185,Z282,Z282⟩,⟨Z1161,Z6384,Z1161,Z1161⟩,⟨Z1976,(R (R (R Z7172 u61 61) u123 123) u125 125),Z1976,Z1976⟩,Z3006⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5475,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u75 Z1394 75),(R (R Z6688 u61 61) u125 125),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 Z2167 105),(R Z7266 u74 74),(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3385⟩,⟨⟨(R Z720 u74 74),Z5722,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z6843,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z7525,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3639⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨Z1039,Z6062,Z1039,Z1039⟩,⟨Z1865,(R Z7071 u89 89),Z1865,Z1865⟩,⟨Z2789,(R Z7708 u89 89),Z2789,Z2789⟩⟩,⟨⟨Z298,Z5287,Z298,Z298⟩,⟨Z1192,Z6456,Z1192,Z1192⟩,⟨Z2007,(R Z7206 u74 74),Z2007,Z2007⟩,Z3158⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5529,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1450 96),Z6740,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7290 u74 74) u122 122) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3452⟩,⟨⟨Z774,Z5764,Z774,Z774⟩,⟨(R u96 Z1646 96),(R Z6902 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z7578 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3668⟩⟩,⟨⟨⟨Z183,Z4860,Z183,Z183⟩,⟨Z1096,Z6136,Z1096,Z1096⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7117 u61 61) u125 125),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R (R Z7732 u61 61) u89 89) u123 123) u125 125),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z335,Z5337,Z335,Z335⟩,⟨(R u32 Z1219 32),(R (R Z6521 u89 89) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,(R Z7229 u74 74),Z2027,Z2027⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z621,Z5574,Z621,Z621⟩,⟨(R (R Z1517 u89 89) u125 125),(R Z6760 u74 74),(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨Z2295,(R Z7431 u122 122),Z2295,Z2295⟩,Z3506⟩,⟨⟨Z920,Z5814,Z920,Z920⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6941,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R (R Z7622 u61 61) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,Z6316,Z1130,Z1130⟩,⟨Z1955,(R Z7135 u123 123),Z1955,Z1955⟩,⟨Z2873,(R (R (R Z7796 u61 61) u123 123) u125 125),Z2873,Z2873⟩⟩,⟨⟨Z356,Z5413,Z356,Z356⟩,⟨Z1307,Z6588,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R (R (R (R Z7247 u61 61) u74 74) u89 89) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3331⟩,⟨⟨(R Z665 u73 73),Z5671,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1558 96),(R Z6818 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z7481 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3561⟩,⟨⟨(R Z983 u81 81),Z5872,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1796,(R (R Z6981 u61 61) u125 125),Z1796,Z1796⟩,⟨(R (R Z2678 u114 114) u115 115),Z7654,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3860,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1022,Z6016,Z1022,Z1022⟩,⟨Z1848,(R Z7041 u74 74),Z1848,Z1848⟩,⟨(R Z2757 u50 50),(R Z7693 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z286,Z5203,Z286,Z286⟩,⟨Z1175,(R (R Z6398 u61 61) u125 125),Z1175,Z1175⟩,⟨Z1988,(R Z7192 u74 74),Z1988,Z1988⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u9 Z465 9),Z5480,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1418 32),(R (R (R Z6708 u61 61) u122 122) u125 125),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2206,(R (R Z7270 u74 74) u123 123),Z2206,Z2206⟩,Z3393⟩,⟨⟨Z738,Z5731,Z738,Z738⟩,⟨(R u96 Z1604 96),Z6850,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),(R Z7559 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3885,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1044,Z6084,Z1044,Z1044⟩,⟨Z1869,(R Z7080 u123 123),Z1869,Z1869⟩,⟨Z2796,(R Z7718 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z309,Z5298,Z309,Z309⟩,⟨Z1196,Z6476,Z1196,Z1196⟩,⟨Z2014,(R Z7215 u74 74),Z2014,Z2014⟩,(R Z3181 u61 61)⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5538,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1457 96),(R Z6746 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2266,Z7406,Z2266,Z2266⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5776,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),(R Z7583 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3675⟩⟩,⟨⟨⟨Z187,Z4900,Z187,Z187⟩,⟨Z1105,Z6156,Z1105,Z1105⟩,⟨Z1930,(R Z7122 u89 89),Z1930,Z1930⟩,⟨Z2840,(R Z7760 u122 122),Z2840,Z2840⟩⟩,⟨⟨Z342,Z5374,Z342,Z342⟩,⟨(R u96 Z1235 96),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),(R Z7234 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z628,Z5583,Z628,Z628⟩,⟨(R u32 Z1530 32),(R Z6782 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2332 105),(R Z7436 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3517⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5833,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1753,(R Z6956 u122 122),Z1753,Z1753⟩,⟨Z2645,(R Z7634 u89 89),Z2645,Z2645⟩,Z3767⟩⟩,⟨⟨⟨Z244,Z5072,Z244,Z244⟩,⟨Z1138,Z6336,Z1138,Z1138⟩,⟨Z1960,Z7141,Z1960,Z1960⟩,⟨Z2890,(R (R Z7814 u61 61) u125 125),Z2890,Z2890⟩⟩,⟨⟨Z375,Z5422,Z375,Z375⟩,⟨Z1327,Z6612,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z7252 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3339⟩,⟨⟨(R Z670 u73 73),Z5686,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1570,(R Z6826 u122 122),Z1570,Z1570⟩,⟨(R u112 Z2377 112),Z7489,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3589⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5930,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R Z1813 u97 97),(R Z6986 u89 89),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2687 49),(R Z7664 u122 122),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1028,Z6032,Z1028,Z1028⟩,⟨Z1854,(R Z7045 u74 74),Z1854,Z1854⟩,⟨Z2776,(R Z7697 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z290,Z5230,Z290,Z290⟩,⟨Z1181,Z6412,Z1181,Z1181⟩,⟨Z1993,(R Z7197 u74 74),Z1993,Z1993⟩,Z3066⟩,⟨⟨Z472,Z5491,Z472,Z472⟩,⟨(R u32 Z1426 32),Z6719,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2224 75),(R (R Z7280 u74 74) u122 122),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3399⟩,⟨⟨(R Z746 u11 11),Z5746,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1608 96),(R (R Z6873 u61 61) u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z7568,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3652⟩⟩,⟨⟨⟨Z174,Z4786,Z174,Z174⟩,⟨Z1070,(R (R Z6100 u61 61) u125 125),Z1070,Z1070⟩,⟨(R (R Z1894 u5 5) u33 33),Z7095,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2807,(R Z7723 u89 89),Z2807,Z2807⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5306,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1200,(R (R Z6492 u61 61) u125 125),Z1200,Z1200⟩,⟨Z2018,(R Z7219 u74 74),Z2018,Z2018⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z590 u11 11),Z5547,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1483,(R Z6751 u74 74),Z1483,Z1483⟩,⟨(R u112 Z2275 112),Z7413,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5786,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),(R Z6911 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),Z7591,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3715⟩⟩,⟨⟨⟨Z192,Z4957,Z192,Z192⟩,⟨Z1121,(R Z6196 u74 74),Z1121,Z1121⟩,⟨Z1937,(R (R Z7126 u89 89) u123 123),Z1937,Z1937⟩,⟨Z2862,(R (R Z7765 u61 61) u125 125),Z2862,Z2862⟩⟩,⟨⟨Z347,Z5386,Z347,Z347⟩,⟨(R u96 Z1242 96),Z6548,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R (R Z7238 u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u9 Z637 9),Z5608,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1534 32),(R (R Z6792 u61 61) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u125 125),(R (R Z7441 u89 89) u122 122),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3525⟩,⟨⟨Z936,Z5849,Z936,Z936⟩,⟨(R (R Z1762 u97 97) u114 114),Z6965,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7639 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3774⟩⟩,⟨⟨⟨Z263,Z5143,Z263,Z263⟩,⟨Z1142,(R (R Z6348 u61 61) u125 125),Z1142,Z1142⟩,⟨Z1968,(R Z7149 u122 122),Z1968,Z1968⟩,⟨Z2959,(R (R Z7839 u61 61) u125 125),Z2959,Z2959⟩⟩,⟨⟨Z380,Z5430,Z380,Z380⟩,⟨(R (R Z1355 u89 89) u122 122),(R (R Z6628 u61 61) u125 125),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u121 (R u105 Z2121 105) 121),(R (R (R Z7256 u61 61) u74 74) u125 125),(R u121 (R u105 Z2121 105) 121),(R u121 (R u105 Z2121 105) 121)⟩,Z3357⟩,⟨⟨Z680,Z5704,Z680,Z680⟩,⟨(R u32 Z1575 32),(R Z6830 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R (R Z7500 u61 61) u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3617⟩,⟨⟨Z992,(R (R Z5951 u61 61) u125 125),Z992,Z992⟩,⟨Z1818,(R (R (R Z6991 u61 61) u89 89) u125 125),Z1818,Z1818⟩,⟨(R u49 Z2700 49),(R (R Z7677 u61 61) u125 125),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3847,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1010,Z5984,Z1010,Z1010⟩,⟨Z1828,(R Z7014 u123 123),Z1828,Z1828⟩,⟨Z2743,(R (R Z7684 u61 61) u125 125),Z2743,Z2743⟩⟩,⟨⟨Z276,Z5164,Z276,Z276⟩,⟨Z1147,Z6368,Z1147,Z1147⟩,⟨Z1973,(R Z7165 u123 123),Z1973,Z1973⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7850 u61 61) u122 122) u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z5464,Z405,Z405⟩,⟨Z1360,(R (R Z6672 u61 61) u125 125),Z1360,Z1360⟩,⟨(R Z2159 u41 41),(R (R Z7262 u74 74) u122 122),(R Z2159 u41 41),(R Z2159 u41 41)⟩,Z3378⟩,⟨⟨Z707,Z5714,Z707,Z707⟩,⟨(R u32 Z1581 32),(R (R Z6836 u89 89) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R Z7514 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3633⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3876,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1036,Z6056,Z1036,Z1036⟩,⟨Z1860,(R (R Z7051 u74 74) u123 123),Z1860,Z1860⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z7704 u61 61) u89 89) u125 125),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z295,Z5272,Z295,Z295⟩,⟨Z1189,Z6436,Z1189,Z1189⟩,⟨Z2001,(R Z7202 u74 74),Z2001,Z2001⟩,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u75 Z547 75),Z5513,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1444 96),(R Z6737 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R (R Z7287 u74 74) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3437⟩,⟨⟨(R u75 Z763 75),Z5758,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1643 96),(R Z6890 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),Z7574,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3661⟩⟩,⟨⟨⟨Z180,Z4848,Z180,Z180⟩,⟨(R (R Z1093 u81 81) u117 117),Z6124,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1906,Z7108,Z1906,Z1906⟩,⟨Z2823,(R (R (R Z7729 u61 61) u89 89) u125 125),Z2823,Z2823⟩⟩,⟨⟨Z332,Z5331,Z332,Z332⟩,⟨(R u32 Z1215 32),(R Z6512 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,(R (R (R Z7226 u61 61) u74 74) u125 125),Z2024,Z2024⟩,(R Z3235 u61 61)⟩,⟨⟨(R Z617 u74 74),Z5563,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1514 u89 89) u125 125),(R Z6756 u74 74),(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u112 Z2286 112),Z7425,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3500⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5810,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6932,Z1712,Z1712⟩,⟨(R u112 Z2482 112),Z7599,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5026,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R (R Z6224 u74 74) u122 122),Z1127,Z1127⟩,⟨Z1951,Z7132,Z1951,Z1951⟩,⟨Z2869,(R (R Z7786 u61 61) u125 125),Z2869,Z2869⟩⟩,⟨⟨Z352,Z5394,Z352,Z352⟩,⟨(R u9 Z1260 9),Z6572,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2064 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3320⟩,⟨⟨Z658,Z5649,Z658,Z658⟩,⟨(R u96 Z1549 96),(R Z6807 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R (R Z7460 u61 61) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3540⟩,⟨⟨Z967,Z5868,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6974,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7647,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z6000,Z1017,Z1017⟩,⟨Z1845,(R (R (R Z7036 u61 61) u123 123) u125 125),Z1845,Z1845⟩,⟨Z2750,(R Z7689 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z283,Z5186,Z283,Z283⟩,⟨Z1164,Z6388,Z1164,Z1164⟩,⟨Z1977,(R Z7189 u74 74),Z1977,Z1977⟩,Z3009⟩,⟨⟨(R u9 Z460 9),Z5477,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u75 Z1403 75),(R Z6692 u122 122),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7267 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3388⟩,⟨⟨Z721,Z5724,Z721,Z721⟩,⟨(R u96 Z1601 96),Z6844,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z7529 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3641⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z1040,Z6064,Z1040,Z1040⟩,⟨Z1866,Z7072,Z1866,Z1866⟩,⟨Z2790,(R (R Z7709 u89 89) u122 122),Z2790,Z2790⟩⟩,⟨⟨Z299,Z5288,Z299,Z299⟩,⟨Z1193,Z6460,Z1193,Z1193⟩,⟨Z2009,(R Z7207 u74 74),Z2009,Z2009⟩,Z3175⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5531,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1451 96),Z6742,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R (R (R (R Z7291 u61 61) u74 74) u122 122) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3454⟩,⟨⟨Z777,Z5765,Z777,Z777⟩,⟨(R u96 Z1647 96),(R Z6903 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z7579 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3670⟩⟩,⟨⟨⟨Z184,Z4865,Z184,Z184⟩,⟨Z1100,Z6140,Z1100,Z1100⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7118 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7744,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z336,Z5360,Z336,Z336⟩,⟨(R u32 Z1221 32),(R (R Z6524 u89 89) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,(R Z7230 u74 74),Z2028,Z2028⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z622,Z5576,Z622,Z622⟩,⟨(R (R Z1518 u89 89) u125 125),(R (R Z6761 u74 74) u122 122),(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨(R u105 Z2326 105),(R (R Z7433 u61 61) u125 125),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3512⟩,⟨⟨Z921,Z5815,Z921,Z921⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6942,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R (R Z7626 u61 61) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5058,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,Z6320,Z1131,Z1131⟩,⟨Z1956,(R (R Z7136 u61 61) u125 125),Z1956,Z1956⟩,⟨Z2878,(R (R Z7807 u61 61) u125 125),Z2878,Z2878⟩⟩,⟨⟨Z357,Z5414,Z357,Z357⟩,⟨Z1315,(R Z6592 u122 122),Z1315,Z1315⟩,⟨(R u112 Z2071 112),(R Z7248 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3333⟩,⟨⟨(R Z666 u73 73),Z5679,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1559 96),Z6819,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R (R Z7482 u61 61) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3564⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5874,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1798,(R Z6982 u89 89),Z1798,Z1798⟩,⟨(R Z2679 u115 115),(R Z7657 u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R Z6020 u122 122),Z1023,Z1023⟩,⟨Z1850,(R (R Z7042 u74 74) u89 89),Z1850,Z1850⟩,⟨(R Z2759 u50 50),(R (R Z7694 u89 89) u122 122),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z287,Z5211,Z287,Z287⟩,⟨Z1177,(R (R Z6400 u61 61) u125 125),Z1177,Z1177⟩,⟨Z1989,(R Z7193 u74 74),Z1989,Z1989⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u9 Z466 9),Z5484,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1419 32),(R (R (R Z6712 u61 61) u123 123) u125 125),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R (R Z7271 u61 61) u74 74) u125 125),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3394⟩,⟨⟨Z739,Z5743,Z739,Z739⟩,⟨(R u96 Z1605 96),(R (R Z6855 u61 61) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),(R (R Z7560 u61 61) u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3886,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1065 u5 5) u17 17),Z6088,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1870,(R (R Z7081 u61 61) u125 125),Z1870,Z1870⟩,⟨Z2797,(R Z7719 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z310,Z5303,Z310,Z310⟩,⟨Z1197,Z6480,Z1197,Z1197⟩,⟨Z2015,(R (R Z7216 u74 74) u89 89),Z2015,Z2015⟩,(R Z3182 u61 61)⟩,⟨⟨Z565,Z5539,Z565,Z565⟩,⟨(R u96 Z1458 96),(R (R Z6747 u61 61) u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z7407,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5783,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),(R Z6907 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2474 112),(R Z7584 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3677⟩⟩,⟨⟨⟨Z188,Z4903,Z188,Z188⟩,⟨Z1114,(R Z6160 u122 122),Z1114,Z1114⟩,⟨Z1931,(R Z7123 u89 89),Z1931,Z1931⟩,⟨Z2841,(R Z7761 u123 123),Z2841,Z2841⟩⟩,⟨⟨Z344,Z5376,Z344,Z344⟩,⟨(R u96 Z1236 96),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R (R Z7235 u74 74) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u9 Z630 9),Z5585,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1531 32),Z6783,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2334 105),(R Z7438 u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3519⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5834,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6959,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2646,(R Z7635 u89 89),Z2646,Z2646⟩,Z3769⟩⟩,⟨⟨⟨Z247,Z5101,Z247,Z247⟩,⟨Z1139,(R Z6340 u122 122),Z1139,Z1139⟩,⟨Z1962,(R Z7143 u123 123),Z1962,Z1962⟩,⟨Z2891,(R (R (R Z7816 u61 61) u122 122) u125 125),Z2891,Z2891⟩⟩,⟨⟨Z377,Z5423,Z377,Z377⟩,⟨Z1330,Z6616,Z1330,Z1330⟩,⟨(R u105 Z2110 105),(R Z7253 u74 74),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3341⟩,⟨⟨Z671,Z5692,Z671,Z671⟩,⟨Z1572,(R Z6827 u123 123),Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R Z7490 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3613⟩,⟨⟨Z989,Z5934,Z989,Z989⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6987 u89 89),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u49 Z2688 49),(R Z7665 u123 123),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3866,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1029,(R Z6036 u74 74),Z1029,Z1029⟩,⟨Z1856,(R Z7047 u74 74),Z1856,Z1856⟩,⟨Z2780,(R Z7699 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z291,Z5253,Z291,Z291⟩,⟨Z1185,Z6416,Z1185,Z1185⟩,⟨Z1994,(R Z7198 u74 74),Z1994,Z1994⟩,Z3067⟩,⟨⟨Z475,Z5492,Z475,Z475⟩,⟨(R u32 Z1430 32),(R Z6720 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2226 105),(R (R (R Z7282 u61 61) u74 74) u125 125),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3432⟩,⟨⟨(R Z747 u11 11),Z5747,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1624,(R (R Z6877 u61 61) u125 125),Z1624,Z1624⟩,⟨(R u112 Z2433 112),Z7569,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654⟩⟩,⟨⟨⟨Z175,Z4800,Z175,Z175⟩,⟨Z1071,(R Z6104 u74 74),Z1071,Z1071⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7096 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2808 u51 51),(R (R Z7724 u89 89) u122 122),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5309,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),(R Z6500 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,(R Z7221 u74 74),Z2019,Z2019⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z591,Z5548,Z591,Z591⟩,⟨(R Z1489 u61 61),(R Z6752 u74 74),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2279 112),Z7417,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5787,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6912 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),Z7592,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3719⟩⟩,⟨⟨⟨Z193,Z4971,Z193,Z193⟩,⟨Z1122,(R Z6200 u74 74),Z1122,Z1122⟩,⟨Z1943,(R (R (R Z7127 u61 61) u89 89) u125 125),Z1943,Z1943⟩,⟨Z2864,(R (R Z7766 u122 122) u123 123),Z2864,Z2864⟩⟩,⟨⟨Z348,Z5387,Z348,Z348⟩,⟨(R u96 Z1244 96),Z6552,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z647,Z5624,Z647,Z647⟩,⟨(R u32 Z1535 32),(R Z6795 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7443 u61 61) u89 89) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3527⟩,⟨⟨Z941,Z5852,Z941,Z941⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6970 u61 61) u125 125),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7640 u89 89) u122 122),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3793⟩⟩,⟨⟨⟨Z267,Z5147,Z267,Z267⟩,⟨Z1143,Z6352,Z1143,Z1143⟩,⟨Z1969,(R Z7150 u123 123),Z1969,Z1969⟩,⟨Z2962,(R (R (R Z7841 u61 61) u122 122) u125 125),Z2962,Z2962⟩⟩,⟨⟨Z400,Z5436,Z400,Z400⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z6656,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z7257 u74 74),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3359⟩,⟨⟨Z689,Z5706,Z689,Z689⟩,⟨(R u32 Z1576 32),(R Z6831 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R Z7501 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3618⟩,⟨⟨Z993,Z5956,Z993,Z993⟩,⟨Z1819,(R (R Z7000 u61 61) u125 125),Z1819,Z1819⟩,⟨(R Z2705 u61 61),Z7678,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32538 ok32538)
